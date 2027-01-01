"""Finite games with draw-on-entry boundaries and explicit repetition counters.

The static solver never updates visit counts.  The finite-horizon history
evaluator does update every count and does not call the static solver.  Their
agreement is a reproducible check of examples, not a proof by exhaustive search
over all Abalone histories.  Scores are absolute: +1 Black, -1 Gray, 0 draw.
Only the Python standard library and the package's geometric engine are used.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from heapq import heappop, heappush
from itertools import count
from typing import Hashable

import independent_engine as engine

Node = Hashable


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Edge:
    tag: str
    target: Node


@dataclass
class FiniteGame:
    """Call validate() before passing a newly constructed graph to evaluators.

    Every nonterminal must have an action.  No-move rules must already be
    represented as original terminal boundaries or explicit PASS edges.
    """
    turns: dict[Node, int]
    actions: dict[Node, tuple[Edge, ...]]
    terminal: dict[Node, int]

    def validate(self):
        require(set(self.actions) == set(self.turns), "missing action rows")
        require(set(self.terminal) <= set(self.turns), "unknown terminal")
        for state, turn in self.turns.items():
            require(type(turn) is int and turn in (0, 1), "invalid turn")
            edges = self.actions[state]
            require(len({a.tag for a in edges}) == len(edges), "duplicate action tag")
            if state in self.terminal:
                require(not edges and type(self.terminal[state]) is int and
                        self.terminal[state] in (-1, 0, 1), "invalid terminal")
            else:
                require(edges, "nonterminal state has no action")
            for edge in edges:
                require(edge.target in self.turns, "unknown successor")
                require(self.turns[edge.target] == 1 - turn, "turn did not alternate")
        return self


@lru_cache(maxsize=3)
def abalone_game(policy="pass"):
    """Build a complete geometric graph, with original terminals explicit."""
    require(policy in ("pass", "loss", "draw"), "invalid no-move policy")
    states = engine.all_states()
    turns = {s: s[2] for s in states}
    actions, terminal = {}, {}
    for state in states:
        actual = engine.moves(state)
        if not actual:
            if policy == "pass":
                after = (state[0], state[1], 1 - state[2])
                actions[state] = (Edge("PASS", after),)
            else:
                actions[state] = ()
                terminal[state] = ((-1 if state[2] == 0 else 1)
                                   if policy == "loss" else 0)
            continue
        actions[state] = tuple(Edge(m.tag, m.successor) for m in actual)
        for move in actual:
            if move.ejection:
                target = move.successor
                turns[target] = target[2]
                actions[target] = ()
                winner = 1 if state[2] == 0 else -1
                require(target not in terminal or terminal[target] == winner,
                        "inconsistent ejection terminal")
                terminal[target] = winner
    return FiniteGame(turns, actions, terminal).validate()


def saturated_set(game, history, k, *, allow_terminal_last=False):
    """Validate a complete legal history and count its current visit as well."""
    require(type(k) is int and k >= 2, "k must be an integer at least two")
    require(history, "empty history")
    visits = Counter()
    for i, state in enumerate(history):
        require(state in game.turns, "history contains an unknown state")
        if i:
            require(any(a.target == state for a in game.actions[history[i - 1]]),
                    "history contains an illegal transition")
        if state in game.terminal:
            require(allow_terminal_last and i == len(history) - 1,
                    "history already ended under an original terminal rule")
        else:
            visits[state] += 1
            require(visits[state] < k, "history already ended by repetition")
    return frozenset(s for s, n in visits.items() if n == k - 1), visits


def score_after(game, forbidden, values, distances, edge):
    """Original terminal boundaries precede an entering-F draw boundary."""
    target = edge.target
    if target in game.terminal:
        score = game.terminal[target]
        return score, 0 if score else None
    if target in forbidden:
        return 0, None
    return values[target], distances[target]


def solve_static(game, forbidden=frozenset()):
    """Exact WDL/DTM for a fixed draw-on-entry set, with Bellman verification.

    A vertex in forbidden is not itself terminal.  Only its incoming edges
    are changed, so such a vertex can be used as the current root.
    """
    require(set(forbidden) <= set(game.turns), "unknown forbidden state")
    draw_boundary = object()
    successors, reverse = {}, defaultdict(set)
    for state, edges in game.actions.items():
        if state in game.terminal:
            continue
        children = {draw_boundary if a.target in forbidden and
                    a.target not in game.terminal else a.target for a in edges}
        successors[state] = children
        for target in children:
            reverse[target].add(state)
    values = dict(game.terminal)
    distances = {s: 0 if winner else None for s, winner in game.terminal.items()}
    remaining = {s: len(children) for s, children in successors.items()}
    maximum = defaultdict(int)
    serial, heap = count(), []
    for state, score in values.items():
        if score:
            heappush(heap, (0, next(serial), state))
    while heap:
        distance, _, target = heappop(heap)
        for state in reverse[target]:
            if state in values:
                continue
            mover = 1 if game.turns[state] == 0 else -1
            if values[target] == mover:
                values[state], distances[state] = mover, distance + 1
                heappush(heap, (distance + 1, next(serial), state))
            else:
                remaining[state] -= 1
                maximum[state] = max(maximum[state], distance)
                if remaining[state] == 0:
                    values[state], distances[state] = -mover, maximum[state] + 1
                    heappush(heap, (distances[state], next(serial), state))
    for state in game.turns:
        if state not in values:
            values[state], distances[state] = 0, None

    for state, edges in game.actions.items():
        if state in game.terminal:
            require(values[state] == game.terminal[state] and
                    distances[state] == (0 if values[state] else None),
                    "original terminal boundary was changed")
            continue
        mover = 1 if game.turns[state] == 0 else -1
        children = [score_after(game, forbidden, values, distances, a) for a in edges]
        winning = [d for score, d in children if score == mover]
        if winning:
            require(values[state] == mover and
                    distances[state] == 1 + min(winning), "static winning Bellman")
        elif all(score == -mover for score, _ in children):
            require(values[state] == -mover and
                    distances[state] == 1 + max(d for _, d in children),
                    "static losing Bellman")
        else:
            require(values[state] == 0 and distances[state] is None,
                    "static draw Bellman")
    return values, distances


def static_horizon_value(game, root, forbidden, horizon):
    """Direct limited-ply minimax on the static graph; no DTM formula used."""
    require(type(horizon) is int and horizon >= 0, "invalid horizon")

    @lru_cache(None)
    def visit(state, remaining):
        if state in game.terminal:
            return game.terminal[state]
        if remaining == 0:
            return 0
        mover = 1 if game.turns[state] == 0 else -1
        best = -mover
        for edge in game.actions[state]:
            if edge.target in game.terminal:
                result = game.terminal[edge.target]
            elif edge.target in forbidden:
                result = 0
            else:
                result = visit(edge.target, remaining - 1)
            if result * mover > best * mover:
                best = result
            if best == mover:
                break
        return best
    return visit(root, horizon)


def explicit_history_value(game, history, k, horizon, *, first_actions=False):
    """Finite minimax retaining and updating every actual visit counter.

    This evaluator has no access to solve_static, its values, or F_H.  It can
    inspect a final original terminal state, for the distance-zero boundary.
    Nonterminal initial histories must be legal and not repetition-terminated.
    """
    require(type(horizon) is int and horizon >= 0, "invalid horizon")
    _, visits = saturated_set(game, history, k, allow_terminal_last=True)
    state_ids = {s: i for i, s in enumerate(game.turns)}
    initial = tuple(sorted((state_ids[s], n) for s, n in visits.items()))

    @lru_cache(None)
    def visit(state, seen, remaining):
        if state in game.terminal:
            return game.terminal[state]
        counts = dict(seen)
        if counts.get(state_ids[state], 0) >= k or remaining == 0:
            return 0
        mover = 1 if game.turns[state] == 0 else -1
        best = -mover
        for edge in game.actions[state]:
            score = after(edge, counts, remaining)
            if score * mover > best * mover:
                best = score
            if best == mover:
                break
        return best

    def after(edge, counts, remaining):
        if edge.target in game.terminal:
            return game.terminal[edge.target]
        updated = dict(counts)
        target_id = state_ids[edge.target]
        updated[target_id] = updated.get(target_id, 0) + 1
        return visit(edge.target, tuple(sorted(updated.items())), remaining - 1)

    root = history[-1]
    score = visit(root, initial, horizon)
    result = {"horizon": horizon, "black_value": score}
    if first_actions and horizon and root not in game.terminal:
        result["first_actions"] = [
            {"move": a.tag, "black_value": after(a, dict(initial), horizon)}
            for a in game.actions[root]
        ]
    result["memoized_history_nodes"] = visit.cache_info().currsize
    return result
