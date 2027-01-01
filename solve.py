#!/usr/bin/env python3
"""Exhaustive, dependency-free Abalone solver; Python >= 3.10.

Own implementation: bitboard segment/translation move generator and heap-based
retrograde analysis. independent.py uses coordinate sets and fixed-point sweeps.
No symmetry reduction is used to build or solve the game graph.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
import gzip
import hashlib
import heapq
import itertools
import json
from pathlib import Path
import time

DIRS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
COORDS_223 = ((0, 0), (1, 0), (2, 0), (-1, 1), (0, 1), (1, 1),
              (2, 1), (-1, 2), (0, 2), (1, 2))
COORDS_222 = ((0, 0), (1, 0), (-1, 1), (0, 1), (1, 1), (-1, 2), (0, 2))


def bits(mask):
    return tuple(i for i in range(mask.bit_length()) if mask >> i & 1)


def mask_of(indices):
    return sum(1 << i for i in indices)


class Board:
    def __init__(self, coords=COORDS_223, pieces=3, name="223"):
        self.coords = tuple(coords)
        self.n = len(coords)
        self.pieces = pieces
        self.name = name
        self.labels = "abcdefghij"[:self.n]
        index = {c: i for i, c in enumerate(coords)}
        self.neighbor = tuple(tuple(index.get((q + dq, r + dr), -1)
                                    for dq, dr in DIRS) for q, r in coords)
        # Segment = (occupied bit mask, ordered cells, line axis).
        self.segments = [(1 << i, (i,), None) for i in range(self.n)]
        for start in range(self.n):
            for axis in range(3):
                line = [start]
                for length in (2, 3):
                    next_cell = self.neighbor[line[-1]][axis]
                    if next_cell < 0:
                        break
                    line.append(next_cell)
                    self.segments.append((mask_of(line), tuple(line), axis))

    def from_labels(self, letters):
        return mask_of(self.labels.index(c.lower()) for c in letters)

    def letters(self, mask):
        return "".join(self.labels[i] for i in bits(mask))

    def moves(self, state):
        """Map each distinct successor to one auditable legal action witness.

        state=(black_bitmask,gray_bitmask,turn); turn0=Black,1=Gray.
        Terminal successors flip the turn to the player whose marble was ejected.
        A terminal has no outgoing edges. No pass is part of this generator.
        """
        black, gray, turn = state
        if black.bit_count() != self.pieces or gray.bit_count() != self.pieces:
            return {}
        own, other = (black, gray) if turn == 0 else (gray, black)
        result = {}
        for group, cells, axis in self.segments:
            if group & own != group:
                continue
            for direction in range(6):
                destinations = tuple(self.neighbor[i][direction] for i in cells)
                # A player may never move one of their own marbles off board.
                if -1 in destinations:
                    continue
                target = mask_of(destinations)
                new_cells = target & ~group
                if new_cells & own:
                    continue
                pushed = 0
                shifted = 0
                eject = False
                hit = new_cells & other
                if hit:
                    # Broadside pushes and equal-strength pushes are forbidden.
                    if axis is None or direction % 3 != axis:
                        continue
                    assert hit.bit_count() == 1
                    cursor = bits(hit)[0]
                    while cursor >= 0 and other & (1 << cursor):
                        pushed |= 1 << cursor
                        next_cell = self.neighbor[cursor][direction]
                        if next_cell >= 0:
                            shifted |= 1 << next_cell
                        else:
                            eject = True
                        cursor = next_cell
                    if pushed.bit_count() >= len(cells):
                        continue
                    if cursor >= 0 and own & (1 << cursor):
                        continue
                new_own = (own & ~group) | target
                new_other = (other & ~pushed) | shifted
                assert new_own.bit_count() == self.pieces
                assert new_other.bit_count() == self.pieces - int(eject)
                assert not new_own & new_other
                b, g = (new_own, new_other) if turn == 0 else (new_other, new_own)
                successor = (b, g, 1 - turn)
                result.setdefault(successor, {
                    "group": self.letters(group), "direction": list(DIRS[direction]),
                    "destination": self.letters(target), "pushed": self.letters(pushed),
                    "ejection": eject,
                    "kind": "push" if hit else "single" if len(cells) == 1 else
                    "inline" if direction % 3 == axis else "broadside"})
        return result

    def states(self):
        all_cells = set(range(self.n))
        out = []
        for black in itertools.combinations(range(self.n), self.pieces):
            for gray in itertools.combinations(sorted(all_cells - set(black)), self.pieces):
                for turn in range(2):
                    out.append((mask_of(black), mask_of(gray), turn))
        return sorted(out)


def build_graph(board):
    active = board.states()
    active_set = set(active)
    move_maps = [board.moves(s) for s in active]
    terminals = sorted({v for moves in move_maps for v in moves if v not in active_set})
    states = active + terminals
    index = {s: i for i, s in enumerate(states)}
    adjacency = [sorted(index[v] for v in moves) for moves in move_maps]
    adjacency += [[] for _ in terminals]
    actions = [{index[v]: action for v, action in moves.items()} for moves in move_maps]
    actions += [{} for _ in terminals]
    return states, index, adjacency, actions, len(active)


def retrograde(states, index, legal_adj, active_count, no_move_policy):
    adj = [a.copy() for a in legal_adj]
    immobile = [i for i in range(active_count) if not adj[i]]
    if no_move_policy == "pass":
        for i in immobile:
            b, g, turn = states[i]
            adj[i] = [index[b, g, 1 - turn]]
    predecessors = [[] for _ in states]
    for i, successors in enumerate(adj):
        for j in successors:
            predecessors[j].append(i)
    value = [None] * len(states)
    dtm = [None] * len(states)
    remaining = list(map(len, adj))
    heap = []
    seeds = list(range(active_count, len(states)))
    if no_move_policy == "loss":
        seeds += immobile
    for i in seeds:
        value[i] = "L"
        dtm[i] = 0
        heapq.heappush(heap, (0, i))
    while heap:
        distance, child = heapq.heappop(heap)
        for parent in predecessors[child]:
            if value[parent] is not None:
                continue
            if value[child] == "L":
                value[parent] = "W"
                dtm[parent] = distance + 1
                heapq.heappush(heap, (dtm[parent], parent))
            else:
                remaining[parent] -= 1
                if remaining[parent] == 0:
                    value[parent] = "L"
                    dtm[parent] = 1 + max(dtm[c] for c in adj[parent])
                    heapq.heappush(heap, (dtm[parent], parent))
    for i in range(len(states)):
        if value[i] is None:
            value[i] = "D"
    strategy = []
    for i, children in enumerate(adj):
        if not children:
            strategy.append(None)
        elif value[i] == "W":
            strategy.append(min((j for j in children if value[j] == "L"), key=lambda j: (dtm[j], j)))
        elif value[i] == "L":
            strategy.append(max(children, key=lambda j: (dtm[j], -j)))
        else:
            strategy.append(min(j for j in children if value[j] == "D"))
    return {"value": value, "dtm": dtm, "strategy": strategy, "adj": adj,
            "immobile": immobile, "no_move_policy": no_move_policy}


def verify_certificate(states, legal_adj, active_count, solution):
    """Exhaustive rank-descent proof check; local W/L equations alone are unsafe."""
    values, dtm, strategy, adj = (solution[k] for k in ("value", "dtm", "strategy", "adj"))
    checked_edges = 0
    for i, children in enumerate(adj):
        checked_edges += len(children)
        v = values[i]
        if i >= active_count:
            assert not children and v == "L" and dtm[i] == 0
            continue
        if not children:
            assert not legal_adj[i]
            expected = "L" if solution["no_move_policy"] == "loss" else "D"
            assert v == expected and dtm[i] == (0 if v == "L" else None)
            continue
        assert strategy[i] in children
        if v == "W":
            losses = [j for j in children if values[j] == "L"]
            assert losses and dtm[i] == 1 + min(dtm[j] for j in losses)
            chosen = strategy[i]
            assert values[chosen] == "L" and dtm[chosen] == dtm[i] - 1
        elif v == "L":
            assert all(values[j] == "W" and dtm[j] < dtm[i] for j in children)
            assert dtm[i] == 1 + max(dtm[j] for j in children)
            assert dtm[strategy[i]] == dtm[i] - 1
        else:
            assert dtm[i] is None
            assert all(values[j] != "L" for j in children)
            assert values[strategy[i]] == "D"
    return {"vertices_checked": len(states), "edges_checked": checked_edges,
            "rank_and_bellman_checks": "PASS"}


def strongly_connected_components(adj, included):
    included = set(included)
    seen, order = set(), []
    for start in sorted(included):
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(adj[start]))]
        while stack:
            v, it = stack[-1]
            child = next(it, None)
            if child is None:
                order.append(v)
                stack.pop()
            elif child in included and child not in seen:
                seen.add(child)
                stack.append((child, iter(adj[child])))
    reverse = {i: [] for i in included}
    for i in included:
        for j in adj[i]:
            if j in included:
                reverse[j].append(i)
    seen, components = set(), []
    for start in reversed(order):
        if start in seen:
            continue
        seen.add(start)
        component, stack = [], [start]
        while stack:
            v = stack.pop()
            component.append(v)
            for j in reverse[v]:
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
        components.append(sorted(component))
    components.sort(key=lambda c: (-len(c), c))
    return components


def reachable(adj, starts):
    seen, todo = set(starts), list(starts)
    while todo:
        for j in adj[todo.pop()]:
            if j not in seen:
                seen.add(j)
                todo.append(j)
    return seen


def spatial_permutations(board):
    """Find all shape-preserving hex-lattice isometries (dihedral12 + translation)."""
    def rotate(q, r):
        return -r, q + r

    index = {c: i for i, c in enumerate(board.coords)}
    permutations = set()
    for mirror in (False, True):
        for rotations in range(6):
            transformed = []
            for q, r in board.coords:
                if mirror:
                    q, r = r, q
                for _ in range(rotations):
                    q, r = rotate(q, r)
                transformed.append((q, r))
            for anchor in board.coords:
                dq, dr = anchor[0] - transformed[0][0], anchor[1] - transformed[0][1]
                shifted = [(q + dq, r + dr) for q, r in transformed]
                if set(shifted) == set(board.coords):
                    permutations.add(tuple(index[c] for c in shifted))
    return sorted(permutations)


def permute_mask(mask, permutation):
    return mask_of(permutation[i] for i in bits(mask))


def constellation_stats(board, states, index, active_count, solution):
    values = solution["value"]
    pairs, spatial, uncolored = Counter(), {}, set()
    permutations = spatial_permutations(board)
    fixed, swapped_fixed = [0] * len(permutations), [0] * len(permutations)
    for b, g, turn in states[:active_count]:
        if turn:
            continue
        pair = values[index[b, g, 0]] + values[index[b, g, 1]]
        pairs[pair] += 1
        images = [(permute_mask(b, p), permute_mask(g, p)) for p in permutations]
        rep = min(images)
        if rep in spatial:
            assert spatial[rep] == pair
        spatial[rep] = pair
        uncolored.add(min(images + [(g1, b1) for b1, g1 in images]))
        for k, (b1, g1) in enumerate(images):
            fixed[k] += int((b1, g1) == (b, g))
            swapped_fixed[k] += int((g1, b1) == (b, g))
    return {"paired_turn_values": dict(sorted(pairs.items())),
            "geometric_group_order": len(permutations),
            "geometric_orbits": len(spatial),
            "geometric_orbit_paired_values": dict(sorted(Counter(spatial.values()).items())),
            "geometric_and_color_swap_orbits": len(uncolored),
            "burnside_fixed": fixed, "burnside_color_swap_fixed": swapped_fixed,
            "permutations": permutations}


def explain_state(board, states, solution, i, actions=None):
    b, g, turn = states[i]
    result = {"id": i, "black": board.letters(b), "gray": board.letters(g),
              "turn": "Black" if turn == 0 else "Gray",
              "value": solution["value"][i], "dtm": solution["dtm"][i]}
    j = solution["strategy"][i]
    if j is not None:
        result["strategy_successor"] = j
        if actions is not None:
            result["strategy_action"] = actions[i].get(j, {"kind": "forced_pass"})
    return result


def variation(board, states, solution, start, actions):
    records, seen, i = [], {}, start
    while i not in seen:
        seen[i] = len(records)
        records.append(explain_state(board, states, solution, i, actions))
        j = solution["strategy"][i]
        if j is None:
            return {"states": records, "cycle_start": None}
        i = j
    return {"states": records, "cycle_start": seen[i], "repeated_id": i}


def output_json(path, obj):
    content = (json.dumps(obj, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode()
    if str(path).endswith(".gz"):
        content = gzip.compress(content, mtime=0)
    # One complete write avoids an observable partially streamed gzip member.
    Path(path).write_bytes(content)


FIXTURES_222 = {
    "B0": ("ab", "fg", "WW"), "B1": ("bf", "ag", "DD"),
    "B2": ("bg", "af", "DD"), "B3": ("bc", "ae", "DD"),
    "B4": ("be", "ac", "WW"), "B5": ("ce", "ab", "WD"),
    "B6": ("bf", "ae", "DD"), "B7": ("ef", "ab", "WD"),
    "B8": ("bd", "cf", "WD"), "B9": ("bd", "cg", "DD"),
    "B10": ("bd", "ag", "DD"), "B11": ("bd", "ac", "WL"),
    "B12": ("bd", "af", "WD"), "B13": ("bd", "ae", "DD")}
FIXTURES_223 = {
    "C0": ("cgj", "adh"), "C1": ("cfg", "adh"), "C2": ("cfg", "ade"),
    "C3": ("cfg", "deh"), "C4": ("bfg", "ade"), "C5": ("bcg", "ade"),
    "C6": ("bfg", "dei"), "C7": ("bcg", "dei"), "C8": ("cfg", "dei")}


def run(output_dir):
    started = time.perf_counter()
    output_dir.mkdir(parents=True, exist_ok=True)
    board = Board()
    states, index, legal_adj, actions, n = build_graph(board)
    results = {}
    solutions = {}
    for policy in ("loss", "pass", "draw"):
        sol = retrograde(states, index, legal_adj, n, policy)
        solutions[policy] = sol
        cert = verify_certificate(states, legal_adj, n, sol)
        stats = constellation_stats(board, states, index, n, sol)
        results[policy] = {"counts": dict(Counter(sol["value"][:n])),
                           "counts_by_turn": {str(t): dict(Counter(sol["value"][i] for i in range(n)
                              if states[i][2] == t)) for t in (0, 1)},
                           "max_dtm": max(x for x in sol["dtm"] if x is not None),
                           "dtm_histogram": dict(sorted(Counter(x for x in sol["dtm"][:n]
                              if x is not None).items())),
                           "immobile": [explain_state(board, states, sol, i, actions)
                                         for i in sol["immobile"]],
                           "certificate_check": cert, **stats}
    principal = solutions["pass"]
    for policy in ("pass", "draw"):
        results[policy]["changed_vs_loss"] = [
            {"id": i, "black": board.letters(states[i][0]), "gray": board.letters(states[i][1]),
             "turn": states[i][2], "from": solutions["loss"]["value"][i],
             "to": solutions[policy]["value"][i]}
            for i in range(n) if solutions["loss"]["value"][i] != solutions[policy]["value"][i]]
    scc = strongly_connected_components(legal_adj, range(n))
    pass_scc = strongly_connected_components(principal["adj"], range(n))
    draw_ids = [i for i in range(n) if principal["value"][i] == "D"]
    draw_scc = strongly_connected_components(principal["adj"], draw_ids)
    c0 = index[board.from_labels("cgj"), board.from_labels("adh"), 0]
    c0_all_legal = reachable(legal_adj, [c0])
    c0_with_pass = reachable(principal["adj"], [c0])
    optimal_draw_adj = [[j for j in a if principal["value"][j] == "D"]
                        if principal["value"][i] == "D" else [] for i, a in enumerate(principal["adj"])]
    c0_draw_reached = reachable(optimal_draw_adj, [c0])
    c0_draw_constellations = set()
    perms = spatial_permutations(board)
    for i in c0_draw_reached:
        b, g, t = states[i]
        c0_draw_constellations.add(min((permute_mask(b, p), permute_mask(g, p)) for p in perms))
    fixture_results = {}
    for label, (b, g) in FIXTURES_223.items():
        ids = [index[board.from_labels(b), board.from_labels(g), t] for t in (0, 1)]
        fixture_results[label] = {"black": b, "gray": g,
                                  "values": "".join(principal["value"][i] for i in ids),
                                  "ids": ids, "dtm": [principal["dtm"][i] for i in ids]}
    opening_moves = []
    for j in legal_adj[c0]:
        row = explain_state(board, states, principal, j, actions)
        row["opening_action"] = actions[c0][j]
        opening_moves.append(row)
    center_checks = Counter()
    center_errors = []
    center = board.from_labels("ef")
    for i, (b, g, t) in enumerate(states[:n]):
        if t or b & center != center:
            continue
        pair = principal["value"][i] + principal["value"][index[b, g, 1]]
        immediate = any(actions[index[b, g, 1]][j]["ejection"] for j in legal_adj[index[b, g, 1]])
        expected = "WW" if immediate else "WL"
        center_checks[pair] += 1
        if pair != expected:
            center_errors.append(i)
    assert not center_errors
    max_win = max((i for i in range(n) if principal["value"][i] == "W"),
                  key=lambda i: (principal["dtm"][i], -i))
    max_loss = max((i for i in range(n) if principal["value"][i] == "L"),
                   key=lambda i: (principal["dtm"][i], -i))
    zugzwang = index[board.from_labels("aeh"), board.from_labels("cfj"), 0]

    b222 = Board(COORDS_222, 2, "222")
    s2, ix2, a2, actions2, n2 = build_graph(b222)
    sol2 = retrograde(s2, ix2, a2, n2, "pass")
    check2 = verify_certificate(s2, a2, n2, sol2)
    verified_fixtures = {}
    for label, (b, g, expected) in FIXTURES_222.items():
        bm, gm = b222.from_labels(b), b222.from_labels(g)
        actual = "".join(sol2["value"][ix2[bm, gm, t]] for t in (0, 1))
        negative = "".join(sol2["value"][ix2[gm, bm, t]] for t in (0, 1))
        assert actual == expected, (label, actual, expected)
        assert negative == expected[::-1]
        verified_fixtures[label] = actual

    summary = {
        "rules_source": "https://arxiv.org/abs/2308.03208",
        "principal_no_move_policy": "forced pass (loss and draw alternatives also solved)",
        "cell_order": board.labels, "coordinates": board.coords,
        "state_encoding": "[black_bitmask, gray_bitmask, turn]; turn 0=Black,1=Gray",
        "active_vertices": n, "terminal_vertices": len(states) - n,
        "total_vertices": len(states),
        "legal_edges": sum(map(len, legal_adj)),
        "internal_legal_edges": sum(j < n for a in legal_adj for j in a),
        "ejection_edges": sum(j >= n for a in legal_adj for j in a),
        "forced_pass_edges": len(principal["immobile"]),
        "legal_outdegree_min": min(map(len, legal_adj[:n])),
        "legal_outdegree_max": max(map(len, legal_adj[:n])),
        "policies": results,
        "full_active_scc_sizes": dict(sorted(Counter(map(len, scc)).items())),
        "full_active_scc_count": len(scc),
        "forced_pass_active_scc_sizes": dict(sorted(Counter(map(len, pass_scc)).items())),
        "forced_pass_active_scc_count": len(pass_scc),
        "draw_scc_sizes": dict(sorted(Counter(map(len, draw_scc)).items())),
        "draw_scc_count": len(draw_scc),
        "full_active_scc_outcome_counts": [dict(Counter(principal["value"][i] for i in c)) for c in scc[:3]],
        "c0": explain_state(board, states, principal, c0, actions),
        "c0_reachable_any_legal_active": sum(i < n for i in c0_all_legal),
        "c0_reachable_any_legal_terminal": sum(i >= n for i in c0_all_legal),
        "c0_reachable_with_forced_pass_active": sum(i < n for i in c0_with_pass),
        "c0_reachable_with_forced_pass_terminal": sum(i >= n for i in c0_with_pass),
        "c0_reachable_draw_preserving_states": len(c0_draw_reached),
        "c0_reachable_draw_preserving_spatial_constellations": len(c0_draw_constellations),
        "c0_opening_moves": opening_moves,
        "paper_223_fixtures": fixture_results,
        "center_lemma_validation": {"black_center_constellations": sum(center_checks.values()),
                                      "pair_counts": dict(center_checks), "exceptions": center_errors},
        "validation_222": {"active_vertices": n2, "terminal_vertices": len(s2) - n2,
                            "edges": sum(map(len, a2)), "counts": dict(Counter(sol2["value"][:n2])),
                            "fixture_outcomes": verified_fixtures, "certificate_check": check2,
                            **constellation_stats(b222, s2, ix2, n2, sol2)},
        "max_winning_example": explain_state(board, states, principal, max_win, actions),
        "max_losing_example": explain_state(board, states, principal, max_loss, actions),
        "compute_seconds": round(time.perf_counter() - started, 6),
    }
    examples = {"c0_draw_lasso": variation(board, states, principal, c0, actions),
                "max_forced_win": variation(board, states, principal, max_win, actions),
                "max_forced_loss": variation(board, states, principal, max_loss, actions),
                "zugzwang": variation(board, states, principal, zugzwang, actions)}
    graph = {"format": "abalone-full-graph-v1", "coordinates": board.coords,
             "labels": board.labels, "active_count": n, "states": states,
             "successors": legal_adj,
             "pass_successors": {str(i): principal["adj"][i] for i in principal["immobile"]},
             "actions": [{str(j): action for j, action in a.items()} for a in actions]}
    certificate = {"format": "abalone-wdl-certificate-v1", "active_count": n,
                   "policies": {p: {key: solutions[p][key] for key in ("value", "dtm", "strategy")}
                                for p in solutions}}
    output_json(output_dir / "summary.json", summary)
    output_json(output_dir / "examples.json", examples)
    output_json(output_dir / "full_graph.json.gz", graph)
    output_json(output_dir / "certificate.json.gz", certificate)
    with (output_dir / "tablebase.tsv").open("w") as f:
        f.write("id\tblack\tgray\tturn\tterminal\tpass_value\tpass_dtm\tstrategy_successor\tloss_value\tdraw_value\n")
        for i, (b, g, t) in enumerate(states):
            f.write("\t".join(map(str, (i, board.letters(b), board.letters(g), t, int(i >= n),
                                       principal["value"][i], principal["dtm"][i], principal["strategy"][i],
                                       solutions["loss"]["value"][i], solutions["draw"]["value"][i]))) + "\n")
    print(json.dumps({k: summary[k] for k in ("active_vertices", "terminal_vertices", "legal_edges",
                                             "internal_legal_edges", "ejection_edges", "full_active_scc_sizes",
                                             "draw_scc_sizes", "compute_seconds")}, indent=2))
    for p in solutions:
        print(p, results[p]["counts"], results[p]["paired_turn_values"], "max DTM", results[p]["max_dtm"])
    print("All rank certificates and 2x2x2 paper fixtures passed.")
    return board, states, index, legal_adj, actions, n, solutions, summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent / "results")
    arguments = parser.parse_args()
    run(arguments.output)
