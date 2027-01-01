#!/usr/bin/env python3
"""Independent, standard-library exhaustive 2 x 2 x 3 Abalone solver.

This implementation uses coordinate sets, explicit piece-subset translations,
and synchronous least-fixed-point sweeps.  It deliberately does not share the
bitboard move generation or queue retrograde algorithm of the other solver.

Rules: each player has three pieces; the first ejection wins; an infinite play
is a draw.  The geometric move generator does not allow passing.  The solver
separately supports three conventions for the four immobile 2 x 2 x 3 states:
``loss`` (the default), ``draw``, and ``pass`` (a compulsory turn transfer only
when no geometric move exists).  Repeated positions remain graph vertices and
are never treated as terminal draws during the fixed-point calculation.
"""

from __future__ import annotations

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import time


COORDS = ((0, 0), (1, 0), (2, 0), (-1, 1), (0, 1),
          (1, 1), (2, 1), (-1, 2), (0, 2), (1, 2))
DIRECTIONS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
AXES = DIRECTIONS[:3]
LABELS = "abcdefghij"
State = tuple[tuple[int, ...], tuple[int, ...], int]
WIN, DRAW, LOSS = "W", "D", "L"


def add(point: tuple[int, int], direction: tuple[int, int]) -> tuple[int, int]:
    return point[0] + direction[0], point[1] + direction[1]


def contiguous_axis(group: set[tuple[int, int]]) -> tuple[int, int] | None:
    """Return an unoriented line axis iff a group of at least two is contiguous."""
    for axis in AXES:
        for start in group:
            run = {start}
            cursor = start
            for _ in range(len(group) - 1):
                cursor = add(cursor, axis)
                run.add(cursor)
            if run == group:
                return axis
    return None


def successor_boards(
    black_tuple: tuple[int, ...], gray_tuple: tuple[int, ...], turn: int,
    coords: tuple[tuple[int, int], ...] = COORDS,
    pieces: int = 3,
) -> set[State]:
    """Enumerate resulting boards, including terminal boards after an ejection.

    Input and output positions use sorted integer square indexes.  ``turn=0``
    means Black moves.  Terminal successors contain only two opponent pieces;
    they have no successors if this function is called on them.
    """
    if len(black_tuple) != pieces or len(gray_tuple) != pieces:
        return set()
    square_index = {point: index for index, point in enumerate(coords)}
    board = set(coords)
    black = {coords[index] for index in black_tuple}
    gray = {coords[index] for index in gray_tuple}
    own, opposing = (black, gray) if turn == 0 else (gray, black)
    occupied = own | opposing
    result: set[State] = set()

    def record(new_own: set[tuple[int, int]], new_opposing: set[tuple[int, int]]) -> None:
        a = tuple(sorted(square_index[point] for point in new_own))
        b = tuple(sorted(square_index[point] for point in new_opposing))
        result.add((a, b, 1 - turn) if turn == 0 else (b, a, 1 - turn))

    for size in (1, 2, 3):
        for subset in combinations(own, size):
            group = set(subset)
            axis = contiguous_axis(group) if size > 1 else None
            if size > 1 and axis is None:
                continue
            for direction in DIRECTIONS:
                translated = {add(point, direction) for point in group}
                if not translated <= board:
                    continue  # A moving player's own marble cannot leave.
                entering = translated - group
                if not entering & occupied:
                    record((own - group) | translated, opposing)
                    continue
                if entering & own:
                    continue
                # A broadside movement may never push.  For a single piece,
                # equality/size tests below would also reject every push.
                if size == 1 or direction not in (axis, (-axis[0], -axis[1])):
                    continue
                assert len(entering) == 1
                first = next(iter(entering))
                pushed: set[tuple[int, int]] = set()
                cursor = first
                while cursor in opposing:
                    pushed.add(cursor)
                    cursor = add(cursor, direction)
                if not pushed or len(pushed) >= size:
                    continue
                if cursor in occupied:
                    continue  # An allied marble cannot be pushed indirectly.
                shifted_opposing = {add(point, direction) for point in pushed}
                shifted_opposing &= board
                record((own - group) | translated, (opposing - pushed) | shifted_opposing)
    return result


def all_states(coords: tuple[tuple[int, int], ...] = COORDS, pieces: int = 3) -> list[State]:
    """Every disjoint placement with equal piece counts and either side to move."""
    universe = set(range(len(coords)))
    return [(black, gray, turn)
            for black in combinations(range(len(coords)), pieces)
            for gray in combinations(sorted(universe - set(black)), pieces)
            for turn in (0, 1)]


def geometric_permutations(coords: tuple[tuple[int, int], ...]) -> tuple[tuple[int, ...], ...]:
    """Find actual board symmetries among the 12 hexagonal lattice isometries."""
    n = len(coords)
    sx, sy = sum(x for x, y in coords), sum(y for x, y in coords)
    centered = tuple((n * x - sx, n * y - sy) for x, y in coords)
    indexes = {point: index for index, point in enumerate(centered)}
    permutations = set()
    for reflect in (False, True):
        for rotations in range(6):
            transformed = []
            for x, y in centered:
                if reflect:
                    x, y = y, x
                for _ in range(rotations):
                    x, y = -y, x + y
                transformed.append((x, y))
            if set(transformed) == set(centered):
                permutations.add(tuple(indexes[point] for point in transformed))
    return tuple(sorted(permutations))


def orbit_representative(black: tuple[int, ...], gray: tuple[int, ...],
                         permutations: tuple[tuple[int, ...], ...],
                         allow_color_swap: bool = False) -> tuple[tuple[int, ...], tuple[int, ...]]:
    options = []
    for permutation in permutations:
        b = tuple(sorted(permutation[x] for x in black))
        g = tuple(sorted(permutation[x] for x in gray))
        options.append((b, g))
        if allow_color_swap:
            options.append((g, b))
    return min(options)


def solve(coords: tuple[tuple[int, int], ...] = COORDS, pieces: int = 3,
          no_move_policy: str = "loss") -> dict:
    if no_move_policy not in {"loss", "draw", "pass"}:
        raise ValueError("no_move_policy must be loss, draw, or pass")
    started = time.monotonic()
    states = all_states(coords, pieces)
    indexes = {state: index for index, state in enumerate(states)}
    successors: list[tuple[int, ...]] = []
    terminal_successors: list[tuple[State, ...]] = []
    for state in states:
        resulting = successor_boards(*state, coords=coords, pieces=pieces)
        successors.append(tuple(sorted(indexes[child] for child in resulting
                                       if len(child[0]) == len(child[1]) == pieces)))
        terminal_successors.append(tuple(sorted(child for child in resulting
                                               if len(child[0]) != pieces or len(child[1]) != pieces)))

    immobile_states = [index for index in range(len(states))
                      if not successors[index] and not terminal_successors[index]]
    if no_move_policy == "pass":
        for index in immobile_states:
            black, gray, turn = states[index]
            successors[index] = (indexes[(black, gray, 1 - turn)],)

    # An ejection leads to a terminal loss for the next player.  As all
    # terminal boards are equivalent for WDL, seed those predecessors as W.
    values: list[str | None] = [None] * len(states)
    distance: list[int | None] = [None] * len(states)
    seed = Counter()
    for index in range(len(states)):
        if terminal_successors[index]:
            values[index], distance[index] = WIN, 1
            seed[WIN] += 1
        elif not successors[index]:
            if no_move_policy == "loss":
                values[index], distance[index] = LOSS, 0
                seed[LOSS] += 1
            else:
                values[index] = DRAW
                seed[DRAW] += 1

    rounds = [{"round": 0, "new_wins": seed[WIN], "new_losses": seed[LOSS]}]
    while True:
        updates: list[tuple[int, str, int]] = []
        for index, children in enumerate(successors):
            if values[index] is not None:
                continue
            losing_children = [child for child in children if values[child] == LOSS]
            if losing_children:
                updates.append((index, WIN, 1 + min(distance[child] for child in losing_children)))
            elif children and all(values[child] == WIN for child in children):
                updates.append((index, LOSS, 1 + max(distance[child] for child in children)))
        if not updates:
            break
        for index, value, dtm in updates:
            values[index], distance[index] = value, dtm
        counts = Counter(value for _, value, _ in updates)
        rounds.append({"round": len(rounds), "new_wins": counts[WIN], "new_losses": counts[LOSS]})

    values = [value or DRAW for value in values]

    # Independently check all fixed-point and remoteness equations, including
    # the memoryless draw invariant: a D state has a D child and no L child.
    for index, value in enumerate(values):
        children = successors[index]
        if value == WIN:
            options = [distance[child] + 1 for child in children if values[child] == LOSS]
            if terminal_successors[index]:
                options.append(1)
            assert options and distance[index] == min(options)
        elif value == LOSS:
            assert not terminal_successors[index]
            assert all(values[child] == WIN for child in children)
            assert distance[index] == (1 + max(distance[child] for child in children) if children else 0)
        else:
            assert not terminal_successors[index]
            assert all(values[child] != LOSS for child in children)
            assert not children or any(values[child] == DRAW for child in children)
            assert distance[index] is None

    by_turn = {str(turn): dict(sorted(Counter(values[index] for index, state in enumerate(states)
                                             if state[2] == turn).items())) for turn in (0, 1)}
    paired = Counter(values[indexes[(black, gray, 0)]] + values[indexes[(black, gray, 1)]]
                     for black, gray, turn in states if turn == 0)
    terminal_states = set(child for row in terminal_successors for child in row)
    maximum = max(dtm for dtm in distance if dtm is not None)
    permutations = geometric_permutations(coords)
    orbits = {orbit_representative(black, gray, permutations)
              for black, gray, turn in states if turn == 0}
    color_orbits = {orbit_representative(black, gray, permutations, True)
                    for black, gray in orbits}
    orbit_pairs = Counter(values[indexes[(black, gray, 0)]] + values[indexes[(black, gray, 1)]]
                          for black, gray in orbits)
    summary = {
        "implementation": "independent coordinate-set translation; synchronous least-fixed-point sweeps",
        "coords": [list(point) for point in coords],
        "pieces_per_player": pieces,
        "no_move_policy": no_move_policy,
        "nonterminal_states": len(states),
        "nonterminal_edges": sum(map(len, successors)),
        "terminal_edges": sum(map(len, terminal_successors)),
        "distinct_terminal_states": len(terminal_states),
        "no_legal_move_states": len(immobile_states),
        "wdl_total": dict(sorted(Counter(values).items())),
        "wdl_by_turn": by_turn,
        "paired_side_to_move_values": dict(sorted(paired.items())),
        "geometric_symmetry_count": len(permutations),
        "colored_constellation_orbits": len(orbits),
        "constellation_orbits_allowing_color_swap": len(color_orbits),
        "colored_orbit_paired_values": dict(sorted(orbit_pairs.items())),
        "maximum_forced_plies": maximum,
        "distance_distribution": dict(sorted(Counter(distance[index] for index, value in enumerate(values)
                                                       if value != DRAW).items())),
        "max_distance_examples": [states[index] for index, dtm in enumerate(distance) if dtm == maximum][:20],
        "sweep_rounds": rounds,
        "elapsed_seconds": round(time.monotonic() - started, 3),
        "fixed_point_and_distance_equations_verified": True,
    }
    if coords == COORDS:
        fixtures = {
            "C0": ("cgj", "adh"), "C1": ("cfg", "adh"),
            "C2": ("cfg", "ade"), "C3": ("cfg", "deh"),
            "C4": ("bfg", "ade"), "C5": ("bcg", "ade"),
            "C6": ("bfg", "dei"), "C7": ("bcg", "dei"),
            "C8": ("cfg", "dei"), "abc_vs_hij": ("abc", "hij"),
        }
        summary["fixtures"] = {}
        for name, (black, gray) in fixtures.items():
            key = (tuple(LABELS.index(x) for x in black), tuple(LABELS.index(x) for x in gray))
            summary["fixtures"][name] = {"black": black, "gray": gray,
                                        "black_turn": values[indexes[key + (0,)]],
                                        "gray_turn": values[indexes[key + (1,)]]}
    return {"summary": summary, "states": states, "successors": successors,
            "terminal_successors": terminal_successors, "values": values,
            "distance": distance, "indexes": indexes}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-json", type=Path)
    parser.add_argument("--validate-222", action="store_true")
    parser.add_argument("--no-move-policy", choices=("loss", "draw", "pass"), default="loss")
    args = parser.parse_args()
    result = solve(no_move_policy=args.no_move_policy)
    summary = result["summary"]
    if args.validate_222:
        board222 = ((0, 0), (1, 0), (-1, 1), (0, 1), (1, 1), (-1, 2), (0, 2))
        summary["validation_222"] = solve(board222, pieces=2, no_move_policy=args.no_move_policy)["summary"]
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    if args.output_json:
        args.output_json.parent.mkdir(parents=True, exist_ok=True)
        args.output_json.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
