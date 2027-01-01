#!/usr/bin/env python3
"""Verify the exported Abalone graph and certificates without importing solve.py.

Run from any directory:

    python3 /path/to/abalone223/verify.py

The verifier reads ``results/full_graph.json.gz`` and ``certificate.json.gz``;
it checks every geometric move set against the independently written coordinate
solver, reconstructs each exported action witness, validates the WDL/rank and
strategy certificate directly on the exported graph, and compares every active
state's WDL/DTM against independent synchronous least-fixed-point sweeps.

Only Python's standard library and the accompanying ``independent.py`` are used.
The root implementation's move generator and retrograde solver are never imported.
"""

from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
from math import comb
from pathlib import Path
import time

import independent


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def read_json_gzip(path: Path) -> dict:
    require(path.stat().st_size > 0, f"Empty input: {path}")
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        return json.load(stream)


def mask_tuple(mask: int, squares: int) -> tuple[int, ...]:
    require(type(mask) is int and 0 <= mask < (1 << squares), f"Invalid mask: {mask!r}")
    return tuple(i for i in range(squares) if mask & (1 << i))


def decode_state(raw: list[int], squares: int) -> independent.State:
    require(len(raw) == 3, f"State must have three components: {raw!r}")
    b, g, turn = raw
    require(type(turn) is int and turn in (0, 1), f"Invalid side to move: {turn!r}")
    bt, gt = mask_tuple(b, squares), mask_tuple(g, squares)
    require(not (b & g), f"Overlapping pieces: {raw!r}")
    return bt, gt, turn


def action_witness_check(source: independent.State, target: independent.State,
                         action: dict, coords: tuple[tuple[int, int], ...],
                         labels: str) -> None:
    """Replay a declared move from physical rules, independently of move listing."""
    board = set(coords)
    label_to_point = dict(zip(labels, coords))
    point_to_index = {point: index for index, point in enumerate(coords)}

    def points(text: str) -> set[tuple[int, int]]:
        require(type(text) is str and len(text) == len(set(text)), f"Invalid piece labels: {text!r}")
        require(set(text) <= set(labels), f"Unknown square in {text!r}")
        return {label_to_point[label] for label in text}

    direction = tuple(action["direction"])
    require(direction in independent.DIRECTIONS, f"Invalid move direction: {direction!r}")
    dx, dy = direction

    def translated(group: set[tuple[int, int]]) -> set[tuple[int, int]]:
        return {(x + dx, y + dy) for x, y in group}

    black = {coords[i] for i in source[0]}
    gray = {coords[i] for i in source[1]}
    own, opponent = (black, gray) if source[2] == 0 else (gray, black)
    occupied = own | opponent
    group = points(action["group"])
    pushed = points(action["pushed"])
    require(1 <= len(group) <= 3 and group <= own, "The selected group is not 1–3 own pieces")

    axes = []
    if len(group) > 1:
        for ux, uy in ((1, 0), (0, 1), (-1, 1)):
            for x, y in group:
                if {(x + k * ux, y + k * uy) for k in range(len(group))} == group:
                    axes.append((ux, uy))
        require(len(axes) == 1, "Selected pieces do not form one contiguous straight group")
    inline = len(group) > 1 and direction in (axes[0], (-axes[0][0], -axes[0][1]))
    shifted = translated(group)
    require(shifted <= board, "An own piece leaves the board")
    require(points(action["destination"]) == shifted, "Declared destinations do not match translation")
    entering = shifted - group
    require(not (entering & own), "Move is blocked by another own piece")

    if pushed:
        require(inline and len(pushed) < len(group), "Push is not inline or lacks strict numerical superiority")
        require(pushed <= opponent and len(entering) == 1, "Push does not begin at the leading destination")
        cursor = next(iter(entering))
        chain = set()
        while cursor in opponent:
            chain.add(cursor)
            cursor = (cursor[0] + dx, cursor[1] + dy)
        require(chain == pushed, "Declared pushed pieces differ from the entire contiguous opposing line")
        require(cursor not in occupied, "Push is blocked beyond the opposing line")
        expected_kind = "push"
    else:
        require(not (entering & occupied), "Unopposed movement enters an occupied square")
        expected_kind = "single" if len(group) == 1 else "inline" if inline else "broadside"

    require(action["kind"] == expected_kind, "Action kind does not match its physical motion")
    shifted_opponent = translated(pushed)
    ejected = shifted_opponent - board
    require(len(ejected) <= 1, "More than one opponent piece leaves in one move")
    require(type(action["ejection"]) is bool and action["ejection"] == bool(ejected), "Ejection flag is incorrect")
    new_own = (own - group) | shifted
    new_opponent = (opponent - pushed) | (shifted_opponent & board)
    own_indexes = tuple(sorted(point_to_index[point] for point in new_own))
    opponent_indexes = tuple(sorted(point_to_index[point] for point in new_opponent))
    replayed = ((own_indexes, opponent_indexes, 1 - source[2]) if source[2] == 0
                else (opponent_indexes, own_indexes, 1 - source[2]))
    require(replayed == target, f"Action replay yields {replayed!r}, not {target!r}")


def verify_certificates(graph: dict, certificate: dict, states: list[independent.State],
                        state_ids: dict[independent.State, int], transforms: list[tuple[str, list[int]]]) -> dict:
    """Check local proof equations; this function does not solve the root graph."""
    total = len(states)
    active = graph["active_count"]
    require(certificate["format"] == "abalone-wdl-certificate-v1", "Unknown certificate format")
    require(certificate["active_count"] == active, "Graph/certificate active-count disagreement")
    require(set(certificate["policies"]) == {"draw", "loss", "pass"}, "Certificate must include all three policies")
    reports = {}
    for policy, proof in sorted(certificate["policies"].items()):
        values, distances, strategy = proof["value"], proof["dtm"], proof["strategy"]
        require(len(values) == len(distances) == len(strategy) == total, f"{policy}: certificate lengths disagree")
        geometric_successors = graph["successors"]
        graph_children = [tuple(row) for row in geometric_successors]
        if policy == "pass":
            for raw_source, targets in graph["pass_successors"].items():
                source = int(raw_source)
                require(not graph_children[source], "Compulsory pass is attached to a mobile state")
                graph_children[source] = tuple(targets)

        strategies_checked = 0
        for source in range(total):
            value, rank, chosen = values[source], distances[source], strategy[source]
            require(value in {"W", "D", "L"}, f"{policy}/{source}: invalid WDL label")
            children = graph_children[source]
            if source >= active:
                require(value == "L" and rank == 0 and chosen is None and not children,
                        f"{policy}/{source}: ejection terminal is not a rank-zero loss")
                continue
            if not children:
                expected = "D" if policy == "draw" else "L"
                require(value == expected and rank == (None if expected == "D" else 0) and chosen is None,
                        f"{policy}/{source}: immobility convention is not satisfied")
                continue
            require(type(chosen) is int and chosen in children, f"{policy}/{source}: illegal strategy edge")
            strategies_checked += 1
            if value == "W":
                losing_children = [child for child in children if values[child] == "L"]
                require(bool(losing_children), f"{policy}/{source}: W has no L option")
                require(type(rank) is int and rank > 0, f"{policy}/{source}: W lacks a positive integer rank")
                require(all(type(distances[child]) is int for child in losing_children),
                        f"{policy}/{source}: a losing child lacks a rank")
                minimum = min(distances[child] for child in losing_children)
                require(rank == minimum + 1, f"{policy}/{source}: winning distance violates Bellman equality")
                require(values[chosen] == "L" and distances[chosen] == minimum,
                        f"{policy}/{source}: strategy is not a shortest forced win")
            elif value == "L":
                require(all(values[child] == "W" for child in children), f"{policy}/{source}: L has a non-W option")
                require(type(rank) is int and rank > 0, f"{policy}/{source}: L lacks a positive integer rank")
                require(all(type(distances[child]) is int for child in children),
                        f"{policy}/{source}: a winning child lacks a rank")
                maximum = max(distances[child] for child in children)
                require(rank == maximum + 1, f"{policy}/{source}: losing distance violates Bellman equality")
                require(distances[chosen] == maximum, f"{policy}/{source}: strategy does not maximize resistance")
            else:
                require(rank is None, f"{policy}/{source}: D is assigned a finite termination distance")
                require(all(values[child] != "L" for child in children), f"{policy}/{source}: D has a winning option")
                require(any(values[child] == "D" for child in children), f"{policy}/{source}: D lacks a D continuation")
                require(values[chosen] == "D", f"{policy}/{source}: draw strategy leaves D")

        # A second solver recomputes values/remoteness from independent moves.
        other = independent.solve(no_move_policy=policy)
        for root_id, state in enumerate(states[:active]):
            independent_id = other["indexes"][state]
            require(values[root_id] == other["values"][independent_id],
                    f"{policy}/{root_id}: independent WDL disagreement at {state!r}")
            require(distances[root_id] == other["distance"][independent_id],
                    f"{policy}/{root_id}: independent DTM disagreement at {state!r}")

        law_checks = 0
        for name, mapping in transforms:
            for source, transformed in enumerate(mapping):
                require(values[source] == values[transformed] and distances[source] == distances[transformed],
                        f"{policy}/{source}: WDL/DTM violates {name}")
                law_checks += 1

        reports[policy] = {
            "certificate_vertices_checked": total,
            "active_wdl_compared_with_independent_solver": active,
            "active_dtm_compared_with_independent_solver": active,
            "ejection_terminals_verified": total - active,
            "legal_optimal_strategy_edges_checked": strategies_checked,
            "geometric_and_color_value_rank_law_checks": law_checks,
            "active_wdl_counts": dict(sorted(Counter(values[:active]).items())),
            "active_maximum_finite_dtm": max(rank for rank in distances[:active] if rank is not None),
            "rank_bellman_and_draw_invariant_verified": True,
        }
    return reports


def verify(graph_path: Path, certificate_path: Path) -> dict:
    start = time.monotonic()
    graph, certificate = read_json_gzip(graph_path), read_json_gzip(certificate_path)
    require(graph["format"] == "abalone-full-graph-v1", "Unknown graph format")
    coords = tuple(tuple(point) for point in graph["coordinates"])
    labels = graph["labels"]
    require(coords == independent.COORDS and labels == independent.LABELS, "Exported board geometry/labels disagree")
    active = graph["active_count"]
    require(active == 2 * comb(10, 3) * comb(7, 3), "Active count differs from exhaustive combinatorial count")
    states = [decode_state(raw, len(coords)) for raw in graph["states"]]
    state_ids = {state: index for index, state in enumerate(states)}
    require(len(state_ids) == len(states), "Graph contains duplicate vertices")
    require(set(states[:active]) == set(independent.all_states()), "Active vertices omit or add a placement/turn")
    require(len(graph["successors"]) == len(graph["actions"]) == len(states), "Graph array lengths differ")
    expected_terminals = set()
    edge_count = 0
    ejection_edges = 0
    action_kinds = Counter()
    immobile = []

    for source, state in enumerate(states):
        child_ids = graph["successors"][source]
        require(len(child_ids) == len(set(child_ids)), f"{source}: duplicate successor ID")
        require(all(type(child) is int and 0 <= child < len(states) for child in child_ids),
                f"{source}: successor outside graph")
        require(set(graph["actions"][source]) == {str(child) for child in child_ids},
                f"{source}: action keys differ from successor set")
        if source >= active:
            own_count = len(state[state[2]])
            opponent_count = len(state[1 - state[2]])
            require(own_count == 2 and opponent_count == 3 and not child_ids,
                    f"{source}: incorrect ejection terminal")
            continue
        if not child_ids:
            immobile.append(source)
        actual = {states[child] for child in child_ids}
        expected = independent.successor_boards(*state)
        require(actual == expected,
                f"{source}: independent move-set mismatch; missing={expected-actual!r}, extra={actual-expected!r}")
        expected_terminals.update(child for child in expected if len(child[0]) != 3 or len(child[1]) != 3)
        edge_count += len(child_ids)
        for child in child_ids:
            require(states[child][2] == 1 - state[2], f"{source}->{child}: turn did not alternate")
            action = graph["actions"][source][str(child)]
            try:
                action_witness_check(state, states[child], action, coords, labels)
            except Exception as error:
                raise ValueError(f"Invalid action witness {source}->{child}: {error}") from error
            action_kinds[action["kind"]] += 1
            ejection_edges += child >= active

    require(set(states[active:]) == expected_terminals, "Terminal vertex set differs from all reachable ejections")
    require(set(map(int, graph["pass_successors"])) == set(immobile), "Compulsory passes omit/add an immobile state")
    for source in immobile:
        black, gray, turn = states[source]
        require(graph["pass_successors"][str(source)] == [state_ids[(black, gray, 1 - turn)]],
                f"{source}: compulsory pass changes pieces or does not alternate")

    # Check every graph row under all four physical symmetries and color swap.
    transforms = []
    for number, permutation in enumerate(independent.geometric_permutations(coords)):
        mapping = []
        for black, gray, turn in states:
            transformed = (tuple(sorted(permutation[i] for i in black)),
                           tuple(sorted(permutation[i] for i in gray)), turn)
            require(transformed in state_ids, "Graph vertices are not closed under a board symmetry")
            mapping.append(state_ids[transformed])
        transforms.append((f"board_symmetry_{number}", mapping))
    transforms.append(("color_swap", [state_ids[(gray, black, 1 - turn)] for black, gray, turn in states]))
    graph_law_rows = 0
    graph_law_edges = 0
    successor_sets = [set(row) for row in graph["successors"]]
    for name, mapping in transforms:
        for source, transformed in enumerate(mapping):
            require({mapping[child] for child in successor_sets[source]} == successor_sets[transformed],
                    f"{source}: move graph violates {name}")
            graph_law_rows += 1
            graph_law_edges += len(successor_sets[source])

    policy_reports = verify_certificates(graph, certificate, states, state_ids, transforms)
    return {
        "format": "abalone-independent-verification-v1",
        "passed": True,
        "method": "Independent coordinate move generation and synchronous least-fixed-point WDL/DTM; direct graph proof checks",
        "root_solver_imported": False,
        "inputs_sha256": {
            graph_path.name: hashlib.sha256(graph_path.read_bytes()).hexdigest(),
            certificate_path.name: hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
        },
        "active_states_exhaustively_compared": active,
        "distinct_terminal_states_exhaustively_compared": len(expected_terminals),
        "total_vertices": len(states),
        "geometric_edges_exhaustively_compared": edge_count,
        "nonterminal_geometric_edges": edge_count - ejection_edges,
        "ejection_edges": ejection_edges,
        "action_witnesses_replayed": edge_count,
        "action_kind_counts": dict(sorted(action_kinds.items())),
        "immobile_states": immobile,
        "compulsory_pass_edges_checked": len(immobile),
        "graph_symmetry_and_color_checks": {
            "transformations": len(transforms),
            "vertex_rows": graph_law_rows,
            "edge_images": graph_law_edges,
        },
        "policies": policy_reports,
        "total_active_wdl_comparisons": sum(row["active_wdl_compared_with_independent_solver"] for row in policy_reports.values()),
        "total_active_dtm_comparisons": sum(row["active_dtm_compared_with_independent_solver"] for row in policy_reports.values()),
        "total_certificate_vertices_checked": sum(row["certificate_vertices_checked"] for row in policy_reports.values()),
        "elapsed_seconds": round(time.monotonic() - start, 3),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, default=Path(__file__).resolve().parent / "results")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = verify(args.data_dir / "full_graph.json.gz", args.data_dir / "certificate.json.gz")
    text = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    output = args.output or args.data_dir / "verification.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
