"""Reproduce and verify the extension package without the original repository.

The supplied coordinate engine produces the certificate. A new ray/bitmask
engine checks all legal actions and independently solves by priority-queue
retrograde analysis. A separate certificate checker checks complete coverage,
W/L/D local conditions, exact distances, and strategy witnesses without solving.
The uploaded summary is compared by state names, never by missing graph IDs.
"""
from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import platform
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "source_input"))
import review_engine as supplied
import independent_engine as independent
from verify_certificate import FORMAT, POLICIES, require, verify
from io_utils import guard_output_directory, load_json


def dump(path: Path, value) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def canonical(state):
    return min(supplied.orbit(state))


def finite_horizons(states, policy, final_values, final_distances):
    """Direct finite-horizon minimax; no solved values used in the update."""
    adjacent = {s: supplied.successors(s, policy) for s in states}
    terminals = set().union(*adjacent.values()) - set(states)
    value = {s: 0 for s in states} | {s: -1 for s in terminals}
    if policy == "loss":
        for s in states:
            if not adjacent[s]:
                value[s] = -1
    first = {s: 0 if value[s] else None for s in value}
    rows = []
    signs = {-1: "L", 0: "D", 1: "W"}
    for horizon in range(14):
        rows.append({"horizon": horizon,
                     "counts": dict(Counter(signs[value[s]] for s in states)),
                     "differences_vs_unbounded_certificate": sum(
                         signs[value[s]] != final_values[s] for s in states)})
        for s in states:
            expected = (final_values[s] if final_distances[s] is not None and
                        final_distances[s] <= horizon else "D")
            require(signs[value[s]] == expected,
                    f"finite-horizon/DTM identity failed: {policy} {horizon} {s}")
        if horizon == 13:
            break
        next_value = value.copy()
        for s, children in adjacent.items():
            next_value[s] = (max(-value[c] for c in children) if children else
                             -1 if policy == "loss" else 0)
            require(value[s] == 0 or next_value[s] == value[s],
                    "resolved horizon value changed")
            if next_value[s] and first[s] is None:
                first[s] = horizon + 1
        value = next_value
    require(all(signs[value[s]] == final_values[s] and first[s] == final_distances[s]
                for s in states), "finite-horizon solver mismatch")
    return rows


def make_certificate(states, solutions):
    certificate = {"format": FORMAT, "policies": {}}
    for policy, (values, distances, _) in solutions.items():
        rows = {}
        for s in states:
            name, v, d = supplied.text(s), values[s], distances[s]
            actions = {tag: a["state"] for tag, a in supplied.legal(s).items()}
            if not actions and policy == "pass":
                actions = {"PASS": (s[0], s[1], 1 - s[2])}
            choice = None
            if actions:
                if v == "W":
                    choices = [tag for tag, child in actions.items()
                               if values[child] == "L" and distances[child] == d - 1]
                elif v == "L":
                    choices = [tag for tag, child in actions.items()
                               if values[child] == "W" and distances[child] == d - 1]
                else:
                    choices = [tag for tag, child in actions.items() if values[child] == "D"]
                require(bool(choices), f"missing strategy {policy} {name}")
                choice = min(choices)
            rows[name] = {"value": v, "distance": d, "move": choice}
        certificate["policies"][policy] = rows
    return certificate


def check_source_summary(states, solutions, horizons, source):
    values, distances, _ = solutions["pass"]
    independent_states = {independent.notation(s) for s in independent.all_states()}
    require(independent_states == {supplied.text(s) for s in states},
            "independent enumeration mismatch")
    I = {s for s in states if not supplied.legal(s)}
    predecessors_I = {s for s in states if any(a["state"] in I for a in supplied.legal(s).values())}
    # P is defined by rules, not by the desired distance 3.
    P = {s for s in predecessors_I if not any(a["ejection"] for a in supplied.legal(s).values())}
    predecessors_P = {s for s in states if any(a["state"] in P for a in supplied.legal(s).values())}
    require(len(states) == source["state_count"] == 8400, "source state count")
    edge_count = sum(len({a["state"] for a in supplied.legal(s).values()}) for s in states)
    require(edge_count == source["legal_geometric_edges"] == 55736, "source edge count")
    require(len(I) == 4 and len(predecessors_I) == source["immobility_predecessor_count"] == 28,
            "immobility/predecessor count")
    require(len(P) == source["non_immediate_winning_predecessor_count"] == 12, "P count")
    require(all(values[s] == "W" and distances[s] == 3 for s in P), "P distance")
    require(len(predecessors_P) == source["predecessors_of_non_immediate_winning_predecessors_count"] == 52,
            "predecessors of P")
    require(not {s for s in predecessors_P if values[s] == "L"}, "L predecessor of P found")
    require(source["loss_rule_unaffected_maximizer_boundary_count"] == 0 and
            source["loss_rule_boundary_representatives"] == [], "source empty boundary")

    for policy in POLICIES:
        expected = source["rule_results"][policy]
        require(horizons[policy] == expected["horizons"], f"source horizon rows: {policy}")
        require(max(d for d in solutions[policy][1].values() if d is not None) ==
                expected["maximum_distance"] == 12, f"source max distance: {policy}")
    changes = {}
    for policy in ("loss", "draw"):
        vv, dd, _ = solutions[policy]
        changed = {s for s in states if distances[s] != dd[s]}
        require(changed == (I | P if policy == "loss" else I), "distance support mismatch")
        actual = {supplied.text(s): {"value": values[s], "pass_distance": distances[s],
                  "new_value": vv[s], "new_distance": dd[s]} for s in changed}
        expected = {row["state"]: {k: row[k] for k in
                    ("value", "pass_distance", "new_value", "new_distance")}
                    for row in source["immobility_distance_changes"][policy]}
        require(actual == expected, f"source changed-state rows: {policy}")
        changes[policy] = [{"state": name, **row} for name, row in sorted(actual.items())]

    expected_reps = {row["state"]: row for row in source["predecessors_P3_representatives"]}
    require({supplied.text(canonical(s)) for s in predecessors_P} == set(expected_reps),
            "predecessor orbit coverage")
    for name, row in expected_reps.items():
        state = supplied.parse(name)
        require(row["value"] == values[state] and row["pass_distance"] == distances[state],
                "predecessor boundary value")
        require(row["orbit_size"] == len(supplied.orbit(state)), "predecessor orbit size")
        actual = {tag for tag, action in supplied.legal(state).items() if action["state"] in P}
        require(actual == set(row["moves_into_P3"]), "moves into P")

    tactics = source["non_immobilizing_three_ply_tactics"]
    for tactic in tactics:
        state = supplied.parse(tactic["root"])
        move = supplied.legal(state).get(tactic["first_move"])
        require(move is not None and not move["ejection"], "first tactic move")
        replies = supplied.legal(move["state"])
        require(bool(replies), "tactic immobilizes")
        branches = {row["opponent_reply"]: row for row in tactic["all_replies"]}
        require(set(replies) == set(branches), "tactic omits opponent reply")
        for tag, reply in replies.items():
            row = branches[tag]
            require(supplied.text(reply["state"]) == row["position"], "tactic successor")
            final = supplied.legal(reply["state"]).get(row["winning_action"])
            require(final is not None and final["ejection"] and
                    final["pushed"] == row["ejected_piece"], "tactic false ejection")

    for row in source["category_sharp_distance_bounds"]:
        for v in ("W", "L"):
            selected = [s for s in states if supplied.category(s) == row["category"] and values[s] == v]
            maximum = max(distances[s] for s in selected)
            maxima = [s for s in selected if distances[s] == maximum]
            actual = {"maximum_distance": maximum, "number_at_maximum": len(maxima),
                      "representatives": sorted({supplied.text(canonical(s)) for s in maxima})}
            require(actual == row[v], "source category bound")
    maxima = {supplied.text(s) for s in states if distances[s] == 12}
    require(maxima == {row["state"] for row in source["distance12_states"]} and len(maxima) == 24,
            "source distance-12 set")
    for row in source["distance12_states"]:
        require(row["value"] == "L" and row["pass_distance"] == 12, "source max-state value")
    return {"status": "PASS", "compared_by": "state notation, not missing original graph IDs",
            "unavailable_inputs": ["original results/full_graph.json.gz",
                                   "original results/certificate.json.gz", "original proofs/"],
            "original_input_hashes_reverified": False,
            "immobile_states": sorted(map(supplied.text, I)),
            "predecessors_I": len(predecessors_I), "P_size": len(P),
            "predecessors_P": len(predecessors_P), "L_predecessors_P": 0,
            "distance_changes": changes, "all_numeric_state_based_claims_match": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "recomputed")
    args = parser.parse_args()
    output = guard_output_directory(args.output)
    output.mkdir(parents=True, exist_ok=True)
    states = supplied.all_states()
    require(len(states) == len(set(states)) == 8400, "producer domain")
    source = load_json(ROOT / "source_input" / "additional_results.json")
    action_count = 0
    edges = 0
    for s in states:
        a, b = supplied.legal(s), independent.legal_moves(s)
        require(a == b, f"independent legal action mismatch: {supplied.text(s)}")
        action_count += len(a)
        edges += len({move["state"] for move in a.values()})
        # The independent explicit label permutations must match the supplied
        # coordinate transforms, including simultaneous color/turn exchange.
        encoded = independent.parse(supplied.text(s))
        orbit = {independent.notation(independent.transform(encoded, k, swap))
                 for k in range(4) for swap in (False, True)}
        require(orbit == {supplied.text(x) for x in supplied.orbit(s)}, "symmetry orbit mismatch")
    print(f"Compared all {len(states)} states, {action_count} actions, {edges} successor edges.", flush=True)

    solutions = {}
    horizons = {}
    independent_stats = {}
    for policy in POLICIES:
        values, distances, stats = supplied.solve(states, policy)
        iv, idt, istats = independent.solve(policy)
        for s in states:
            encoded = independent.parse(supplied.text(s))
            require((values[s], distances[s]) == (iv[encoded], idt[encoded]),
                    f"independent solver mismatch: {policy} {s}")
        solutions[policy] = values, distances, stats
        independent_stats[policy] = istats
        horizons[policy] = finite_horizons(states, policy, values, distances)
    certificate = make_certificate(states, solutions)
    checker = verify(certificate)
    comparison = check_source_summary(states, solutions, horizons, source)
    raw = (json.dumps(certificate, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode()
    with (output / "complete_certificate.json.gz").open("wb") as handle:
        with gzip.GzipFile(filename="", mode="wb", fileobj=handle, mtime=0) as stream:
            stream.write(raw)
    report = {
        "status": "PASS", "python": platform.python_version(),
        "optimized_execution": not __debug__,
        "scope": "Uploaded seven-file extension package only; original repository unavailable.",
        "domain": {"active_states": len(states), "geometric_actions": action_count,
                   "geometric_successor_edges": edges, "geometric_implementations": 2},
        "independent_solver": independent_stats,
        "certificate_checker": checker, "source_summary_comparison": comparison,
        "finite_horizons": horizons,
        "certificate_decompressed_sha256": hashlib.sha256(raw).hexdigest(),
        "source_file_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                              for p in sorted((ROOT / "source_input").iterdir()) if p.is_file()},
    }
    dump(output / "verification.json", report)
    print(json.dumps({"status": "PASS", "policies": checker["policies"],
                      "source_summary_comparison": "PASS"}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
