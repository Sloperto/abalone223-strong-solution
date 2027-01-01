"""Check the legal-history family with singleton saturation for every k >= 3.

The universal statement follows from the four-edge cycle, five-edge exit and
the symbolic visit counts proved in section 5 of
proofs/HISTORY_15PLY_COUNTEREXAMPLE.ko.md.  The
finite k=3,...,12 expansions below are implementation regressions only.  This
checker does not calculate or certify a winning distance: the separate
history15 certificate supplies the exact distance for the resulting static
game, and the accumulated-history theorem transfers it to this family.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

import independent_engine as engine
from history_game import abalone_game, require, saturated_set
from io_utils import guard_output_file, load_json

ROOT = Path(__file__).resolve().parents[1]
METHOD = ("Nine geometric basis edges and symbolic visit counts; finite "
          "k=3,...,12 expansions are regressions, not an exhaustive proof "
          "over thresholds. No WDL/DTM solver is used.")
CYCLE_NAMES = ("efg/cij;G", "efg/chi;B", "abg/chi;G", "abg/cij;B")
CYCLE_TAGS = ("ij→hi", "ef→ab", "hi→ij", "ab→ef")
EXIT_NAMES = ("efg/bij;B", "fgh/bij;G", "fgh/cij;B", "bgh/cij;G", "bgh/cej;B")
EXIT_TAGS = ("c→b", "e→h", "b→c", "f→b", "i→e")


def history_family(k):
    """Expand H_k: (A B C D)^(k-2) A E1 E2 E3 E4 S."""
    require(type(k) is int and k >= 3, "family requires an integer k >= 3")
    names = CYCLE_NAMES * (k - 2) + (CYCLE_NAMES[0],) + EXIT_NAMES
    tags = CYCLE_TAGS * (k - 2) + EXIT_TAGS
    require(len(names) == len(tags) + 1, "history/action length mismatch")
    return tuple(engine.parse(name) for name in names), tags


def expected_visits(k):
    result = {engine.parse(CYCLE_NAMES[0]): k - 1}
    result.update({engine.parse(name): k - 2 for name in CYCLE_NAMES[1:]})
    result.update({engine.parse(name): 1 for name in EXIT_NAMES})
    return Counter(result)


def verify_basis():
    names = CYCLE_NAMES + EXIT_NAMES
    states = tuple(engine.parse(name) for name in names)
    require(len(set(states)) == 9, "cycle and exit states are not pairwise distinct")
    require(all(engine.notation(state) == name for name, state in zip(names, states)),
            "noncanonical state notation")
    records = []
    source_names = CYCLE_NAMES + (CYCLE_NAMES[0],) + EXIT_NAMES[:-1]
    target_names = CYCLE_NAMES[1:] + (CYCLE_NAMES[0],) + EXIT_NAMES
    tags = CYCLE_TAGS + EXIT_TAGS
    for source_name, tag, target_name in zip(source_names, tags, target_names):
        source, target = engine.parse(source_name), engine.parse(target_name)
        moves = [move for move in engine.moves(source) if move.tag == tag]
        require(len(moves) == 1, "basis action is not uniquely legal: " + tag)
        require(not moves[0].ejection and moves[0].successor == target,
                "incorrect or terminal basis edge: " + source_name + " " + tag)
        require(target[2] == 1 - source[2], "basis edge does not alternate turns")
        records.append({"from": source_name, "move": tag, "to": target_name,
                        "ejection": False})
    require(len(records) == 9, "wrong number of basis edges")
    return states, records


def verify_attachment(path):
    """Bind the supplied nine-ply example to H_3, ignoring its status claims."""
    data = load_json(path)
    require(type(data) is dict, "history input is not an object")
    require(type(data.get("k")) is int and data["k"] == 3, "input threshold is not 3")
    require(data.get("root") == EXIT_NAMES[-1], "input root differs from H_3")
    require(type(data.get("history")) is list, "input history is not a list")
    expected, tags = history_family(3)
    require(len(data["history"]) == len(expected), "input history length differs from H_3")
    for row, state, tag in zip(data["history"], expected, tags + (None,)):
        require(type(row) is dict and set(row) == {"state", "move"},
                "history row has incorrect fields")
        require(row["state"] == engine.notation(state) and row["move"] == tag,
                "input history/action differs from H_3")
    return {"file": path.name, "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "matches_family_at_k": 3, "claimed_status_or_distance_used": False}


def run(history_path):
    states, edges = verify_basis()
    source = verify_attachment(history_path)
    result = {"status": "PASS", "method": METHOD, "source": source,
              "distinct_basis_states": len(states), "basis_edges": edges,
              "universal_family": {
                  "thresholds": "all integers k >= 3",
                  "history": "(A B C D)^(k-2) A E1 E2 E3 E4 S",
                  "history_plies": "4k-3", "state_occurrences": "4k-2",
                  "visit_counts": {CYCLE_NAMES[0]: "k-1",
                                   **{name: "k-2" for name in CYCLE_NAMES[1:]},
                                   **{name: "1" for name in EXIT_NAMES}},
                  "F": [CYCLE_NAMES[0]], "root": EXIT_NAMES[-1],
                  "root_in_F": False,
                  "distance_claim_certified_here": False}, "policies": {}}
    total_cases = 0
    saturated = frozenset((engine.parse(CYCLE_NAMES[0]),))
    for policy in ("pass", "loss", "draw"):
        game = abalone_game(policy)
        require(all(state not in game.terminal for state in states),
                "basis history is originally terminal under " + policy)
        for row in edges:
            source_state, target = engine.parse(row["from"]), engine.parse(row["to"])
            require(sum(edge.tag == row["move"] and edge.target == target
                        for edge in game.actions[source_state]) == 1,
                    "basis action missing from policy graph")
        cases = []
        for k in range(3, 13):
            history, tags = history_family(k)
            require(len(tags) == 4 * k - 3 and len(history) == 4 * k - 2,
                    "incorrect family length")
            for source_state, tag, target in zip(history, tags, history[1:]):
                require(sum(edge.tag == tag and edge.target == target
                            for edge in game.actions[source_state]) == 1,
                        "expanded family has an illegal labeled transition")
            forbidden, visits = saturated_set(game, history, k)
            require(visits == expected_visits(k), "incorrect expanded visit counts")
            require(forbidden == saturated, "expanded history has the wrong F")
            require(history[-1] == engine.parse(EXIT_NAMES[-1]) and
                    history[-1] not in forbidden, "incorrect family endpoint")
            cases.append({"k": k, "history_plies": len(tags),
                          "F": sorted(engine.notation(state) for state in forbidden),
                          "visits": {engine.notation(state): n
                                     for state, n in sorted(visits.items())}})
            total_cases += 1
        result["policies"][policy] = {"nonterminal_basis_states": len(states),
                                      "legal_basis_actions": len(edges),
                                      "expanded_regressions": cases}
    result["expanded_policy_cases"] = total_cases
    result["all_thresholds_proved_by"] = ("symbolic counts and the nine checked basis "
                                          "edges, not the finite expansions")
    return result


def main():
    parser = argparse.ArgumentParser(description=METHOD)
    parser.add_argument("--history", type=Path,
                        default=ROOT / "provenance/legal_15ply_history.json")
    parser.add_argument("--output", type=Path,
                        default=ROOT / ".recomputed_history15_family.json")
    args = parser.parse_args()
    output = guard_output_file(args.output, inputs=(args.history,))
    result = run(args.history)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": "PASS", "basis_edges": len(result["basis_edges"]),
                      "distinct_basis_states": result["distinct_basis_states"],
                      "expanded_policy_cases": result["expanded_policy_cases"],
                      "distance_claim_certified_here": False}, ensure_ascii=False))


if __name__ == "__main__":
    main()
