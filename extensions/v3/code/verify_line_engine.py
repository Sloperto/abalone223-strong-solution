"""Integrate the reviewer's independent line engine through a strict wrapper.

The graph and finite-horizon solution are built by the unchanged attached
maximal-line implementation.  This wrapper compares every action field it
exposes, all policy values/distances, and center-preserving times.  Its active
input reader and output path handling use the shared strict I/O module.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

import independent_engine as rules
from io_utils import ROOT, guard_output_file, load_json


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(certificate_path):
    source = ROOT / "review_input/line_engine_review.py"
    spec = importlib.util.spec_from_file_location("attached_line_engine", source)
    require(spec is not None and spec.loader is not None, "cannot load attached line engine")
    line = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = line
    spec.loader.exec_module(line)
    graph = line.Graph()
    indexed = {line.name(s): s for s in graph.states}
    require(len(indexed) == len(graph.states) == 8400, "line-engine state coverage")
    require(set(indexed) == {rules.notation(s) for s in rules.all_states()}, "engine domain mismatch")
    action_count = 0
    for state, actions in zip(graph.states, graph.actions):
        name = line.name(state)
        left = {a.tag: (line.name(a.successor), a.ejection, a.pushed) for a in actions}
        right = {a.tag: (rules.notation(a.successor), a.ejection, rules.letters(a.pushed))
                 for a in rules.moves(rules.parse(name))}
        require(len(left) == len(actions) and left == right, "line/ray action mismatch: " + name)
        action_count += len(actions)
    require(action_count == 55736, "action count")
    # No certificate or other engine's solution is used in graph construction.
    certificate = load_json(certificate_path)
    require(set(certificate["policies"]) == {"pass", "loss", "draw"}, "policy coverage")
    report = {
        "status": "PASS", "implementation_provenance": "Unchanged engine supplied in the second review; this session adds the wrapper.",
        "engine_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "active_states": len(graph.states), "geometric_actions_compared": action_count,
        "compared_action_fields": ["tag", "successor", "ejection", "pushed"],
        "policies": {}, "center_preservation": {},
    }
    for policy in ("pass", "loss", "draw"):
        values, distances, horizons = graph.solve(policy)
        rows = certificate["policies"][policy]
        require(set(rows) == set(indexed), "certificate domain mismatch")
        for i, state in enumerate(graph.states):
            wdl = "D" if not values[i] else "W" if values[i] == (1 if state[1] == 0 else -1) else "L"
            row = rows[line.name(state)]
            require((row["value"], row["distance"]) == (wdl, distances[i]),
                    "line minimax mismatch: " + policy + " " + line.name(state))
        report["policies"][policy] = {
            "values_and_distances_equal": True,
            "counts": dict(sorted(Counter(row["value"] for row in rows.values()).items())),
            "maximum_distance": max(d for d in distances if d is not None),
            "finite_horizon_counts": horizons,
        }
        central_values, central_distances, _ = graph.solve(policy, center_owner=0)
        applicable = [i for i, state in enumerate(graph.states)
                      if state[0][4:6] == "BB" and
                      (state[1] == 0 or not any(a.ejection for a in graph.actions[i]))]
        gaps = []
        owner_gaps = []
        for i in applicable:
            require(central_values[i] == values[i] == 1, "central winner mismatch")
            gap = central_distances[i] - distances[i]
            require(gap in (0, 2), "unexpected central preservation cost")
            if gap:
                entry = {"state": line.name(graph.states[i]), "unrestricted": distances[i],
                         "center_preserving": central_distances[i]}
                gaps.append(entry)
                if graph.states[i][1] == 0:
                    owner_gaps.append(entry)
        expected_orbits = {rules.notation(rules.transform(rules.parse(name), k))
                           for name in ("def/acj;B", "def/bcj;B", "def/abh;B", "def/ach;B")
                           for k in range(4)}
        require(len(expected_orbits) == 16 and {r["state"] for r in owner_gaps} == expected_orbits,
                "central gap representatives are not exhaustive")
        require(len(applicable) == 540 and len(gaps) == 46, "applicable center/gap counts")
        report["center_preservation"][policy] = {
            "black_owner_turn_states": 280, "owner_turn_gap_states": len(owner_gaps),
            "owner_turn_equal_states": 280-len(owner_gaps),
            "applicable_opponent_turn_states": 260, "opponent_turn_gap_states": len(gaps)-len(owner_gaps),
            "gap": 2, "all_gap_states": gaps,
        }
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=ROOT / "results/complete_certificate.json.gz")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = guard_output_file(args.output, inputs=(args.certificate,))
    report = run(args.certificate)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("policies", "center_preservation")},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
