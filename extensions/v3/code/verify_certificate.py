"""Verify a complete 2x2x3 Abalone WDL/DTM certificate without solving it.

Rules are regenerated using independent_engine.py. All checks use explicit
exceptions and remain active under python -O and -OO. The input domain is
enumerated afresh; neither a claimed count nor a digest substitutes for it.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path

import independent_engine as rules
from io_utils import guard_output_file, load_json

FORMAT = "abalone223-complete-wdl-dtm-v1"
POLICIES = ("pass", "loss", "draw")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def verify(certificate: dict) -> dict:
    require(isinstance(certificate, dict), "certificate must be an object")
    require(certificate.get("format") == FORMAT, "unsupported certificate format")
    policies = certificate.get("policies")
    require(isinstance(policies, dict) and set(policies) == set(POLICIES),
            "policy coverage mismatch")
    states = rules.all_states()
    by_name = {rules.notation(s): s for s in states}
    require(len(states) == len(by_name) == 8400, "enumerated domain size mismatch")
    expected = set(by_name)
    report = {"status": "PASS", "active_states": len(expected), "policies": {}}

    for policy in POLICIES:
        rows = policies[policy]
        require(isinstance(rows, dict) and set(rows) == expected,
                f"{policy}: exact state coverage mismatch")
        for name, row in rows.items():
            require(isinstance(row, dict) and set(row) == {"value", "distance", "move"},
                    f"{policy} {name}: malformed row")
            v, d, move = row["value"], row["distance"], row["move"]
            require(v in ("W", "D", "L"), f"{policy} {name}: invalid value")
            require((d is None if v == "D" else type(d) is int and d >= 0),
                    f"{policy} {name}: invalid distance")
            require(move is None or isinstance(move, str),
                    f"{policy} {name}: invalid move type")

        edges = 0
        strategy_count = 0
        for name, state in by_name.items():
            row = rows[name]
            v, d, strategy = row["value"], row["distance"], row["move"]
            actions = rules.moves(state)
            # tag -> (successor value, successor distance)
            children = {}
            if actions:
                for move in actions:
                    if move.ejection:
                        require(move.successor[1 - state[2]].bit_count() == 2,
                                f"{name}: terminal ejection count")
                        children[move.tag] = ("L", 0)
                    else:
                        successor = rules.notation(move.successor)
                        require(successor in rows, f"{name}: successor outside domain")
                        child = rows[successor]
                        children[move.tag] = (child["value"], child["distance"])
                edges += len({move.successor for move in actions})
            elif policy == "pass":
                successor = rules.notation((state[0], state[1], 1 - state[2]))
                child = rows[successor]
                children["PASS"] = (child["value"], child["distance"])
                edges += 1
            else:
                require((v, d, strategy) == (("L", 0, None) if policy == "loss"
                                             else ("D", None, None)),
                        f"{policy} {name}: no-move boundary condition")
                continue

            require(strategy in children, f"{policy} {name}: missing or illegal strategy")
            strategy_count += 1
            if v == "W":
                losses = [cd for cv, cd in children.values() if cv == "L"]
                require(bool(losses) and d == 1 + min(losses),
                        f"{policy} {name}: W distance equation")
                require(children[strategy] == ("L", d - 1),
                        f"{policy} {name}: strategy does not attain fastest win")
            elif v == "L":
                require(all(cv == "W" for cv, _ in children.values()),
                        f"{policy} {name}: not all legal replies are W")
                require(d == 1 + max(cd for _, cd in children.values()),
                        f"{policy} {name}: L distance equation")
                require(children[strategy] == ("W", d - 1),
                        f"{policy} {name}: strategy does not attain longest resistance")
            else:
                require(all(cv != "L" for cv, _ in children.values()) and
                        any(cv == "D" for cv, _ in children.values()),
                        f"{policy} {name}: draw closure")
                require(children[strategy][0] == "D",
                        f"{policy} {name}: strategy does not preserve draw")

        report["policies"][policy] = {
            "states_checked": len(rows),
            "successor_edges_regenerated": edges,
            "strategies_checked": strategy_count,
            "counts": dict(sorted(Counter(row["value"] for row in rows.values()).items())),
            "maximum_distance": max(row["distance"] for row in rows.values()
                                    if row["distance"] is not None),
        }
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output:
        args.output = guard_output_file(args.output, inputs=(args.certificate,))
    report = verify(load_json(args.certificate))
    text = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
