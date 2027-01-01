"""Targeted rejection tests for the full WDL/DTM certificate checker.

Run once normally and once with python -OO. Mutants live only in memory;
the distributed certificate is never modified.
"""
from __future__ import annotations
import argparse
import copy
import json
from pathlib import Path
import tempfile

import independent_engine as rules
from verify_certificate import load_json, require, verify
from io_utils import guard_output_file


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output = guard_output_file(args.output, inputs=(args.certificate,))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    baseline = load_json(args.certificate)
    verify(baseline)
    cases = []

    def reject(label, change):
        certificate = copy.deepcopy(baseline)
        change(certificate)
        try:
            verify(certificate)
        except (ValueError, KeyError, TypeError) as exc:
            cases.append({"mutation": label, "rejected": True,
                          "reason": str(exc)})
        else:
            raise ValueError("accepted corrupted certificate: " + label)

    first = next(iter(baseline["policies"]["pass"]))
    reject("delete a required active state",
           lambda c: c["policies"]["pass"].pop(first))
    reject("add an undefined active state",
           lambda c: c["policies"]["pass"].update({"abc/def;X":
                   {"value": "D", "distance": None, "move": None}}))
    reject("remove one no-move policy", lambda c: c["policies"].pop("draw"))
    reject("change a sharp central winning value",
           lambda c: c["policies"]["pass"]["efg/abj;B"].update(value="D", distance=None))
    reject("claim central win in 5 instead of 7 plies",
           lambda c: c["policies"]["pass"]["efg/abj;B"].update(distance=5))
    reject("wrong loss-policy zero-ply terminal convention",
           lambda c: c["policies"]["loss"]["adh/bei;B"].update(distance=2))
    reject("allow pass when geometric moves exist",
           lambda c: c["policies"]["pass"]["efg/abj;B"].update(move="PASS"))

    # Legal moves that give the opponent W must fail as a W witness.
    found = None
    rows = baseline["policies"]["pass"]
    for name, row in rows.items():
        if row["value"] != "W":
            continue
        for action in rules.moves(rules.parse(name)):
            target = rules.notation(action.successor)
            if not action.ejection and rows[target]["value"] == "W":
                found = name, action.tag
                break
        if found:
            break
    require(found is not None, "missing legal but losing witness test case")
    name, move = found
    reject("replace winning witness by a legal value-losing move",
           lambda c: c["policies"]["pass"][name].update(move=move))
    reject("false immediate ejection at a three-ply win",
           lambda c: c["policies"]["pass"]["adh/bfi;G"].update(distance=1))
    reject("allow boolean instead of integer distance",
           lambda c: c["policies"]["pass"]["efg/abj;B"].update(distance=True))

    with tempfile.TemporaryDirectory(dir=args.output.parent) as tmp:
        duplicate = Path(tmp) / "duplicate.json"
        duplicate.write_text('{"format":"first","format":"second"}')
        try:
            load_json(duplicate)
        except ValueError as exc:
            cases.append({"mutation": "duplicate JSON object key", "rejected": True,
                          "reason": str(exc)})
        else:
            raise ValueError("duplicate JSON key accepted")
    report = {"status": "PASS", "optimized_execution": not __debug__,
              "baseline_passed": True, "mutations_rejected": len(cases), "cases": cases}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
