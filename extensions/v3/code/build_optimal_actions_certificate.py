"""Build explicit local optimal-action witnesses using geometry only.

This discovery helper is not required to verify the distributed certificate.
It does not call a solver or read any WDL/DTM labels.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import independent_engine as rules
from io_utils import guard_output_file
from verify_optimal_actions import FORMAT, geometry, no_solver, require


def build():
    rules.solve = no_solver
    _, immobile, p_set, q_set = geometry()
    certificate = {"format": FORMAT, "immobile_states": [], "P_I": [], "Q_I": []}
    for s in sorted(immobile, key=rules.notation):
        after = (s[0], s[1], 1 - s[2])
        ejections = [m for m in rules.moves(after) if m.ejection]
        require(bool(ejections), "immobile state has no post-pass ejection")
        last = ejections[0]
        certificate["immobile_states"].append({
            "state": rules.notation(s), "after_pass": rules.notation(after),
            "ejection": last.tag, "terminal": rules.notation(last.successor)})
    for s in sorted(p_set, key=rules.notation):
        rows, entries, bypasses = [], [], []
        for first in rules.moves(s):
            row = {"move": first.tag, "after": rules.notation(first.successor)}
            if first.successor in immobile:
                row["kind"] = "I_entry"
                entries.append(first.tag)
            else:
                responses, counter = [], None
                for reply in rules.moves(first.successor):
                    finishes = [m for m in rules.moves(reply.successor) if m.ejection]
                    if reply.ejection or not finishes:
                        counter = {"reply": reply.tag, "after": rules.notation(reply.successor),
                                   "opponent_ejection": reply.ejection}
                        break
                    finish = finishes[0]
                    responses.append({"reply": reply.tag, "after": rules.notation(reply.successor),
                                      "ejection": finish.tag, "terminal": rules.notation(finish.successor)})
                if counter is None:
                    row.update(kind="three_ply_bypass", all_responses=responses)
                    bypasses.append(first.tag)
                else:
                    row.update(kind="not_three_ply_win", counter_response=counter)
            rows.append(row)
        certificate["P_I"].append({"state": rules.notation(s),
                                   "pass_optimal": sorted(entries + bypasses),
                                   "loss_optimal": sorted(entries), "draw_optimal": sorted(bypasses),
                                   "all_first_moves": rows})
    for s in sorted(q_set, key=rules.notation):
        actions = rules.moves(s)
        ejects = sorted(m.tag for m in actions if m.ejection)
        entries = sorted(m.tag for m in actions if m.successor in immobile)
        certificate["Q_I"].append({"state": rules.notation(s), "immediate_ejections": ejects,
                                   "I_entries": entries, "pass_optimal": ejects,
                                   "loss_optimal": sorted(ejects + entries), "draw_optimal": ejects})
    return certificate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    guard_output_file(args.output)
    certificate = build()
    from verify_optimal_actions import verify_local
    report = verify_local(certificate)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(certificate, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
