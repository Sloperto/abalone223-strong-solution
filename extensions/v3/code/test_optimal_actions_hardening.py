"""Mutation checks for the local all-optimal-actions certificate."""
from __future__ import annotations

import argparse
import copy
import json
from pathlib import Path

import independent_engine as rules
from io_utils import guard_output_file, load_json, strict_json_loads
from verify_optimal_actions import DEFAULT_CERTIFICATE, require, verify_local


def run(certificate):
    verify_local(certificate)
    trials = []

    def reject(name, mutate):
        specimen = copy.deepcopy(certificate)
        mutate(specimen)
        try:
            verify_local(specimen)
        except ValueError as error:
            trials.append({"mutation": name, "rejected": True, "reason": str(error)})
        else:
            raise ValueError("mutation incorrectly accepted: " + name)

    def first_of(c, kind):
        return next(row for state in c["P_I"] for row in state["all_first_moves"]
                    if row["kind"] == kind)

    def legal_counter_that_allows_win(c):
        for state in c["P_I"]:
            actions = {m.tag: m for m in rules.moves(rules.parse(state["state"]))}
            for row in state["all_first_moves"]:
                if row["kind"] != "not_three_ply_win":
                    continue
                for reply in rules.moves(actions[row["move"]].successor):
                    if not reply.ejection and any(m.ejection for m in rules.moves(reply.successor)):
                        row["counter_response"] = {"reply": reply.tag,
                            "after": rules.notation(reply.successor), "opponent_ejection": False}
                        return
        raise ValueError("test fixture lacks a legal false counter-response")

    reject("omit_P_state", lambda c: c["P_I"].pop())
    reject("omit_first_move", lambda c: c["P_I"][0]["all_first_moves"].pop())
    reject("duplicate_first_move", lambda c: c["P_I"][0]["all_first_moves"].append(
        copy.deepcopy(c["P_I"][0]["all_first_moves"][0])))
    reject("omit_opponent_response", lambda c: first_of(c, "three_ply_bypass")["all_responses"].pop())
    reject("fake_final_ejection", lambda c: first_of(c, "three_ply_bypass")["all_responses"][0].update(ejection="a→j"))
    reject("legal_counter_response_allows_win", legal_counter_that_allows_win)
    reject("wrong_pass_successor", lambda c: c["immobile_states"][0].update(after_pass=c["immobile_states"][0]["state"]))
    reject("retain_I_entry_as_draw_optimum", lambda c: c["P_I"][0]["draw_optimal"].extend(c["P_I"][0]["loss_optimal"]))
    reject("omit_new_Q_tie", lambda c: c["Q_I"][0].update(loss_optimal=c["Q_I"][0]["pass_optimal"]))
    reject("omit_Q_ejection", lambda c: c["Q_I"][0]["immediate_ejections"].pop())
    reject("false_I_entry", lambda c: first_of(c, "three_ply_bypass").update(kind="I_entry"))
    raw = json.dumps(certificate, ensure_ascii=False)
    # A duplicate whose second value is valid must be rejected by the loader.
    duplicate = raw.replace('"format":', '"format": "invalid", "format":', 1)
    try:
        strict_json_loads(duplicate)
    except ValueError as error:
        trials.append({"mutation": "duplicate_JSON_key_bad_then_valid", "rejected": True,
                       "reason": str(error)})
    else:
        raise ValueError("duplicate JSON key incorrectly accepted")
    require(len(trials) == 12, "mutation coverage mismatch")
    return {"status": "PASS", "mutation_types": len(trials), "trials": trials}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output:
        guard_output_file(args.output, inputs=(args.certificate,))
    result = run(load_json(args.certificate))
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
