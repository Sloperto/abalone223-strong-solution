"""Adversarial mutations of the legal-history 15-ply Bellman certificate.

All rejection checks remain active under normal Python, -O and -OO.  Solver
entry points are replaced by failure sentinels throughout these checks.
"""
from __future__ import annotations

import argparse
import copy
import json
from pathlib import Path

import history_game
import independent_engine as rules
from io_utils import guard_output_file, load_json, strict_json_loads
from verify_history15_certificate import (DEFAULT_CERTIFICATE, ROOT_NAME,
                                         FORBIDDEN_NAME, action_children,
                                         no_solver, require, verify)


def boundary_regressions(certificate):
    """Test entry/terminal precedence directly, including boundaries outside F_H."""
    tables = {p: certificate["policies"][p]["table"] for p in ("pass", "loss", "draw")}
    boundary = rules.parse(FORBIDDEN_NAME)
    current = action_children(boundary, "pass", tables["pass"], {boundary})
    require(bool(current), "being the current F vertex must not terminate the game")
    records = [{"scenario": "current_F_vertex_remains_playable", "legal_actions": len(current)}]
    ejecting = next((state, move) for state in rules.all_states()
                    for move in rules.moves(state) if move.ejection)
    state, move = ejecting
    child = action_children(state, "pass", tables["pass"], {move.successor})[move.tag]
    require((child["kind"], child["value"], child["distance"]) == ("ejection", "L", 0),
            "ejection terminal must precede entry-draw filtering")
    records.append({"scenario": "ejection_precedes_F", "kind": child["kind"]})
    before, entering = next((state, move) for state in rules.all_states()
                            for move in rules.moves(state)
                            if not move.ejection and not rules.moves(move.successor))
    immobile = entering.successor
    for policy, expected in (("pass", ("repeat_draw", "D", None)),
                             ("loss", ("no_move_loss", "L", 0)),
                             ("draw", ("no_move_draw", "D", None))):
        child = action_children(before, policy, tables[policy], {immobile})[entering.tag]
        require((child["kind"], child["value"], child["distance"]) == expected,
                "no-move policy and original-terminal priority were confused")
        records.append({"scenario": "immobile_target_in_F_" + policy, "kind": child["kind"]})
    after_pass = (immobile[0], immobile[1], 1 - immobile[2])
    child = action_children(immobile, "pass", tables["pass"], {after_pass})["PASS"]
    require(child["to"] == rules.notation(after_pass) and child["kind"] == "repeat_draw",
            "forced PASS must change turn and apply entry repetition")
    records.append({"scenario": "PASS_changes_complete_state_before_entry_filter",
                    "kind": child["kind"]})
    return records


def run(certificate):
    saved_rules_solver = rules.solve
    saved_static_solver = history_game.solve_static
    saved_horizon_solver = history_game.static_horizon_value
    saved_counter_solver = history_game.explicit_history_value
    rules.solve = history_game.solve_static = no_solver
    history_game.static_horizon_value = history_game.explicit_history_value = no_solver
    try:
        verify(certificate)
        boundaries = boundary_regressions(certificate)
        trials = []

        def reject(name, mutate):
            specimen = copy.deepcopy(certificate)
            mutate(specimen)
            try:
                verify(specimen)
            except ValueError as error:
                trials.append({"mutation": name, "rejected": True, "reason": str(error)})
            else:
                raise ValueError("mutation incorrectly accepted: " + name)

        def gray_node(c):
            return next(n for state, n in c["policies"]["pass"]["upper_strategy"]["nodes"].items()
                        if state.endswith(";G") and len(n["moves"]) > 1)

        def alter_to_nonoptimal_legal_move(c):
            rows = c["policies"]["pass"]["table"]
            forbidden = {rules.parse(FORBIDDEN_NAME)}
            for name, row in rows.items():
                if row["value"] != "W":
                    continue
                for tag, child in action_children(rules.parse(name), "pass", rows, forbidden).items():
                    if (child["value"], child["distance"]) != ("L", row["distance"] - 1):
                        row["move"] = tag
                        return
            raise ValueError("test fixture has no nonoptimal legal move")

        def omit_nonroot_upper_node(c):
            nodes = c["policies"]["pass"]["upper_strategy"]["nodes"]
            name = next(name for name in nodes if name != ROOT_NAME)
            del nodes[name]

        def orphan_upper_node(c):
            policy = c["policies"]["pass"]
            nodes = policy["upper_strategy"]["nodes"]
            name = next(n for n in policy["table"] if n not in nodes)
            nodes[name] = copy.deepcopy(nodes[ROOT_NAME])

        def omit_pass_strategy(c):
            rows = c["policies"]["pass"]["table"]
            immobile = next(n for n, r in rows.items() if r["move"] == "PASS")
            rows[immobile]["move"] = None

        def change_original_terminal_distance(c):
            rows = c["policies"]["loss"]["table"]
            terminal = next(n for n, r in rows.items() if r["distance"] == 0)
            rows[terminal]["distance"] = 2

        reject("remove_saturated_set", lambda c: c.update(F=[]))
        reject("replace_saturated_state", lambda c: c.update(F=["efg/cij;B"]))
        reject("wrong_target_state", lambda c: c.update(root="bgh/cij;G"))
        reject("wrong_repetition_threshold", lambda c: c.update(k=2))
        reject("illegal_named_history_move", lambda c: c["history"][0].update(move="i→e"))
        reject("false_exact_distance_claim", lambda c: c["goal"].update(distance=13))
        reject("false_lower_horizon_claim", lambda c: c["goal"].update(insufficient_horizon=15))
        reject("missing_policy", lambda c: c["policies"].pop("draw"))
        reject("missing_table_state", lambda c: c["policies"]["pass"]["table"].pop(FORBIDDEN_NAME))
        reject("false_root_distance_row", lambda c: c["policies"]["pass"]["table"][ROOT_NAME].update(distance=13))
        reject("false_draw_at_root", lambda c: c["policies"]["pass"]["table"][ROOT_NAME].update(value="D", distance=None))
        reject("F_vertex_wrongly_made_terminal", lambda c: c["policies"]["pass"]["table"][FORBIDDEN_NAME].update(value="D", distance=None, move=None))
        reject("missing_Gray_response", lambda c: gray_node(c)["moves"].pop())
        reject("duplicate_Gray_response", lambda c: gray_node(c)["moves"].append(copy.deepcopy(gray_node(c)["moves"][0])))
        reject("wrong_Gray_successor", lambda c: gray_node(c)["moves"][0].update(to=ROOT_NAME))
        reject("legal_but_nonoptimal_strategy", alter_to_nonoptimal_legal_move)
        reject("missing_upper_strategy_node", omit_nonroot_upper_node)
        reject("incorrect_upper_rank", lambda c: c["policies"]["pass"]["upper_strategy"]["nodes"][ROOT_NAME].update(rank=14))
        reject("truncated_14_ply_longest_line", lambda c: c["policies"]["pass"]["longest_line"].pop())
        reject("forged_line_terminal_kind", lambda c: c["policies"]["pass"]["longest_line"][-1].update(kind="repeat_draw"))
        reject("missing_forced_PASS_strategy", omit_pass_strategy)
        reject("positive_distance_at_original_loss_terminal", change_original_terminal_distance)
        reject("orphan_upper_strategy_node", orphan_upper_node)
        raw = json.dumps(certificate, ensure_ascii=False)
        duplicate = raw.replace('"format":', '"format": "invalid", "format":', 1)
        try:
            strict_json_loads(duplicate)
        except ValueError as error:
            trials.append({"mutation": "duplicate_JSON_key_bad_then_valid", "rejected": True,
                           "reason": str(error)})
        else:
            raise ValueError("duplicate JSON key incorrectly accepted")
        require(len(trials) == 24, "history15 mutation coverage mismatch")
        return {"status": "PASS", "mutation_types": len(trials),
                "solver_failure_sentinels_active": True,
                "original_boundary_regressions": boundaries,
                "boundary_regression_count": len(boundaries), "trials": trials}
    finally:
        rules.solve = saved_rules_solver
        history_game.solve_static = saved_static_solver
        history_game.static_horizon_value = saved_horizon_solver
        history_game.explicit_history_value = saved_counter_solver


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output:
        args.output = guard_output_file(args.output, inputs=(args.certificate,))
    result = run(load_json(args.certificate))
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
