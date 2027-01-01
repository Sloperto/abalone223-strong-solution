"""Verify the optimal-action locality certificate without a game solver.

The default check uses geometry and exact depth-three quantifiers only. The
optional complete certificate is first validated by verify_certificate.py;
all optimal actions, rather than its one stored strategy, are then recovered
from its Bellman labels and compared with the local theorem.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import independent_engine as rules
from io_utils import guard_output_file, load_json

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = ROOT / "certificates/optimal_actions_local_certificate.json"
FORMAT = "abalone223-optimal-actions-local-v1"
POLICIES = ("pass", "loss", "draw")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def no_solver(*args, **kwargs):
    raise RuntimeError("game solver is forbidden in optimal-action verification")


def exact_keys(row, keys, where):
    require(isinstance(row, dict) and set(row) == set(keys),
            f"{where}: malformed record")


def indexed(rows, key, where):
    require(isinstance(rows, list), f"{where}: expected a list")
    out = {}
    for row in rows:
        require(isinstance(row, dict) and isinstance(row.get(key), str),
                f"{where}: missing {key}")
        name = row[key]
        require(name not in out, f"{where}: duplicate {key} {name}")
        out[name] = row
    return out


def string_set(value, where):
    require(isinstance(value, list) and all(isinstance(x, str) for x in value),
            f"{where}: expected strings")
    require(len(value) == len(set(value)), f"{where}: duplicate item")
    return set(value)


def geometry():
    states = rules.all_states()
    require(len(states) == 8400, "active domain size mismatch")
    immobile = {s for s in states if not rules.moves(s)}
    expected = {rules.parse(s) for s in
                ("adh/bei;B", "bei/adh;G", "cgj/bfi;B", "bfi/cgj;G")}
    require(immobile == expected, "immobile-state coverage mismatch")
    predecessors = {s for s in states
                    if any(m.successor in immobile for m in rules.moves(s))}
    p_set = {s for s in predecessors if not any(m.ejection for m in rules.moves(s))}
    q_set = predecessors - p_set
    require((len(predecessors), len(p_set), len(q_set)) == (28, 12, 16),
            "local-support coverage mismatch")
    require(not immobile & predecessors, "immobile/predecessor overlap")
    orbits = [{rules.transform(rules.parse(name), k, swap)
               for k in range(4) for swap in (False, True)}
              for name in ("adh/bfi;G", "adh/bfj;G")]
    require([len(orbit) for orbit in orbits] == [4, 8] and
            not orbits[0] & orbits[1] and set.union(*orbits) == p_set,
            "two-representative P_I coverage mismatch")
    return states, immobile, p_set, q_set


def ejection_witness(state, tag, terminal, where):
    actions = {m.tag: m for m in rules.moves(state)}
    require(tag in actions and actions[tag].ejection,
            f"{where}: missing actual ejection")
    end = actions[tag].successor
    require(terminal == rules.notation(end), f"{where}: incorrect terminal state")
    require(end[state[2]].bit_count() == 3 and
            end[1 - state[2]].bit_count() == 2,
            f"{where}: wrong winner at ejection")


def verify_local(certificate):
    """Check every first move at P_I and all required opponent responses."""
    rules.solve = no_solver
    exact_keys(certificate, ("format", "immobile_states", "P_I", "Q_I"), "root")
    require(certificate["format"] == FORMAT, "unsupported certificate format")
    states, immobile, p_set, q_set = geometry()
    i_rows = indexed(certificate["immobile_states"], "state", "I")
    p_rows = indexed(certificate["P_I"], "state", "P_I")
    q_rows = indexed(certificate["Q_I"], "state", "Q_I")
    for rows, expected, label in ((i_rows, immobile, "I"), (p_rows, p_set, "P_I"),
                                  (q_rows, q_set, "Q_I")):
        require(set(rows) == {rules.notation(s) for s in expected},
                f"{label}: exact state coverage mismatch")

    for name, row in i_rows.items():
        exact_keys(row, ("state", "after_pass", "ejection", "terminal"), name)
        s = rules.parse(name)
        after_pass = (s[0], s[1], 1 - s[2])
        require(row["after_pass"] == rules.notation(after_pass),
                f"{name}: incorrect forced-pass successor")
        ejection_witness(after_pass, row["ejection"], row["terminal"], name)

    counts = {"P_first_moves": 0, "P_immobile_entries": 0, "P_bypasses": 0,
              "P_all_bypass_responses": 0, "P_excluded_first_moves": 0,
              "Q_immediate_ejection_actions": 0, "Q_immobile_entry_actions": 0}
    local_optimal = {p: {} for p in POLICIES}
    for name, row in p_rows.items():
        exact_keys(row, ("state", "pass_optimal", "loss_optimal", "draw_optimal",
                         "all_first_moves"), name)
        s = rules.parse(name)
        actions = {m.tag: m for m in rules.moves(s)}
        recorded = indexed(row["all_first_moves"], "move", name)
        require(set(recorded) == set(actions), f"{name}: first-move coverage mismatch")
        entries, bypasses = set(), set()
        for tag, first in recorded.items():
            move = actions[tag]
            where = f"{name} {tag}"
            require(not move.ejection, f"{where}: P_I has an immediate ejection")
            require(first.get("after") == rules.notation(move.successor),
                    f"{where}: incorrect first landing")
            counts["P_first_moves"] += 1
            kind = first.get("kind")
            if move.successor in immobile:
                exact_keys(first, ("move", "after", "kind"), where)
                require(kind == "I_entry", f"{where}: wrong I-entry classification")
                entries.add(tag)
                counts["P_immobile_entries"] += 1
                continue
            replies = {r.tag: r for r in rules.moves(move.successor)}
            require(bool(replies), f"{where}: unexpected immobility")
            if kind == "three_ply_bypass":
                exact_keys(first, ("move", "after", "kind", "all_responses"), where)
                responses = indexed(first["all_responses"], "reply", where)
                require(set(responses) == set(replies),
                        f"{where}: opponent-response coverage mismatch")
                for reply_tag, witness in responses.items():
                    exact_keys(witness, ("reply", "after", "ejection", "terminal"),
                               where + " " + reply_tag)
                    reply = replies[reply_tag]
                    require(not reply.ejection, f"{where}: opponent ejects first")
                    require(witness["after"] == rules.notation(reply.successor),
                            f"{where}: incorrect opponent landing")
                    ejection_witness(reply.successor, witness["ejection"],
                                     witness["terminal"], where + " " + reply_tag)
                    counts["P_all_bypass_responses"] += 1
                bypasses.add(tag)
                counts["P_bypasses"] += 1
            else:
                require(kind == "not_three_ply_win", f"{where}: unknown classification")
                exact_keys(first, ("move", "after", "kind", "counter_response"), where)
                counter = first["counter_response"]
                exact_keys(counter, ("reply", "after", "opponent_ejection"), where)
                reply_tag = counter["reply"]
                require(isinstance(reply_tag, str) and reply_tag in replies,
                        f"{where}: illegal counter-response")
                reply = replies[reply_tag]
                require(counter["after"] == rules.notation(reply.successor),
                        f"{where}: incorrect counter-response landing")
                require(type(counter["opponent_ejection"]) is bool and
                        counter["opponent_ejection"] == reply.ejection,
                        f"{where}: false counter-response ejection flag")
                require(reply.ejection or not any(w.ejection for w in rules.moves(reply.successor)),
                        f"{where}: counter-response permits a third-ply win")
                counts["P_excluded_first_moves"] += 1
        require(len(entries) == 1 and len(bypasses) == 2,
                f"{name}: expected one I entry and two ejection bypasses")
        expected = {"pass": entries | bypasses, "loss": entries, "draw": bypasses}
        for policy in POLICIES:
            require(string_set(row[policy + "_optimal"], where) == expected[policy],
                    f"{name}: wrong {policy} optimal-action set")
            local_optimal[policy][name] = expected[policy]

    for name, row in q_rows.items():
        exact_keys(row, ("state", "immediate_ejections", "I_entries", "pass_optimal",
                         "loss_optimal", "draw_optimal"), name)
        s = rules.parse(name)
        actions = rules.moves(s)
        ejects = {m.tag for m in actions if m.ejection}
        entries = {m.tag for m in actions if m.successor in immobile}
        require(ejects and len(entries) == 1, f"{name}: invalid Q_I boundary")
        require(string_set(row["immediate_ejections"], name) == ejects,
                f"{name}: immediate-ejection coverage mismatch")
        require(string_set(row["I_entries"], name) == entries,
                f"{name}: I-entry coverage mismatch")
        expected = {"pass": ejects, "loss": ejects | entries, "draw": ejects}
        for policy in POLICIES:
            require(string_set(row[policy + "_optimal"], name) == expected[policy],
                    f"{name}: wrong {policy} optimal-action set")
            local_optimal[policy][name] = expected[policy]
        counts["Q_immediate_ejection_actions"] += len(ejects)
        counts["Q_immobile_entry_actions"] += len(entries)

    return {"status": "PASS", "scope": "Local geometry and exact one-/three-ply tactics only; no WDL/DTM table or solver. Outside-support invariance uses the separately proved distance/nonloss locality theorem.",
            "active_states_enumerated_for_geometric_coverage": len(states),
            "I_states": len(immobile), "P_I_states": len(p_set), "Q_I_states": len(q_set),
            "P_I_representative_orbits": [{"state": "adh/bfi;G", "size": 4},
                                         {"state": "adh/bfj;G", "size": 8}],
            **counts,
            "P_optimal_action_totals": {p: sum(len(local_optimal[p][rules.notation(s)])
                                              for s in p_set) for p in POLICIES},
            "Q_optimal_action_totals": {p: sum(len(local_optimal[p][rules.notation(s)])
                                              for s in q_set) for p in POLICIES},
            "changed_state_counts_from_local_theorem": {
                "loss": len(immobile | p_set | q_set), "draw": len(immobile | p_set)}}


def all_optimal(state, policy, rows):
    """Recover every optimum from verified Bellman labels, including PASS."""
    row = rows[rules.notation(state)]
    actions = rules.moves(state)
    if not actions:
        return {"PASS"} if policy == "pass" else set()
    children = {}
    for move in actions:
        child = ({"value": "L", "distance": 0} if move.ejection
                 else rows[rules.notation(move.successor)])
        children[move.tag] = child
    if row["value"] == "D":
        return {tag for tag, child in children.items() if child["value"] == "D"}
    target_value = "L" if row["value"] == "W" else "W"
    return {tag for tag, child in children.items()
            if child["value"] == target_value and child["distance"] == row["distance"] - 1}


def verify_complete_crosscheck(local_certificate, complete_certificate):
    """Verify the global premise, then check exact changed action-set supports."""
    from verify_certificate import verify as verify_complete
    rules.solve = no_solver
    verify_complete(complete_certificate)
    states, immobile, p_set, q_set = geometry()
    tables = complete_certificate["policies"]
    opt = {p: {s: all_optimal(s, p, tables[p]) for s in states} for p in POLICIES}
    changed = {p: {s for s in states if opt[p][s] != opt["pass"][s]}
               for p in ("loss", "draw")}
    require(changed["loss"] == immobile | p_set | q_set,
            "global loss optimal-action support mismatch")
    require(changed["draw"] == immobile | p_set,
            "global draw optimal-action support mismatch")
    for label in ("P_I", "Q_I"):
        for row in local_certificate[label]:
            s = rules.parse(row["state"])
            for policy in POLICIES:
                require(opt[policy][s] == set(row[policy + "_optimal"]),
                        f"{row['state']}: local/global {policy} action mismatch")
    predecessors_p = {s for s in states
                      if any(m.successor in p_set for m in rules.moves(s))}
    require(len(predecessors_p) == 52 and
            all(tables["pass"][rules.notation(s)]["value"] != "L" for s in predecessors_p),
            "global labels contradict the local predecessor nonloss theorem")
    return {"status": "PASS", "scope": "All optimal action sets recovered from a directly verified complete certificate; no solver called.",
            "complete_certificate_directly_verified": True, "states_compared": len(states),
            "changed_action_states": {p: len(changed[p]) for p in changed},
            "loss_support_exactly_I_union_P_I_union_Q_I": True,
            "draw_support_exactly_I_union_P_I": True,
            "outside_I_union_P_I_union_Q_I_all_policies_equal": True,
            "predecessors_of_P_I_nonloss": len(predecessors_p)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument("--complete-certificate", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    inputs = [args.certificate]
    if args.complete_certificate:
        inputs.append(args.complete_certificate)
    if args.output:
        guard_output_file(args.output, inputs=inputs)
    certificate = load_json(args.certificate)
    result = {"local": verify_local(certificate)}
    if args.complete_certificate:
        result["complete_crosscheck"] = verify_complete_crosscheck(
            certificate, load_json(args.complete_certificate))
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
