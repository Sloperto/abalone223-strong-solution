"""Check the legal-history 15-ply certificate without running a game solver.

Every one of the 8,400 state rows and every geometric action is checked for
each policy.  The complete Bellman equations prove both the 15-ply upper
bound and the failure of every attempted 14-ply forcing strategy.  A smaller
Black strategy graph additionally lists every Gray response explicitly.

The graph is the static draw-on-entry game for the verified saturated set.
Its identification with the actual history game uses the separately proved
saturated-history theorem; this checker does not enumerate all visit counts.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path

import independent_engine as rules
from io_utils import guard_output_file, load_json

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = ROOT / "certificates/history15_certificate.json.gz"
FORMAT = "abalone223-history15-static-wdl-dtm-v1"
POLICIES = ("pass", "loss", "draw")
ROOT_NAME = "bgh/cej;B"
FORBIDDEN_NAME = "efg/cij;G"
DISTANCE = 15
K = 3


def require(condition, message):
    if not condition:
        raise ValueError(message)


def no_solver(*args, **kwargs):
    raise ValueError("a solver must not be called by certificate verification")


def verify_history(certificate):
    """Derive F from the legal past, ignoring the source's claimed PASS flag."""
    require(type(certificate["k"]) is int and certificate["k"] == K,
            "the example requires third-visit repetition")
    require(certificate["root"] == ROOT_NAME, "wrong target state")
    require(certificate["F"] == [FORBIDDEN_NAME], "wrong fixed entry boundary")
    history = certificate["history"]
    require(isinstance(history, list) and len(history) == 10,
            "the example requires a nine-ply legal history")
    states, visits, transitions = [], Counter(), []
    for i, row in enumerate(history):
        require(isinstance(row, dict) and set(row) == {"state", "move"},
                "malformed history row")
        require(isinstance(row["state"], str) and
                (row["move"] is None if i == len(history) - 1 else isinstance(row["move"], str)),
                "invalid history state or action type")
        state = rules.parse(row["state"])
        require(rules.notation(state) == row["state"] and
                state[0].bit_count() == state[1].bit_count() == 3,
                "history state must be a canonical pre-ejection state")
        require(bool(rules.moves(state)),
                "this history must be nonterminal under all three policies")
        visits[state] += 1
        require(visits[state] < K, "past history already ended by repetition")
        states.append(state)
        if i:
            source = states[i - 1]
            matching = [m for m in rules.moves(source)
                        if m.tag == history[i - 1]["move"]]
            require(len(matching) == 1 and not matching[0].ejection and
                    matching[0].successor == state, "illegal named history move")
            transitions.append({"from": history[i - 1]["state"],
                                "move": matching[0].tag, "to": row["state"]})
    require(history[-1] == {"state": ROOT_NAME, "move": None},
            "history does not end at the playable target")
    forbidden = frozenset(s for s, n in visits.items() if n == K - 1)
    require(sorted(rules.notation(s) for s in forbidden) == certificate["F"],
            "claimed F differs from the history-derived saturated set")
    return forbidden, {"plies": 9, "k": K, "root": ROOT_NAME,
                       "F": certificate["F"],
                       "root_in_F": states[-1] in forbidden,
                       "visit_counts": {rules.notation(s): n for s, n in visits.items()},
                       "legal_transitions": transitions}


def action_children(state, policy, rows, forbidden):
    """Regenerate all actions; original terminals take priority over entry F.

    A vertex in F is still playable as a root.  Only the incoming edges are
    changed.  Returned values are relative to the successor's side to move.
    """
    actual = rules.moves(state)
    if not actual and policy != "pass":
        return {}
    raw = [(m.tag, m.successor, m.ejection) for m in actual]
    if not actual:
        raw = [("PASS", (state[0], state[1], 1 - state[2]), False)]
    children = {}
    for tag, target, ejection in raw:
        require(tag not in children, "duplicate geometric action tag")
        require(target[2] == 1 - state[2], "successor turn failed to alternate")
        name = rules.notation(target)
        if ejection:
            require(target[state[2]].bit_count() == 3 and
                    target[1 - state[2]].bit_count() == 2,
                    "incorrect ejection terminal")
            value, distance, kind = "L", 0, "ejection"
        elif not rules.moves(target) and policy != "pass":
            value, distance, kind = (("L", 0, "no_move_loss") if policy == "loss"
                                     else ("D", None, "no_move_draw"))
        elif target in forbidden:
            value, distance, kind = "D", None, "repeat_draw"
        else:
            require(name in rows, "missing successor state row")
            child = rows[name]
            value, distance, kind = child["value"], child["distance"], "active"
        children[tag] = {"to": name, "kind": kind,
                         "value": value, "distance": distance}
    return children


def verify_table(policy, rows, by_name, forbidden):
    require(isinstance(rows, dict) and set(rows) == set(by_name),
            f"{policy}: exact 8,400-state coverage mismatch")
    for name, row in rows.items():
        require(isinstance(row, dict) and set(row) == {"value", "distance", "move"},
                f"{policy} {name}: malformed table row")
        value, distance, move = row["value"], row["distance"], row["move"]
        require(value in ("W", "D", "L"), f"{policy} {name}: invalid value")
        require((distance is None if value == "D" else
                 type(distance) is int and distance >= 0),
                f"{policy} {name}: invalid finite distance")
        require(move is None or isinstance(move, str), f"{policy} {name}: invalid move")
    children_by_name, action_count, boundaries = {}, 0, 0
    for name, state in by_name.items():
        row = rows[name]
        value, distance, strategy = row["value"], row["distance"], row["move"]
        children = action_children(state, policy, rows, forbidden)
        children_by_name[name] = children
        action_count += len(children)
        if not children:
            expected = (("L", 0, None) if policy == "loss" else ("D", None, None))
            require((value, distance, strategy) == expected,
                    f"{policy} {name}: incorrect original no-move terminal")
            boundaries += 1
            continue
        require(strategy in children, f"{policy} {name}: missing or illegal strategy")
        chosen = children[strategy]
        if value == "W":
            losing = [x["distance"] for x in children.values() if x["value"] == "L"]
            require(bool(losing) and distance == 1 + min(losing),
                    f"{policy} {name}: W minimum-distance equation")
            require((chosen["value"], chosen["distance"]) == ("L", distance - 1),
                    f"{policy} {name}: strategy misses the fastest win")
        elif value == "L":
            require(all(x["value"] == "W" for x in children.values()),
                    f"{policy} {name}: a legal reply is not opponent-winning")
            require(distance == 1 + max(x["distance"] for x in children.values()),
                    f"{policy} {name}: L maximum-resistance equation")
            require((chosen["value"], chosen["distance"]) == ("W", distance - 1),
                    f"{policy} {name}: strategy misses longest resistance")
        else:
            require(all(x["value"] != "L" for x in children.values()) and
                    any(x["value"] == "D" for x in children.values()),
                    f"{policy} {name}: incorrect draw closure")
            require(chosen["value"] == "D", f"{policy} {name}: strategy loses draw")
    require((rows[ROOT_NAME]["value"], rows[ROOT_NAME]["distance"]) == ("W", DISTANCE),
            f"{policy}: target is not an exact 15-ply win")
    maximum_distance = max(r["distance"] for r in rows.values() if r["distance"] is not None)
    report = {"states_checked": len(rows), "legal_actions_checked": action_count,
              "original_no_move_terminals_checked": boundaries,
              "counts": dict(sorted(Counter(r["value"] for r in rows.values()).items())),
              "maximum_finite_distance_for_this_F": maximum_distance,
              "states_at_maximum_for_this_F":
                  sorted(n for n, r in rows.items() if r["distance"] == maximum_distance),
              "root": {"value": "W", "distance": DISTANCE,
                       "horizon_14": "D", "horizon_15": "W"},
              "root_optimal_moves": sorted(tag for tag, child in children_by_name[ROOT_NAME].items()
                                           if (child["value"], child["distance"]) == ("L", 14)),
              "F_vertex_is_playable": {name: {"value": rows[name]["value"],
                                             "distance": rows[name]["distance"],
                                             "legal_actions": len(children_by_name[name])}
                                       for name in sorted(rules.notation(s) for s in forbidden)}}
    return children_by_name, report


def verify_upper(policy, proof, rows, children_by_name):
    require(isinstance(proof, dict) and set(proof) == {"root", "nodes"} and
            proof["root"] == ROOT_NAME, f"{policy}: malformed upper strategy")
    nodes = proof["nodes"]
    require(isinstance(nodes, dict), f"{policy}: upper nodes must be an object")
    todo, visited, edges, gray_responses, endings = [ROOT_NAME], set(), 0, 0, Counter()
    while todo:
        name = todo.pop()
        if name in visited:
            continue
        require(name in nodes and name in rows, f"{policy}: missing upper strategy node")
        visited.add(name)
        node, state = nodes[name], rules.parse(name)
        require(isinstance(node, dict) and set(node) == {"rank", "moves"},
                f"{policy} {name}: malformed upper node")
        rank = node["rank"]
        require(type(rank) is int and rank > 0 and rank == rows[name]["distance"],
                f"{policy} {name}: incorrect upper rank")
        require(rows[name]["value"] == ("W" if state[2] == 0 else "L"),
                f"{policy} {name}: upper node does not force Black's win")
        children = children_by_name[name]
        expected_tags = ({rows[name]["move"]} if state[2] == 0 else set(children))
        selected = node["moves"]
        require(isinstance(selected, list) and
                all(isinstance(x, dict) and set(x) == {"move", "to", "kind"}
                    and all(isinstance(x[key], str) for key in ("move", "to", "kind"))
                    for x in selected), f"{policy} {name}: malformed strategy edges")
        tags = [x["move"] for x in selected]
        require(len(tags) == len(set(tags)) and set(tags) == expected_tags,
                f"{policy} {name}: missing, duplicate, or extra opponent response")
        for edge in selected:
            child = children[edge["move"]]
            require((edge["to"], edge["kind"]) == (child["to"], child["kind"]),
                    f"{policy} {name}: incorrect strategy successor")
            require(child["value"] == ("L" if state[2] == 0 else "W") and
                    type(child["distance"]) is int and child["distance"] < rank,
                    f"{policy} {name}: strategy can draw, lose, or fail to decrease")
            edges += 1
            gray_responses += int(state[2] == 1)
            if child["kind"] == "active":
                todo.append(child["to"])
            else:
                require(child["distance"] == 0 and child["kind"] in ("ejection", "no_move_loss"),
                        f"{policy}: upper strategy has a nonwinning endpoint")
                endings[child["kind"]] += 1
    require(set(nodes) == visited, f"{policy}: orphan strategy node")
    return {"root_rank": DISTANCE, "nodes_checked": len(visited),
            "edges_checked": edges, "all_gray_responses_checked": gray_responses,
            "winning_end_edges": dict(endings),
            "new_repetitions_on_a_branch": 0, "F_reentries": 0}


def verify_line(policy, line, rows, children_by_name):
    require(isinstance(line, list) and len(line) == DISTANCE,
            f"{policy}: longest-resistance line must have 15 plies")
    name = ROOT_NAME
    for ply, record in enumerate(line, 1):
        require(isinstance(record, dict) and set(record) == {"state", "rank", "move", "to", "kind"},
                f"{policy}: malformed longest-resistance line")
        require(record["state"] == name and type(record["rank"]) is int and
                record["rank"] == DISTANCE - ply + 1,
                f"{policy}: incorrect line state or remaining distance")
        require(record["move"] == rows[name]["move"],
                f"{policy}: line does not use the certified optimal strategy")
        child = children_by_name[name][record["move"]]
        require((record["to"], record["kind"]) == (child["to"], child["kind"]) and
                child["distance"] == DISTANCE - ply,
                f"{policy}: line does not attain longest resistance")
        require((child["kind"] == "active") == (ply < DISTANCE),
                f"{policy}: line terminates at the wrong ply")
        name = child["to"]
    return line


def verify(certificate):
    require(isinstance(certificate, dict) and set(certificate) ==
            {"format", "k", "root", "F", "history", "goal", "policies"},
            "malformed history15 certificate")
    require(certificate["format"] == FORMAT, "unsupported history15 certificate format")
    require(certificate["goal"] == {"value": "W", "distance": 15, "insufficient_horizon": 14},
            "wrong 15-ply or 14-ply target claim")
    forbidden, history_report = verify_history(certificate)
    by_name = {rules.notation(s): s for s in rules.all_states()}
    require(len(by_name) == 8400, "incorrect independently enumerated domain")
    policies = certificate["policies"]
    require(isinstance(policies, dict) and set(policies) == set(POLICIES),
            "policy coverage mismatch")
    report = {"status": "PASS", "format": FORMAT, "history": history_report,
              "scope": "Solver-free full static Bellman certificate plus explicit "
                       "Black strategy against every Gray response. Exact equality "
                       "with the dynamic history game uses the saturated-history theorem; "
                       "this is not an enumeration of all possible histories.",
              "policies": {}}
    for policy in POLICIES:
        supplied = policies[policy]
        require(isinstance(supplied, dict) and
                set(supplied) == {"table", "upper_strategy", "longest_line"},
                f"{policy}: malformed policy certificate")
        rows = supplied["table"]
        children, summary = verify_table(policy, rows, by_name, forbidden)
        summary["upper_strategy"] = verify_upper(policy, supplied["upper_strategy"], rows, children)
        summary["longest_resistance_line"] = verify_line(policy, supplied["longest_line"], rows, children)
        report["policies"][policy] = summary
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output:
        args.output = guard_output_file(args.output, inputs=(args.certificate,))
    rules.solve = no_solver
    report = verify(load_json(args.certificate))
    text = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
