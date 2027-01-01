"""Check local central-control proofs with no global solution/tablebase.

Only the fixed-ray legal-move generator is imported. The certificate builder,
global solve(), and supplied review_engine are never used by this checker.
All checks use explicit exceptions and remain active with python -O/-OO.
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import argparse
import json

import independent_engine as e
from io_utils import guard_output_file, load_json

ROOT = Path(__file__).resolve().parents[1] / "certificates"
NAMES = ("I", "L", "H", "R")


def index_unique(rows, key, label):
    result = {row[key]: row for row in rows}
    e.require(len(result) == len(rows), "duplicate " + label)
    return result


def check_state(text, turn=None):
    state = e.parse(text)
    e.require(e.notation(state) == text, "canonical state text required")
    e.require(all(bits.bit_count() == 3 for bits in state[:2]), "active state required")
    if turn is not None:
        e.require(state[2] == turn, "wrong side to move")
    return state


def check_move(state, tag):
    matching = [move for move in e.moves(state) if move.tag == tag]
    e.require(len(matching) == 1, f"illegal/ambiguous move {e.notation(state)} {tag}")
    return matching[0]


def center_class(state):
    third = e.letters(state[0] & ~e.CENTER)
    if third in "achj":
        return "corner"
    if third in "bi":
        return "top_bottom"
    e.require(third in "dg", "central placement required")
    return "side"


def verify_upper(certificate):
    e.require(certificate["format"] == "abalone223-center-upper-v1", "upper format")
    e.require(certificate["owner"] == "B", "upper protected owner")
    rows = index_unique(certificate["rows"], "id", "upper ID")
    by_state = index_unique(certificate["rows"], "state", "upper starting state")
    center_turns = [s for s in e.all_states() if s[2] == 0 and s[0] & e.CENTER == e.CENTER]
    nonglobal = [s for s in center_turns if not any(m.ejection for m in e.moves(s))]
    representatives = {e.notation(e.canonical(s, colors=False)) for s in nonglobal}
    e.require(set(by_state) == representatives, "upper representative coverage is incomplete/extraneous")
    e.require(len(representatives) == 15 and len(nonglobal) == 58, "analytic coverage counts")
    bounds = {"corner": 3, "top_bottom": 5, "side": 7}
    threat_sets = {e.mask("aef"): e.mask("dgi"), e.mask("bef"): e.mask("dghj"),
                   e.mask("def"): e.mask("g")}
    for original in center_turns:
        state = e.canonical(original, colors=False)
        e.require(state[0] in threat_sets, "one of the three geometric third-stone classes")
        e.require(any(m.ejection for m in e.moves(state)) == bool(state[1] & threat_sets[state[0]]),
                  "geometric immediate-ejection characterization")
    reply_count = 0
    rank_counts = Counter()
    for row in rows.values():
        state = check_state(row["state"], 0)
        e.require(state[0] & e.CENTER == e.CENTER, "owner has both centers")
        bound = row["bound"]
        e.require(type(bound) is int and bound in (3, 5, 7), "allowed upper rank")
        e.require(bound <= bounds[center_class(state)], "third-stone geometric bound")
        rank_counts[bound] += 1
        own = check_move(state, row["move"])
        e.require(not own.ejection and own.successor[0] & e.CENTER == e.CENTER,
                  "chosen nonterminal move retains centers")
        e.require(e.notation(own.successor) == row["after_move"], "upper own destination")
        responses = index_unique(row["replies"], "move", "upper reply")
        legal = {move.tag: move for move in e.moves(own.successor)}
        e.require(bool(legal) and set(responses) == set(legal), "all opponent moves exactly once")
        for tag, response in responses.items():
            reply = legal[tag]
            reply_count += 1
            e.require(not reply.ejection, "chosen strategy must exclude opponent ejection")
            e.require(e.notation(reply.successor) == response["state"], "upper reply destination")
            e.require(reply.successor[0] == own.successor[0], "opponent does not move center owner's stones")
            if response["kind"] == "ejection":
                witness = check_move(reply.successor, response["witness"])
                e.require(witness.ejection and e.letters(witness.pushed) == response["pushed"],
                          "actual immediate ejection witness")
                e.require(3 <= bound, "1+1+1 upper bound")
            else:
                e.require(response["kind"] == "reference", "unknown upper response kind")
                e.require(response["reference"] in rows, "undefined upper reference")
                target = rows[response["reference"]]
                e.require(response["symmetry"] in NAMES, "unknown symmetry")
                symmetry = NAMES.index(response["symmetry"])
                e.require(e.notation(e.transform(reply.successor, symmetry)) == target["state"],
                          "reference transformation must match destination")
                e.require(target["bound"] + 2 <= bound, "rank must decrease by a full round")
    opponent_turns = [(s[0], s[1], 1) for s in center_turns]
    nonterminal_responses = 0
    for state in opponent_turns:
        actual = e.moves(state)
        e.require(bool(actual), "outer-cycle argument: opponent is never immobile")
        for move in actual:
            e.require(move.successor[0] & e.CENTER == e.CENTER, "central stones cannot be pushed")
            if not move.ejection:
                nonterminal_responses += 1
                e.require(move.successor[0] == state[0], "no nonterminal push of third stone")
    safe_opponent = sum(not any(m.ejection for m in e.moves(s)) for s in opponent_turns)
    e.require(safe_opponent == 260, "safe opponent-turn coverage")
    return {"status": "PASS", "owner_turn_states": len(center_turns),
            "owner_immediate_wins": len(center_turns) - len(nonglobal),
            "owner_nonimmediate_states": len(nonglobal), "representatives": len(rows),
            "all_opponent_replies_in_table": reply_count,
            "table_ranks": dict(sorted(rank_counts.items())),
            "safe_opponent_turn_states": safe_opponent,
            "third_stone_bounds": {"a,c,h,j": [3, 4], "b,i": [5, 6], "d,g": [7, 8]},
            "independent_of_global_values": True,
            "nonterminal_opponent_moves_checked_for_full_placement_invariance": nonterminal_responses}


def verify_lower(certificate, expected_state, expected_horizon):
    e.require(certificate["format"] == "abalone223-black-delay-v1", "lower format")
    rows = index_unique(certificate["rows"], "id", "lower ID")
    e.require(certificate["root"] in rows, "defined lower root")
    root = rows[certificate["root"]]
    e.require(root["state"] == expected_state and root["horizon"] == expected_horizon,
              "claimed lower-bound root/horizon cannot change")
    checked, active_stack = set(), set()
    branch_count = leaf_count = terminal_count = 0

    def visit(row_id):
        nonlocal branch_count, leaf_count, terminal_count
        e.require(row_id in rows, "undefined lower reference")
        if row_id in checked:
            return
        e.require(row_id not in active_stack, "cyclic lower reference")
        active_stack.add(row_id)
        row = rows[row_id]
        state = check_state(row["state"], 0)
        horizon = row["horizon"]
        e.require(type(horizon) is int and horizon >= 1 and horizon % 2 == 1, "odd lower horizon")
        e.require(row_id == f"{row['state']}@{horizon}", "lower row ID matches its content")
        actual_moves = e.moves(state)
        e.require(bool(actual_moves), "lower proof never starts at an immobile Black state")
        e.require(all(m.ejection or e.moves(m.successor) for m in actual_moves),
                  "no Black alternative can immobilize Gray, including one-ply leaves")
        if row["kind"] == "no_immediate_ejection":
            e.require(horizon == 1, "leaf may only claim one-ply safety")
            e.require(not any(m.ejection for m in e.moves(state)), "leaf actually excludes every black ejection")
            leaf_count += 1
        else:
            e.require(row["kind"] == "responses" and horizon >= 3, "lower response row kind")
            responses = index_unique(row["responses"], "black_move", "lower universal Black move")
            actual = {m.tag: m for m in e.moves(state)}
            e.require(bool(actual) and set(responses) == set(actual), "all unrestricted Black moves exactly once")
            for tag, response in responses.items():
                branch_count += 1
                black = actual[tag]
                e.require(not black.ejection, "Black cannot eject immediately")
                e.require(e.notation(black.successor) == response["after_black"], "lower black destination")
                gray = check_move(black.successor, response["gray_move"])
                e.require(e.notation(gray.successor) == response["after_gray"], "lower gray destination")
                if response["kind"] == "gray_ejection":
                    e.require(gray.ejection and e.letters(gray.pushed) == response["pushed"],
                              "actual gray ejection witness")
                    terminal_count += 1
                else:
                    e.require(response["kind"] == "reference" and not gray.ejection, "proper lower reference")
                    reference = response["reference"]
                    e.require(reference in rows, "defined lower child")
                    child = rows[reference]
                    e.require(child["state"] == response["after_gray"] and child["horizon"] == horizon - 2,
                              "lower child state and two-ply horizon decrease")
                    visit(reference)
        active_stack.remove(row_id)
        checked.add(row_id)

    visit(certificate["root"])
    e.require(checked == set(rows), "unreachable/orphan lower proof block")
    return {"status": "PASS", "root": expected_state, "black_cannot_force_victory_within": expected_horizon,
            "proof_rows": len(rows), "all_black_branches": branch_count,
            "no_immediate_black_ejection_leaves": leaf_count, "gray_ejection_branches": terminal_count,
            "black_moves_unrestricted": True, "independent_of_global_values": True}


def verify_sharpness_links():
    for state_text in ("aef/bch;B", "aef/bhj;B"):
        moves = e.moves(e.parse(state_text))
        e.require(bool(moves) and not any(m.ejection for m in moves), "corner lower bound")
        e.require(all(e.moves(m.successor) for m in moves),
                  "corner lower bound cannot win by immobilizing Gray")
    tests = [("aef/bdj;G", "d→h", "aef/bhj;B", "I"),
             ("bef/ach;G", "h→i", "bef/aci;B", "I"),
             ("def/abh;G", "ab→bc", "efg/abj;B", "L")]
    for state_text, tag, target, symmetry in tests:
        state = e.parse(state_text)
        e.require(not any(m.ejection for m in e.moves(state)), "sharp opponent start has no ejection")
        move = check_move(state, tag)
        e.require(not move.ejection and e.notation(e.transform(move.successor, NAMES.index(symmetry))) == target,
                  "opponent-turn sharpness link")
    e.require(e.notation(e.transform(e.parse("efg/abj;B"), 3)) == "def/aij;B",
              "7-ply upper-bound representative")
    return {"status": "PASS", "exact_examples": {
        "aef/bch;B": 3, "aef/bdj;G": 4, "bef/aci;B": 5,
        "bef/ach;G": 6, "efg/abj;B": 7, "def/abh;G": 8}}


def run(directory=ROOT):
    load = lambda name: load_json(directory / name)
    return {"upper": verify_upper(load("center_upper_certificate.json")),
            "lower5": verify_lower(load("center_lower_5_certificate.json"), "bef/aci;B", 3),
            "lower7": verify_lower(load("center_lower_7_certificate.json"), "efg/abj;B", 5),
            "sharpness": verify_sharpness_links(), "status": "PASS"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--directory", type=Path, default=ROOT)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output:
        args.output = guard_output_file(args.output, inputs=(args.directory,))
    result = run(args.directory)
    content = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(content)
    print(content, end="")


if __name__ == "__main__":
    main()
