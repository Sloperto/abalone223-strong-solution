"""Check geometric central bounds and small center-release tactics.

The geometric strategy reads no certificate or distance table.  The tactical
certificate is a finite proof: all Gray replies for an upper bound, all allowed
Black moves with one Gray reply for a lower bound.  No solver is called.
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

import independent_engine as e
from io_utils import guard_output_file, load_json

ROOT = Path(__file__).resolve().parents[1]
CERTIFICATE = ROOT / "certificates/center_refinements_certificate.json"
FORMAT = "abalone223-center-refinements-v1"
METHOD = ("Static geometric central strategy and small upper/lower tactical "
          "certificate, verified with move generation only; no solver or "
          "stored distance table is used.")
UPPER_ROOTS = {
    "N10": ("def/acj;B", 3), "N12": ("def/bcj;B", 3),
    "N13": ("def/abh;B", 5), "N14": ("def/ach;B", 5),
    "A": ("dei/bch;B", 3),
}
FREE_ROOTS = {"def/abh;B", "def/ach;B"}
CENTER_ROOTS = {
    "def/acj;B": 3, "def/bcj;B": 3,
    "def/abh;B": 5, "def/ach;B": 5,
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fields(obj, expected, label):
    require(type(obj) is dict and set(obj) == set(expected), label + ": fields")


def indexed_moves(s):
    actual = e.moves(s)
    indexed = {m.tag: m for m in actual}
    require(len(indexed) == len(actual), "move labels must be unique")
    return indexed


def central_owner_states():
    """All 280 static black-center, black-to-move placements, no value lookup."""
    states = []
    for third in "abcdghij":
        black = e.mask("ef" + third)
        empty = [x for x in e.LETTERS if not black & e.mask(x)]
        states.extend((black, e.mask("".join(gray)), 0)
                      for gray in combinations(empty, 3))
    return tuple(states)


def safe_left_entries(gray):
    return (not gray & e.mask("a") and gray & e.mask("bc") != e.mask("bc"),
            not gray & e.mask("h") and gray & e.mask("ij") != e.mask("ij"))


def geometric_rank(s):
    require(s[2] == 0 and s[0] & e.CENTER == e.CENTER,
            "geometric rank requires Black center ownership and Black turn")
    normalized = [(k, e.transform(s, k)) for k in range(4)]
    k, n = next((k, n) for k, n in normalized
                if n[0] in (e.mask("aef"), e.mask("bef"), e.mask("def")))
    black, gray, _ = n
    if black == e.mask("aef"):
        rank, kind = (1 if gray & e.mask("dgi") else 3), "endpoint"
    elif black == e.mask("bef"):
        rank, kind = (1 if gray & e.mask("dghj") else 5), "middle"
    elif gray & e.mask("g"):
        rank, kind = 1, "side"
    else:
        rank, kind = (5 if any(safe_left_entries(gray)) else 7), "side"
    return k, n, rank, kind


def geometric_choice(s):
    k, n, rank, kind = geometric_rank(s)
    if rank == 1:
        actual = [m for m in e.moves(s) if m.ejection]
        require(bool(actual), "static immediate target needs an actual ejection")
        return min(actual, key=lambda m: m.tag)
    if kind == "endpoint":
        tag = "ae→ei" if n[1] & e.mask("b") else "a→b"
    elif kind == "middle":
        tag = "be→eh"
    elif rank == 7:
        tag = "def→efg"
    else:
        tag = "d→a" if safe_left_entries(n[1])[0] else "d→h"
    legal = indexed_moves(n)
    require(tag in legal, "geometric preparation must be legal")
    target = e.transform(legal[tag].successor, k)
    actual = [m for m in e.moves(s) if m.successor == target]
    require(bool(actual), "symmetry must transport the chosen preparation")
    return min(actual, key=lambda m: m.tag)


def verify_safe_entry_lemma():
    unsafe = set()
    safe_entries = 0
    safe_replies = 0
    for gray in combinations("abchij", 3):
        s = e.parse("def/" + "".join(gray) + ";B")
        require(not any(m.ejection for m in e.moves(s)),
                "safe-entry lemma assumes Black has no immediate ejection")
        safe = safe_left_entries(s[1])
        if not any(safe):
            unsafe.add("".join(gray))
        for allowed, tag in zip(safe, ("d→a", "d→h")):
            if not allowed:
                continue
            safe_entries += 1
            own = indexed_moves(s)[tag]
            replies = e.moves(own.successor)
            require(replies, "opponent remains mobile after safe entry")
            for reply in replies:
                safe_replies += 1
                require(not reply.ejection and reply.successor[0] == own.successor[0],
                        "safe-entry opponent reply must preserve all Black stones")
                require(geometric_rank(reply.successor)[2] <= 3,
                        "safe entry must reach endpoint rank at most three")
    require(unsafe == {"abh", "ach", "ahi", "ahj", "aij", "bch"},
            "exact six double-unsafe placements")
    response_table = {
        "abh": {"b→c": ("ach", "j"), "ab→bc": ("bch", "j"),
                "h→i": ("abi", "j")},
        "ach": {"a→b": ("bch", "j"), "c→b": ("abh", "j"),
                "h→i": ("aci", "j")},
        "aij": {"a→b": ("bij", "c"), "i→h": ("ahj", "c"),
                "ij→hi": ("ahi", "c")},
    }
    all_shift_replies = 0
    for gray, listed in response_table.items():
        own = indexed_moves(e.parse("def/" + gray + ";B"))["def→efg"]
        replies = indexed_moves(own.successor)
        non_d = {}
        for tag, reply in replies.items():
            all_shift_replies += 1
            require(not reply.ejection and reply.successor[0] == e.mask("efg"),
                    "center-line shift must be safe against every reply")
            if reply.successor[1] & e.mask("d"):
                require(any(m.ejection for m in e.moves(reply.successor)),
                        "reply into d must admit direct ejection")
            else:
                non_d[tag] = reply
        require(set(non_d) == set(listed), "all non-d shift replies must be listed")
        for tag, (gray_after, endpoint) in listed.items():
            target = non_d[tag].successor
            require(target[1] == e.mask(gray_after), "shift response destination")
            entering = indexed_moves(target)["g→" + endpoint]
            subsequent = e.moves(entering.successor)
            require(subsequent, "opponent mobile on the opposite safe side")
            for reply in subsequent:
                require(not reply.ejection and reply.successor[0] == entering.successor[0],
                        "opposite endpoint entry must also be safe")
    return {"normalized_no_ejection_states": 20,
            "safe_entries_checked": safe_entries,
            "safe_entry_gray_replies": safe_replies,
            "double_unsafe_states": sorted(unsafe),
            "shift_representatives": 3, "shift_gray_replies": all_shift_replies,
            "shift_non_d_replies": 9}


def verify_geometry():
    histogram = Counter()
    branches = 0
    details = []
    states = central_owner_states()
    require(len(states) == 280 and len(set(states)) == 280, "central coverage")
    for s in states:
        _, _, rank, _ = geometric_rank(s)
        require((rank == 1) == any(m.ejection for m in e.moves(s)),
                "static ejection targets must be exact")
        own = geometric_choice(s)
        row = {"state": e.notation(s), "geometric_rank": rank, "choice": own.tag}
        histogram[rank] += 1
        if rank > 1:
            require(not own.ejection and own.successor[0] & e.CENTER == e.CENTER,
                    "nonterminal preparation must retain e and f")
            replies = e.moves(own.successor)
            require(replies, "Gray must be mobile")
            row["all_gray_reply_ranks"] = []
            for reply in replies:
                branches += 1
                require(not reply.ejection and reply.successor[0] == own.successor[0],
                        "Gray cannot change Black's configuration")
                next_rank = geometric_rank(reply.successor)[2]
                require(next_rank + 2 <= rank, "strict full-round geometric decrease")
                row["all_gray_reply_ranks"].append({
                    "move": reply.tag, "state": e.notation(reply.successor),
                    "rank": next_rank})
        details.append(row)
    require(dict(histogram) == {1: 222, 3: 16, 5: 30, 7: 12},
            "geometric rank coverage changed")
    require(branches == 258, "geometric strategy branch coverage changed")
    return {"owner_turn_states": len(states), "rank_histogram": dict(sorted(histogram.items())),
            "all_gray_responses": branches, "safe_entry_lemma": verify_safe_entry_lemma(),
            "states": details}


def black_mobility_boundary(s, restricted=False):
    require(s[2] == 0 and s[0].bit_count() == s[1].bit_count() == 3,
            "lower node must be a nonterminal Black-to-move state")
    actual = indexed_moves(s)
    require(actual, "Black must have a real legal move at every lower node")
    for move in actual.values():
        if restricted and not move.ejection and move.successor[0] & e.CENTER != e.CENTER:
            continue
        require(move.ejection or bool(e.moves(move.successor)),
                "no hidden Black win by immobilizing Gray")


def one_ply_lower(s, restricted=False):
    black_mobility_boundary(s, restricted)
    require(not any(m.ejection for m in e.moves(s)), "false no-one-ply-win leaf")


def verify_tactics(cert):
    fields(cert, {"format", "upper", "lower_free", "lower_center"}, "certificate")
    require(cert["format"] == FORMAT, "certificate format")
    fields(cert["upper"], UPPER_ROOTS, "upper roots")
    fields(cert["lower_free"], FREE_ROOTS, "unrestricted lower roots")
    fields(cert["lower_center"], CENTER_ROOTS, "center lower roots")
    upper_branches = 0
    free_branches = 0
    center_branches = 0
    for name, row in cert["upper"].items():
        fields(row, {"state", "bound", "move", "replies"}, "upper row " + name)
        require(type(row["bound"]) is int and
                (row["state"], row["bound"]) == UPPER_ROOTS[name],
                "upper theorem root and exact claimed bound")
        s = e.parse(row["state"])
        own_moves = indexed_moves(s)
        require(row["move"] in own_moves, "upper first move must be legal")
        own = own_moves[row["move"]]
        require(not own.ejection, "upper row is a nonterminal preparation")
        replies = indexed_moves(own.successor)
        require(replies and type(row["replies"]) is dict and
                set(replies) == set(row["replies"]), "upper must cover all Gray replies")
        for tag, witness in row["replies"].items():
            upper_branches += 1
            reply = replies[tag]
            require(not reply.ejection, "upper strategy allows a Gray ejection")
            require(type(witness) is dict and set(witness) in ({"eject"}, {"reference"}),
                    "one upper witness kind is required")
            if "reference" in witness:
                target_name = witness["reference"]
                require(target_name in cert["upper"], "unknown upper reference")
                target = cert["upper"][target_name]
                require(e.notation(reply.successor) == target["state"] and
                        type(target["bound"]) is int and target["bound"] + 2 <= row["bound"],
                        "upper reference state and strictly smaller bound")
            else:
                legal = indexed_moves(reply.successor)
                require(witness["eject"] in legal and legal[witness["eject"]].ejection,
                        "upper witness must be an actual Black ejection")
                require(row["bound"] >= 3, "upper ejection needs three plies")
    for text, responses in cert["lower_free"].items():
        s = e.parse(text)
        black_mobility_boundary(s)
        actual = indexed_moves(s)
        require(type(responses) is dict and set(responses) == set(actual),
                "lower must cover all unrestricted Black first moves")
        for tag, response in responses.items():
            free_branches += 1
            own = actual[tag]
            require(not own.ejection, "unrestricted lower root has immediate Black ejection")
            replies = indexed_moves(own.successor)
            require(type(response) is str and response in replies, "legal lower Gray reply")
            reply = replies[response]
            if not reply.ejection:
                one_ply_lower(reply.successor)
    for text in ("def/acj;B", "def/bcj;B"):
        one_ply_lower(e.parse(text))
    for text, row in cert["lower_center"].items():
        fields(row, {"horizon", "moves"}, "center lower row")
        require(type(row["horizon"]) is int and row["horizon"] == CENTER_ROOTS[text],
                "center lower claimed horizon")
        s = e.parse(text)
        black_mobility_boundary(s, True)
        actual = {tag: m for tag, m in indexed_moves(s).items()
                  if m.ejection or m.successor[0] & e.CENTER == e.CENTER}
        require(type(row["moves"]) is dict and set(row["moves"]) == set(actual),
                "lower must cover every center-retaining Black first move")
        for tag, response in row["moves"].items():
            center_branches += 1
            fields(response, {"reply", "target_after_L"}, "center lower response")
            own = actual[tag]
            require(not own.ejection, "center lower root has immediate Black ejection")
            replies = indexed_moves(own.successor)
            require(response["reply"] in replies, "legal center lower Gray reply")
            reply = replies[response["reply"]]
            target = response["target_after_L"]
            if target is not None:
                require(type(target) is str and target in cert["lower_center"],
                        "known center lower reference")
                target_row = cert["lower_center"][target]
                require(not reply.ejection and e.notation(e.transform(reply.successor, 1)) == target,
                        "center lower reference after L must match the reached state")
                require(type(target_row["horizon"]) is int and
                        target_row["horizon"] + 2 == row["horizon"],
                        "center lower horizon must strictly decrease")
            elif not reply.ejection:
                require(row["horizon"] == 3, "center lower leaf has one remaining Black ply")
                one_ply_lower(reply.successor, True)
    for text, blocked in CENTER_ROOTS.items():
        require(geometric_rank(e.parse(text))[2] == blocked + 2,
                "small center lower must match its geometric upper")
    require((upper_branches, free_branches, center_branches) == (22, 17, 7),
            "small tactic coverage changed")
    return {"upper_rows": len(cert["upper"]), "all_upper_gray_replies": upper_branches,
            "all_unrestricted_black_lower_moves": free_branches,
            "all_center_retaining_black_lower_moves": center_branches,
            "representatives": [
                {"state": text, "distance": 3 if blocked == 3 else 5,
                 "center_distance": blocked + 2, "difference": 2}
                for text, blocked in CENTER_ROOTS.items()],
            "policies": ["pass", "loss", "draw"]}


def run(certificate=CERTIFICATE):
    cert = load_json(certificate)
    return {"status": "PASS", "method": METHOD,
            "geometry": verify_geometry(), "small_tactics": verify_tactics(cert)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=CERTIFICATE)
    parser.add_argument("--output", type=Path, default=ROOT / ".check_center_refinements.json")
    args = parser.parse_args()
    args.output = guard_output_file(args.output, inputs=(args.certificate,))
    report = run(args.certificate)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    summary = {"status": report["status"],
               "geometry": {k: v for k, v in report["geometry"].items() if k != "states"},
               "small_tactics": report["small_tactics"]}
    print(json.dumps(summary, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
