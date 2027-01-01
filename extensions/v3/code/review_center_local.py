"""Local review of center proof data using the user's coordinate engine.

Does not load or call the new fixed-ray engine, the center certificate builder,
any global solver, any exact game-distance table, or any original repository.
Only the three normalized center placements and certificate-local moves are
examined. This is a cross-check of two rule implementations, not another newly
written independent rule engine.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
from itertools import combinations
from pathlib import Path
from io_utils import guard_output_file, load_json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(engine_path: Path, directory: Path):
    spec = importlib.util.spec_from_file_location("provided_coordinate_engine", engine_path)
    require(spec is not None and spec.loader is not None, "engine load")
    e = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(e)
    load = lambda name: load_json(directory / name)
    codes = ("I", "L", "H", "R")
    canonical = lambda s: min(e.text(e.normalized(s, c)) for c in codes)
    local_states = 0
    nonterminal_gray_moves = 0
    expected = set()
    class_types = {}
    threat = {"aef": set("dgi"), "bef": set("dghj"), "def": set("g")}
    for black, dangerous in threat.items():
        representatives = set()
        nonimmediate = 0
        for combo in combinations(sorted(set(e.LETTERS) - set(black)), 3):
            gray = "".join(combo)
            state = black, gray, 0
            local_states += 1
            immediate = any(m["ejection"] for m in e.legal(state).values())
            require(immediate == bool(set(gray) & dangerous), "analytic immediate threat characterization")
            if not immediate:
                nonimmediate += 1
                representatives.add(canonical(state))
            replies = e.legal((black, gray, 1))
            require(bool(replies), "Gray has an outer-ring move")
            for move in replies.values():
                require(set("ef") <= set(move["state"][0]), "centers cannot be pushed")
                if not move["ejection"]:
                    nonterminal_gray_moves += 1
                    require(move["state"][0] == black, "no nonterminal push of any Black stone")
        class_types[black] = {"normalized_nonimmediate_positions": nonimmediate,
                              "geometric_orbits": len(representatives)}
        expected |= representatives
    require([class_types[x]["geometric_orbits"] for x in ("aef", "bef", "def")] == [4, 1, 10],
            "4+1+10 coverage")

    upper = load("center_upper_certificate.json")
    rows = {r["id"]: r for r in upper["rows"]}
    require(len(rows) == len(upper["rows"]), "unique upper IDs")
    require({r["state"] for r in rows.values()} == expected and len(rows) == len(expected),
            "exact upper coverage")
    upper_branches = 0
    for row in rows.values():
        s = e.parse(row["state"])
        own = e.legal(s).get(row["move"])
        require(own is not None and not own["ejection"], "upper Black move")
        require(set("ef") <= set(own["state"][0]), "upper center preservation")
        require(e.text(own["state"]) == row["after_move"], "upper Black destination")
        legal = e.legal(own["state"])
        replies = {r["move"]: r for r in row["replies"]}
        require(len(replies) == len(row["replies"]) and bool(legal) and set(replies) == set(legal),
                "upper all Gray moves exactly once")
        for tag, response in replies.items():
            upper_branches += 1
            m = legal[tag]
            require(not m["ejection"] and e.text(m["state"]) == response["state"],
                    "upper Gray destination and no ejection")
            if response["kind"] == "ejection":
                witness = e.legal(m["state"]).get(response["witness"])
                require(witness is not None and witness["ejection"] and
                        witness["pushed"] == response["pushed"], "actual Black ejection")
                require(row["bound"] >= 3, "upper ejection rank")
            else:
                require(response["kind"] == "reference" and response["reference"] in rows,
                        "upper reference")
                target = rows[response["reference"]]
                require(e.text(e.normalized(m["state"], response["symmetry"])) == target["state"],
                        "upper symmetry reference")
                require(row["bound"] >= target["bound"] + 2, "upper full-round rank decrease")

    lower_results = []
    for name in ("center_lower_5_certificate.json", "center_lower_7_certificate.json"):
        certificate = load(name)
        lower_rows = {r["id"]: r for r in certificate["rows"]}
        require(len(lower_rows) == len(certificate["rows"]), "unique lower IDs")
        checked = set()
        counts = {"all_black_moves": 0, "leaves": 0, "gray_ejections": 0,
                  "all_black_moves_including_leaves_examined_for_immobility": 0}

        def visit(row_id):
            if row_id in checked:
                return
            require(row_id in lower_rows, "lower reference defined")
            row = lower_rows[row_id]
            state = e.parse(row["state"])
            h = row["horizon"]
            require(state[2] == 0 and h >= 1 and h % 2 == 1, "lower turn and horizon")
            legal = e.legal(state)
            require(bool(legal), "no Black immobility in lower certificate")
            for m in legal.values():
                counts["all_black_moves_including_leaves_examined_for_immobility"] += 1
                require(m["ejection"] or bool(e.legal(m["state"])),
                        "Black cannot win by immobilizing Gray")
            if row["kind"] == "no_immediate_ejection":
                counts["leaves"] += 1
                require(h == 1 and not any(m["ejection"] for m in legal.values()), "one-ply safety leaf")
            else:
                require(row["kind"] == "responses" and h >= 3, "lower branch row")
                responses = {r["black_move"]: r for r in row["responses"]}
                require(len(responses) == len(row["responses"]) and set(responses) == set(legal),
                        "all unrestricted Black moves")
                for tag, response in responses.items():
                    counts["all_black_moves"] += 1
                    m = legal[tag]
                    require(not m["ejection"] and e.text(m["state"]) == response["after_black"],
                            "lower Black move destination")
                    reply = e.legal(m["state"]).get(response["gray_move"])
                    require(reply is not None and e.text(reply["state"]) == response["after_gray"],
                            "lower legal Gray response")
                    if response["kind"] == "gray_ejection":
                        counts["gray_ejections"] += 1
                        require(reply["ejection"] and reply["pushed"] == response["pushed"],
                                "actual Gray ejection")
                    else:
                        require(response["kind"] == "reference" and not reply["ejection"],
                                "lower proper child")
                        child = lower_rows[response["reference"]]
                        require(child["state"] == response["after_gray"] and child["horizon"] == h - 2,
                                "lower two-ply decrease")
                        visit(response["reference"])
            checked.add(row_id)

        visit(certificate["root"])
        require(checked == set(lower_rows), "no unused lower proof block")
        lower_results.append({"file": name, "root": certificate["root"], "rows": len(checked), **counts})

    corner_branches = 0
    for start in ("aef/bch;B", "aef/bhj;B"):
        legal = e.legal(e.parse(start))
        require(bool(legal) and not any(m["ejection"] for m in legal.values()),
                "corner has no immediate ejection")
        for move in legal.values():
            require(bool(e.legal(move["state"])), "corner cannot immobilize Gray in one ply")
            corner_branches += 1
    links = []
    for start, tag, target, symmetry in (
            ("aef/bdj;G", "d→h", "aef/bhj;B", "I"),
            ("bef/ach;G", "h→i", "bef/aci;B", "I"),
            ("def/abh;G", "ab→bc", "efg/abj;B", "L")):
        state = e.parse(start)
        legal = e.legal(state)
        require(not any(m["ejection"] for m in legal.values()), "safe Gray-turn sharpness root")
        move = legal[tag]
        require(not move["ejection"] and e.text(e.normalized(move["state"], symmetry)) == target,
                "sharpness lower link")
        links.append({"start": start, "move": tag, "after": e.text(move["state"]),
                      "target": target, "symmetry": symmetry})
    return {"status": "PASS", "scope": "local coordinate-engine cross-check; no global solver",
            "three_normalized_center_placements_examined": local_states,
            "local_gray_nonterminal_moves_preserve_entire_black_placement": nonterminal_gray_moves,
            "analytic_coverage": class_types, "upper_rows": len(rows),
            "upper_all_gray_branches": upper_branches, "lower": lower_results,
            "corner_lower_bound_all_moves": corner_branches, "sharpness_links": links}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--engine", type=Path, required=True)
    parser.add_argument("--directory", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output = guard_output_file(args.output, inputs=(args.engine, args.directory))
    report = run(args.engine, args.directory)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(report, ensure_ascii=False, indent=2))
