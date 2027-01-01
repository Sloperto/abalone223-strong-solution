"""Build a complete static certificate for the supplied legal 15-ply example.

Generation uses history_game.solve_static.  The separate verifier imports no
static solver and regenerates every legal action, so its acceptance does not
rely on the generating solver or the source attachment's claimed PASS status.
"""
from __future__ import annotations

import argparse
import gzip
import io
import json
from pathlib import Path

import independent_engine as rules
from history_game import abalone_game, score_after, solve_static
from io_utils import guard_output_file, load_json
from verify_history15_certificate import (FORMAT, ROOT, ROOT_NAME, FORBIDDEN_NAME,
                                         POLICIES, DISTANCE, action_children,
                                         require, verify, verify_history)


def upper_graph(rows, children):
    todo, nodes = [ROOT_NAME], {}
    while todo:
        name = todo.pop()
        if name in nodes:
            continue
        state = rules.parse(name)
        tags = [rows[name]["move"]] if state[2] == 0 else sorted(children[name])
        edges = []
        for tag in tags:
            child = children[name][tag]
            edges.append({"move": tag, "to": child["to"], "kind": child["kind"]})
            if child["kind"] == "active":
                todo.append(child["to"])
        nodes[name] = {"rank": rows[name]["distance"], "moves": edges}
    return {"root": ROOT_NAME, "nodes": dict(sorted(nodes.items()))}


def longest_line(rows, children):
    name, records = ROOT_NAME, []
    for unused in range(DISTANCE):
        row = rows[name]
        child = children[name][row["move"]]
        records.append({"state": name, "rank": row["distance"], "move": row["move"],
                        "to": child["to"], "kind": child["kind"]})
        if child["kind"] != "active":
            break
        name = child["to"]
    return records


def build(source):
    certificate = {"format": FORMAT, "k": source["k"], "root": source["root"],
                   "F": source["saturated_set"], "history": source["history"],
                   "goal": {"value": "W", "distance": 15, "insufficient_horizon": 14},
                   "policies": {}}
    forbidden, unused = verify_history(certificate)
    require(forbidden == {rules.parse(FORBIDDEN_NAME)}, "unexpected derived boundary")
    states = sorted(rules.all_states(), key=rules.notation)
    for policy in POLICIES:
        game = abalone_game(policy)
        values, distances = solve_static(game, forbidden)
        rows = {}
        for state in states:
            score, distance = values[state], distances[state]
            mover = 1 if state[2] == 0 else -1
            value = "D" if score == 0 else "W" if score == mover else "L"
            selected = None
            if state not in game.terminal:
                eligible = []
                for edge in game.actions[state]:
                    child_score, child_distance = score_after(game, forbidden, values, distances, edge)
                    if child_score == score and (not score or child_distance == distance - 1):
                        eligible.append(edge.tag)
                require(bool(eligible), "solver did not provide an optimal action")
                selected = min(eligible)
            rows[rules.notation(state)] = {"value": value, "distance": distance, "move": selected}
        children = {rules.notation(s): action_children(s, policy, rows, forbidden) for s in states}
        certificate["policies"][policy] = {"table": rows,
                                           "upper_strategy": upper_graph(rows, children),
                                           "longest_line": longest_line(rows, children)}
    return certificate


def encoded(certificate):
    raw = (json.dumps(certificate, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")) + "\n").encode("utf-8")
    destination = io.BytesIO()
    with gzip.GzipFile(fileobj=destination, mode="wb", filename="", mtime=0) as archive:
        archive.write(raw)
    return destination.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=ROOT / "provenance/legal_15ply_history.json")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = guard_output_file(args.output, inputs=(args.source,))
    require(output.suffix == ".gz", "certificate output must end in .gz")
    certificate = build(load_json(args.source))
    report = verify(certificate)
    data = encoded(certificate)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(data)
    print(json.dumps({"status": "PASS", "gzip_bytes": len(data),
                      "policies": {p: {"distance": report["policies"][p]["root"]["distance"],
                                       "states_checked": report["policies"][p]["states_checked"],
                                       "upper_strategy": report["policies"][p]["upper_strategy"]}
                                   for p in POLICIES}}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
