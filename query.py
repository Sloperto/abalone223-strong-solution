#!/usr/bin/env python3
"""Query the complete tablebase and list every move's outcome.

Example: python3 query.py --black aeh --gray cfj --turn black
Values of moves are returned from the mover's perspective, not the next player.
"""
import argparse
import gzip
import json
from pathlib import Path


def load(path):
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return json.load(f)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--black", required=True, help="three distinct labels a..j")
    p.add_argument("--gray", required=True, help="three distinct labels a..j")
    p.add_argument("--turn", choices=("black", "gray"), required=True)
    p.add_argument("--no-move", choices=("pass", "loss", "draw"), default="pass")
    p.add_argument("--results", type=Path, default=Path(__file__).resolve().parent / "results")
    args = p.parse_args()
    black, gray = args.black.lower(), args.gray.lower()
    if any(len(s) != 3 or len(set(s)) != 3 or not set(s) <= set("abcdefghij") for s in (black, gray)):
        p.error("Each color needs three distinct labels from a through j.")
    if set(black) & set(gray):
        p.error("Black and Gray must occupy disjoint cells.")
    masks = [sum(1 << (ord(c) - ord('a')) for c in s) for s in (black, gray)]
    state = masks + [int(args.turn == "gray")]
    graph = load(args.results / "full_graph.json.gz")
    cert = load(args.results / "certificate.json.gz")["policies"][args.no_move]
    i = graph["states"].index(state)
    children = graph["successors"][i]
    if not children and args.no_move == "pass":
        children = graph["pass_successors"][str(i)]
    inversion = {"W": "L", "L": "W", "D": "D"}

    def letters(mask):
        return "".join(c for j, c in enumerate("abcdefghij") if mask >> j & 1)

    moves = []
    for j in children:
        child = graph["states"][j]
        dtm = cert["dtm"][j]
        outcome = inversion[cert["value"][j]]
        moves.append({"successor_id": j,
                      "action": graph["actions"][i].get(str(j), {"kind": "forced_pass"}),
                      "resulting_black": letters(child[0]), "resulting_gray": letters(child[1]),
                      "outcome_for_mover": outcome,
                      "plies_after_choosing_move": None if dtm is None else dtm + 1,
                      "preserves_optimal_outcome": outcome == cert["value"][i],
                      "chosen_strategy": j == cert["strategy"][i]})
    print(json.dumps({"id": i, "black": letters(masks[0]), "gray": letters(masks[1]),
                      "turn": args.turn, "no_move_policy": args.no_move,
                      "value_for_player_to_move": cert["value"][i], "dtm": cert["dtm"][i],
                      "legal_moves": moves}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
