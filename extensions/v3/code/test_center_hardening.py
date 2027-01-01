"""Adversarial certificate checks; invoke normally and under python -OO."""
from __future__ import annotations

from copy import deepcopy
from pathlib import Path
import argparse
import json
import sys

import independent_engine as e
import verify_center_certificate as v
from io_utils import guard_output_file, load_json

ROOT = Path(__file__).resolve().parents[1] / "certificates"


def run():
    upper = load_json(ROOT / "center_upper_certificate.json")
    lower = load_json(ROOT / "center_lower_7_certificate.json")
    cases = []

    bad = deepcopy(upper)
    bad["rows"][0]["replies"].pop()
    cases.append(("omitted opponent reply", lambda x: v.verify_upper(x), bad))

    bad = deepcopy(upper)
    response = bad["rows"][0]["replies"][0]
    nonterminal = next(m for m in e.moves(e.parse(response["state"])) if not m.ejection)
    response["witness"], response["pushed"] = nonterminal.tag, e.letters(nonterminal.pushed)
    cases.append(("legal non-ejection claimed as ejection", lambda x: v.verify_upper(x), bad))

    bad = deepcopy(upper)
    response = next(r for row in bad["rows"] for r in row["replies"] if r["kind"] == "reference")
    response["reference"] = "C99_UNDEFINED"
    cases.append(("undefined upper reference", lambda x: v.verify_upper(x), bad))

    bad = deepcopy(upper)
    by_id = {row["id"]: row for row in bad["rows"]}
    response = next(r for row in bad["rows"] for r in row["replies"] if r["kind"] == "reference")
    state, target = e.parse(response["state"]), by_id[response["reference"]]["state"]
    response["symmetry"] = next(v.NAMES[k] for k in range(4)
                                if e.notation(e.transform(state, k)) != target)
    cases.append(("wrong upper symmetry", lambda x: v.verify_upper(x), bad))

    bad = deepcopy(upper)
    next(row for row in bad["rows"] if row["id"] == "C06")["bound"] = 3
    cases.append(("rank reduced without supporting replies", lambda x: v.verify_upper(x), bad))

    bad = deepcopy(upper)
    bad["rows"].pop()
    cases.append(("omitted center representative", lambda x: v.verify_upper(x), bad))

    bad = deepcopy(upper)
    duplicate = deepcopy(bad["rows"][0])
    duplicate["id"] = "C99_ORPHAN"
    bad["rows"].append(duplicate)
    cases.append(("extraneous duplicate representative", lambda x: v.verify_upper(x), bad))

    check_lower = lambda x: v.verify_lower(x, "efg/abj;B", 5)
    bad = deepcopy(lower)
    next(row for row in bad["rows"] if row["id"] == bad["root"])["responses"].pop()
    cases.append(("omitted unrestricted Black alternative", check_lower, bad))

    bad = deepcopy(lower)
    response = next(r for row in bad["rows"] if row["kind"] == "responses"
                    for r in row["responses"] if r["kind"] == "reference")
    response["reference"] = "UNDEFINED"
    cases.append(("undefined lower reference", check_lower, bad))

    bad = deepcopy(lower)
    existing_ids = {row["id"] for row in bad["rows"]}
    orphan = next(s for s in e.all_states() if s[2] == 0 and
                  e.notation(s) + "@1" not in existing_ids and e.moves(s) and
                  not any(m.ejection for m in e.moves(s)))
    orphan_text = e.notation(orphan)
    new_leaf = {"id": orphan_text + "@1", "state": orphan_text, "horizon": 1,
                "kind": "no_immediate_ejection"}
    bad["rows"].append(new_leaf)
    cases.append(("unreachable lower proof block", check_lower, bad))

    bad = deepcopy(lower)
    next(row for row in bad["rows"] if row["id"] == bad["root"])["horizon"] = 3
    cases.append(("weakened root horizon", check_lower, bad))

    bad = deepcopy(lower)
    found = False
    for row in bad["rows"]:
        if row["kind"] != "responses" or row["horizon"] != 3:
            continue
        for response in row["responses"]:
            candidates = [m for m in e.moves(e.parse(response["after_black"]))
                          if not m.ejection and any(n.ejection for n in e.moves(m.successor))]
            if not candidates:
                continue
            move = candidates[0]
            name = e.notation(move.successor)
            leaf_id = name + "@1"
            response.update(gray_move=move.tag, after_gray=name, kind="reference", reference=leaf_id)
            response.pop("pushed", None)
            if not any(existing["id"] == leaf_id for existing in bad["rows"]):
                bad["rows"].append({"id": leaf_id, "state": name, "horizon": 1,
                                    "kind": "no_immediate_ejection"})
            found = True
            break
        if found:
            break
    e.require(found, "constructed a legal but losing lower response")
    cases.append(("legal Gray response leading to false safe leaf", check_lower, bad))

    results = []
    for name, verifier, corrupted in cases:
        try:
            verifier(corrupted)
        except (ValueError, KeyError, TypeError) as error:
            results.append({"mutation": name, "status": "REJECTED", "reason": str(error)})
        else:
            raise RuntimeError("corrupted proof accepted: " + name)
    return {"status": "PASS", "optimization": sys.flags.optimize,
            "mutations": results, "rejected": len(results), "accepted": 0}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output:
        args.output = guard_output_file(args.output)
    content = json.dumps(run(), ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(content)
    print(content, end="")
