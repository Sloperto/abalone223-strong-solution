"""Reject corrupt small center proofs, also under Python -O and -OO."""
from __future__ import annotations

import argparse
import copy
import json
from pathlib import Path

from io_utils import guard_output_file, load_json, strict_json_loads
import verify_center_refinements as v


def set_at(cert, path, value):
    node = cert
    for key in path[:-1]:
        node = node[key]
    node[path[-1]] = value


def run(certificate=v.CERTIFICATE):
    original = load_json(certificate)
    v.verify_tactics(original)
    mutations = [
        ("missing_upper_root", lambda c: c["upper"].pop("N12")),
        ("missing_gray_response", lambda c: c["upper"]["N10"]["replies"].pop("a→b")),
        ("legal_nonejection_claimed_ejection", lambda c: set_at(c,
         ("upper", "N10", "replies", "a→b", "eject"), "f→e")),
        ("cyclic_upper_reference", lambda c: set_at(c,
         ("upper", "N13", "replies", "ab→bc", "reference"), "N13")),
        ("understated_upper_bound", lambda c: set_at(c, ("upper", "N13", "bound"), 3)),
        ("missing_unrestricted_black_move", lambda c: c["lower_free"]["def/abh;B"].pop("f→i")),
        ("legal_reply_with_false_no_ejection_leaf", lambda c: set_at(c,
         ("lower_free", "def/abh;B", "e→i"), "b→c")),
        ("missing_center_retaining_move", lambda c: c["lower_center"]["def/bcj;B"]["moves"].pop("d→a")),
        ("overstated_center_lower_horizon", lambda c: set_at(c,
         ("lower_center", "def/acj;B", "horizon"), 5)),
        ("wrong_center_lower_reference", lambda c: set_at(c,
         ("lower_center", "def/abh;B", "moves", "def→efg", "target_after_L"), "def/bcj;B")),
        ("false_center_lower_leaf", lambda c: set_at(c,
         ("lower_center", "def/acj;B", "moves", "d→h", "reply"), "a→b")),
        ("unexpected_proof_field", lambda c: set_at(c, ("upper", "N10", "trusted"), True)),
        ("noninteger_bound_equal_in_python", lambda c: set_at(c, ("upper", "N10", "bound"), 3.0)),
    ]
    rejected = []
    for label, mutate in mutations:
        cert = copy.deepcopy(original)
        mutate(cert)
        try:
            v.verify_tactics(cert)
        except ValueError as error:
            rejected.append({"mutation": label, "rejected": True, "reason": str(error)})
        else:
            raise ValueError("corrupt center proof accepted: " + label)
    duplicate = json.dumps(original, ensure_ascii=False)
    duplicate = duplicate.replace('"bound": 3', '"bound": 1, "bound": 3', 1)
    try:
        v.verify_tactics(strict_json_loads(duplicate))
    except ValueError as error:
        rejected.append({"mutation": "duplicate_json_key_with_correct_last_value",
                         "rejected": True, "reason": str(error)})
    else:
        raise ValueError("duplicate-key center proof accepted")
    return {"status": "PASS", "distinct_mutations": len(rejected),
            "all_rejected": True, "results": rejected}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=v.CERTIFICATE)
    parser.add_argument("--output", type=Path, default=v.ROOT / ".check_center_refinement_mutations.json")
    args = parser.parse_args()
    args.output = guard_output_file(args.output, inputs=(args.certificate,))
    report = run(args.certificate)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
