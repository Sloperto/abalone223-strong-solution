"""Compute exact center-retention costs by bounded-horizon minimax.

Only independent_engine.moves is used.  No full-game solver, certificate,
stored distance, or geometric rank is read.  The already proved central
upper bound is eight plies; the calculation tests each horizon from zero
through eight and records the first horizon at which Black can force victory.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

import independent_engine as e
from io_utils import guard_output_file

ROOT = Path(__file__).resolve().parents[1]
REPRESENTATIVES = {
    "def/acj;B": (3, 5), "def/bcj;B": (3, 5),
    "def/abh;B": (5, 7), "def/ach;B": (5, 7),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def central_states():
    states = []
    for third in "abcdghij":
        black = e.mask("ef" + third)
        available = [x for x in e.LETTERS if not black & e.mask(x)]
        for gray in combinations(available, 3):
            states.extend((black, e.mask("".join(gray)), turn) for turn in (0, 1))
    return tuple(states)


def make_horizon_calculator(policy):
    require(policy in ("pass", "loss", "draw"), "unknown no-move policy")

    @lru_cache(maxsize=None)
    def within(s, horizon, restricted):
        # Original game terminals have priority, including at horizon zero.
        if s[1].bit_count() < 3:
            return True
        if s[0].bit_count() < 3:
            return False
        if restricted:
            require(s[0] & e.CENTER == e.CENTER,
                    "center constraint must hold at every nonterminal node")
        actual = e.moves(s)
        if not actual:
            if policy == "loss":
                return s[2] == 1
            if policy == "draw" or horizon == 0:
                return False
            return within((s[0], s[1], 1 - s[2]), horizon - 1, restricted)
        if horizon == 0:
            return False
        if s[2] == 0:
            allowed = (m for m in actual if not restricted or m.ejection
                       or m.successor[0] & e.CENTER == e.CENTER)
            return any(within(m.successor, horizon - 1, restricted) for m in allowed)
        return all(within(m.successor, horizon - 1, restricted) for m in actual)

    def distance(s, restricted):
        for horizon in range(9):
            if within(s, horizon, restricted):
                return horizon
        return None

    return within, distance


def compute_policy(policy, states):
    within, distance = make_horizon_calculator(policy)
    records = []
    owner_hist = Counter()
    center_owner_hist = Counter()
    safe_opponent_hist = Counter()
    center_safe_opponent_hist = Counter()
    owner_differences = []
    opponent_differences = []
    outside = []
    for s in states:
        text = e.notation(s)
        free = distance(s, False)
        center = distance(s, True)
        if s[2] == 1 and any(m.ejection for m in e.moves(s)):
            require(free is None and center is None,
                    "Gray immediate ejection must preclude forced Black victory")
            outside.append(text)
            continue
        require(type(free) is int and type(center) is int,
                "every applicable central state must be won within eight plies")
        require(center - free in (0, 2), "center retention costs zero or two plies")
        row = {"state": text, "distance": free, "center_distance": center,
               "difference": center - free}
        if s[2] == 0:
            owner_hist[free] += 1
            center_owner_hist[center] += 1
            if center > free:
                fastest = [m for m in e.moves(s) if within(m.successor, free - 1, False)]
                require(fastest and all(not m.ejection and
                                       m.successor[0] & e.CENTER != e.CENTER for m in fastest),
                        "every fastest first move must release a central cell")
                row["all_fastest_first_moves"] = [m.tag for m in fastest]
                owner_differences.append(row)
        else:
            safe_opponent_hist[free] += 1
            center_safe_opponent_hist[center] += 1
            if center > free:
                opponent_differences.append(row)
        records.append(row)
    expected = {e.notation(e.transform(e.parse(text), k))
                for text in REPRESENTATIVES for k in range(4)}
    require(len(expected) == 16 and {row["state"] for row in owner_differences} == expected,
            "exact four orbits, sixteen owner-turn exceptional states")
    lookup = {row["state"]: row for row in records}
    for text, pair in REPRESENTATIVES.items():
        require((lookup[text]["distance"], lookup[text]["center_distance"]) == pair,
                "representative exact distances")
    require(len(states) == 560 and len(records) == 540 and len(outside) == 20,
            "central state and immediate-ejection boundary coverage")
    require(len(owner_differences) == 16 and len(opponent_differences) == 30,
            "exact scope of the two-ply cost")
    require(dict(owner_hist) == {1: 222, 3: 28, 5: 26, 7: 4}, "owner distance histogram")
    require(dict(center_owner_hist) == {1: 222, 3: 20, 5: 26, 7: 12},
            "center-retaining owner distance histogram")
    summary = {
        "status": "PASS", "policy": policy,
        "black_center_states_including_both_turns": len(states),
        "owner_turn_states": 280, "owner_turn_cost_two": len(owner_differences),
        "owner_turn_cost_zero": 280 - len(owner_differences),
        "safe_opponent_turn_states": 260,
        "safe_opponent_turn_cost_two": len(opponent_differences),
        "safe_opponent_turn_cost_zero": 260 - len(opponent_differences),
        "excluded_opponent_immediate_ejection_states": len(outside),
        "owner_distance_histogram": dict(sorted(owner_hist.items())),
        "center_owner_distance_histogram": dict(sorted(center_owner_hist.items())),
        "safe_opponent_distance_histogram": dict(sorted(safe_opponent_hist.items())),
        "center_safe_opponent_distance_histogram": dict(sorted(center_safe_opponent_hist.items())),
        "memoized_horizon_nodes": within.cache_info().currsize,
    }
    within.cache_clear()
    return summary, records, outside


def run():
    states = central_states()
    require(len(states) == len(set(states)) == 560, "unique static central states")
    policies = {}
    reference = None
    excluded_reference = None
    for policy in ("pass", "loss", "draw"):
        summary, records, excluded = compute_policy(policy, states)
        policies[policy] = summary
        if reference is None:
            reference, excluded_reference = records, excluded
        else:
            require(records == reference and excluded == excluded_reference,
                    "all policies must agree on every central cost and each exceptional state's fastest move set")
    return {"status": "PASS", "method": __doc__, "horizons": list(range(9)),
            "all_three_policies_identical": True, "policies": policies,
            "common_central_records": reference,
            "excluded_gray_immediate_ejection_states": excluded_reference}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / ".check_center_costs.json")
    args = parser.parse_args()
    args.output = guard_output_file(args.output)
    report = run()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("common_central_records", "excluded_gray_immediate_ejection_states")},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
