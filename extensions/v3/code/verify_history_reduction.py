"""Reproduce the accumulated-history theorem's concrete examples and boundaries.

The universal theorem is proved in proofs/ACCUMULATED_HISTORY.ko.md.  This
program checks its actual Abalone example with both a static game and a
separately evaluated, dynamically updated visit-count game.  It also expands
an existing central strategy against every Gray response without a solver.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import independent_engine as engine
from history_game import (Edge, FiniteGame, abalone_game, explicit_history_value,
                          require, saturated_set, score_after, solve_static,
                          static_horizon_value)
from io_utils import guard_output_file, load_json

ROOT = Path(__file__).resolve().parents[1]
HISTORY_NAMES = ("fhi/acj;G", "fhi/bcj;B", "def/bcj;G", "def/acj;B")
HISTORY_TAGS = ("a→b", "hi→de", "b→a")


def tiny_game(with_detour):
    turns = {"s": 0, "a": 1, "b": 0, "r": 1, "T": 1}
    actions = {"s": (Edge("short", "a"),), "a": (Edge("to_b", "b"),),
               "b": (Edge("win", "T"), Edge("cycle", "r")),
               "r": (Edge("return", "s"),), "T": ()}
    if with_detour:
        turns.update({"c": 1, "d": 0, "e": 1, "f": 0})
        actions["s"] += (Edge("detour", "c"),)
        actions.update({"c": (Edge("to_d", "d"),), "d": (Edge("to_e", "e"),),
                        "e": (Edge("to_f", "f"),), "f": (Edge("win", "T"),)})
    return FiniteGame(turns, actions, {"T": 1}).validate()


def boundary_regressions():
    records = []

    def check(name, game, history, k, expected, distance, horizons=range(7)):
        forbidden, _ = saturated_set(game, history, k, allow_terminal_last=True)
        values, distances = solve_static(game, forbidden)
        root = history[-1]
        require((values[root], distances[root]) == (expected, distance), name)
        rows = []
        for h in horizons:
            static = static_horizon_value(game, root, forbidden, h)
            dynamic = explicit_history_value(game, history, k, h)["black_value"]
            predicted = expected if expected and distance <= h else 0
            require(static == dynamic == predicted, name + ": finite-horizon mismatch")
            rows.append({"horizon": h, "static": static, "dynamic": dynamic})
        records.append({"name": name, "root_in_F": root in forbidden,
                        "value": expected, "distance": distance, "horizons": rows})

    no_detour, detour = tiny_game(False), tiny_game(True)
    check("current root in F is playable", no_detour, ("s",), 2, 1, 3)
    check("saturated shortcut removes the win", no_detour, ("a", "b", "r", "s"),
          2, 0, None)
    check("saturated shortcut with a five-ply detour", detour,
          ("a", "b", "r", "s"), 2, 1, 5)
    check("unsaturated previous visits permit the three-ply shortcut", detour,
          ("a", "b", "r", "s"), 3, 1, 3)
    check("same F with k equal to three", detour,
          ("a", "b", "r", "s") * 2, 3, 1, 5)
    check("original terminal at horizon zero", detour, ("T",), 2, 1, 0)
    v, d = solve_static(no_detour, {"T"})
    require((v["s"], d["s"]) == (1, 3), "terminal precedence over entry filter")
    records.append({"name": "original terminal precedes an entry filter",
                    "value": v["s"], "distance": d["s"]})

    cycle = FiniteGame({"x": 0, "y": 1},
                       {"x": (Edge("to_y", "y"),), "y": (Edge("to_x", "x"),)},
                       {}).validate()
    check("static infinite draw and dynamic repeated draw", cycle, ("x",), 3, 0, None)
    delay = FiniteGame({"s": 0, "q": 1, "u": 0, "v": 1, "T": 0},
                      {"s": (Edge("enter", "q"),),
                       "q": (Edge("fast_loss", "T"), Edge("delay", "u")),
                       "u": (Edge("to_v", "v"),),
                       "v": (Edge("end", "T"),), "T": ()}, {"T": 1}).validate()
    check("loser chooses the longest resistance", delay, ("s",), 2, 1, 4)

    immobile = engine.parse("adh/bei;B")
    check("forced pass changes the complete state", abalone_game("pass"),
          (immobile,), 2, -1, 2, range(4))
    check("immediate no-move loss has distance zero", abalone_game("loss"),
          (immobile,), 2, -1, 0, range(2))
    check("immediate no-move draw has no finite distance", abalone_game("draw"),
          (immobile,), 2, 0, None, range(2))

    invalid = [
        ("illegal transition", detour, ("s", "r"), 2),
        ("already repeated history", detour, ("a", "b", "r", "s") * 2, 2),
        ("history continues after terminal", detour, ("b", "T", "s"), 2),
        ("invalid repetition threshold", detour, ("s",), 1),
    ]
    rejected = []
    for name, game, history, k in invalid:
        try:
            saturated_set(game, history, k)
        except ValueError:
            rejected.append(name)
        else:
            raise ValueError("invalid history accepted: " + name)
    return {"scenarios": records, "scenario_count": len(records),
            "invalid_histories_rejected": rejected}


def center_strategy_trace(certificate_path, history):
    """Expand all opposing replies; no WDL/DTM solution is consulted here."""
    certificate = load_json(certificate_path)
    require(certificate.get("format") == "abalone223-center-upper-v1",
            "wrong center certificate format")
    rows = {engine.parse(row["state"]): row for row in certificate["rows"]}
    require(len(rows) == len(certificate["rows"]), "duplicate central root")
    forbidden = set(history)
    edges, leaves = [], []

    def walk(state, depth, seen):
        require(depth < 5, "central strategy exceeds five plies")
        require(state not in seen, "central strategy repeats a future state")
        require(depth == 0 or state not in forbidden, "central strategy re-enters F")
        require(state[0] & engine.CENTER == engine.CENTER, "central strategy loses center")
        choices = engine.moves(state)
        require(choices, "central strategy enters immobility")
        if state[2] == 0:
            ejecting = [a for a in choices if a.ejection]
            if ejecting:
                move = ejecting[0]
                leaves.append({"from": engine.notation(state), "move": move.tag,
                               "to": engine.notation(move.successor), "ply": depth + 1})
                return
            canonical = engine.canonical(state, colors=False)
            require(canonical in rows, "missing center strategy row")
            row = rows[canonical]
            symmetry = next(k for k in range(4)
                            if engine.transform(state, k) == canonical)
            after = engine.parse(row["after_move"])
            choices = tuple(a for a in choices
                            if engine.transform(a.successor, symmetry) == after)
            require(len(choices) == 1, "ambiguous center strategy move")
        for move in choices:
            require(not move.ejection, "Gray ejection refutes the strategy")
            edges.append({"from": engine.notation(state), "move": move.tag,
                          "to": engine.notation(move.successor), "ply": depth + 1})
            walk(move.successor, depth + 1, seen | {state})

    walk(history[-1], 0, set())
    require(edges[0]["move"] == "d→h", "wrong bypass first move")
    require(len(leaves) == 9 and max(x["ply"] for x in leaves) == 5,
            "central bypass branch count or bound mismatch")
    return {"scope": "geometric expansion of every Gray response; no WDL solver",
            "first_move": "d→h", "maximum_ply": 5, "terminal_branches": len(leaves),
            "forbidden_reentries": 0, "future_state_repetitions": 0,
            "edges": edges, "ejection_leaves": leaves}


def run(certificate_path):
    history = tuple(engine.parse(name) for name in HISTORY_NAMES)
    path = []
    for source, tag, target in zip(history, HISTORY_TAGS, history[1:]):
        found = [m for m in engine.moves(source) if m.tag == tag]
        require(len(found) == 1 and not found[0].ejection and
                found[0].successor == target, "incorrect actual Abalone history")
        path.append({"from": engine.notation(source), "move": tag,
                     "to": engine.notation(target)})
    root = history[-1]
    result = {"status": "PASS", "scope": "three concrete histories in each policy; "
              "not an exhaustive enumeration of all accumulated histories",
              "history": list(HISTORY_NAMES), "path": path, "policies": {}}
    pairs = 0
    for policy in ("pass", "loss", "draw"):
        game = abalone_game(policy)
        cache = {}
        cache[frozenset()] = solve_static(game)
        original_values, original_distances = cache[frozenset()]
        require((original_values[root], original_distances[root]) == (1, 3),
                "incorrect original distance")
        fastest = [a.tag for a in game.actions[root]
                   if score_after(game, frozenset(), original_values,
                                  original_distances, a) == (1, 2)]
        require(fastest == ["de→hi"], "original fastest first move is not unique")
        cases = []
        for label, k, hist, expected in (
                ("k2_one_cycle", 2, history, 5),
                ("k3_one_cycle", 3, history, 3),
                ("k3_two_cycles", 3, history * 2, 5)):
            forbidden, visits = saturated_set(game, hist, k)
            if forbidden not in cache:
                cache[forbidden] = solve_static(game, forbidden)
            values, distances = cache[forbidden]
            require((values[root], distances[root]) == (1, expected),
                    "static Abalone history distance mismatch")
            horizon_rows = []
            for horizon in range(6):
                static = static_horizon_value(game, root, forbidden, horizon)
                dynamic = explicit_history_value(game, hist, k, horizon,
                                                 first_actions=(horizon == expected))
                predicted = 1 if horizon >= expected else 0
                require(static == dynamic["black_value"] == predicted,
                        "actual counters disagree with static history game")
                dynamic["static_black_value"] = static
                horizon_rows.append(dynamic)
                pairs += 1
            winning = [a["move"] for a in horizon_rows[expected]["first_actions"]
                       if a["black_value"] == 1]
            require(("d→h" in winning) if expected == 5 else winning == ["de→hi"],
                    "unexpected first action in actual history game")
            cases.append({"case": label, "k": k, "history_length": len(hist),
                          "past_counts": {engine.notation(s): n for s, n in visits.items()},
                          "F": sorted(engine.notation(s) for s in forbidden),
                          "root_in_F": root in forbidden, "black_value": 1,
                          "distance": expected, "horizons_0_to_5": horizon_rows})
        blocked = [a for a in game.actions[root] if a.target in set(history)]
        require(len(blocked) == 1 and blocked[0].tag == "de→hi" and
                blocked[0].target == history[0], "wrong repetition shortcut")
        result["policies"][policy] = {"original_distance": 3,
                                      "original_optimal_first_actions": fastest,
                                      "blocked_first_action": "de→hi", "cases": cases}
    result["explicit_static_horizon_comparisons"] = pairs
    result["center_retaining_bypass"] = center_strategy_trace(certificate_path, history)
    result["boundary_regressions"] = boundary_regressions()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--center-certificate", type=Path,
                        default=ROOT / "certificates/center_upper_certificate.json")
    parser.add_argument("--output", type=Path, default=ROOT / ".recomputed_history.json")
    args = parser.parse_args()
    output = guard_output_file(args.output, inputs=(args.center_certificate,))
    result = run(args.center_certificate)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": "PASS", "history_policy_cases": 9,
                      "static_dynamic_horizon_comparisons":
                          result["explicit_static_horizon_comparisons"],
                      "boundary_scenarios": result["boundary_regressions"]["scenario_count"],
                      "invalid_histories_rejected":
                          len(result["boundary_regressions"]["invalid_histories_rejected"]),
                      "geometric_strategy_leaves":
                          result["center_retaining_bypass"]["terminal_branches"]}))


if __name__ == "__main__":
    main()
