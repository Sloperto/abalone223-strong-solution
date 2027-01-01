"""Small scope checks for the horizon/repetition notes.

The two finite graphs are explicit abstract examples, not Abalone positions.
If --engine is supplied, also replay the Abalone forced-pass example with the
provided review engine. This does not supply an independent Abalone rule engine.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
from functools import lru_cache
from pathlib import Path
from io_utils import guard_output_file


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def game(detour: bool) -> tuple[dict, dict]:
    turns = {"s": "P", "a": "Q", "b": "P", "r": "Q"}
    edges = {"s": ("a",), "a": ("b",), "b": ("TP", "r"), "r": ("s",)}
    if detour:
        turns.update({"c": "Q", "d": "P", "e": "Q", "f": "P"})
        edges.update({"s": ("a", "c"), "c": ("d",), "d": ("e",),
                      "e": ("f",), "f": ("TP",)})
    return turns, edges


def evaluate(turns: dict, edges: dict, history: tuple[str, ...],
             k: int | None, horizon: int) -> tuple[int, int | None]:
    """+1 = P wins, 0 = draw, -1 = Q wins; distance counts future moves."""
    nodes = tuple(sorted(turns))
    index = {x: i for i, x in enumerate(nodes)}
    for a, b in zip(history, history[1:]):
        require(b in edges[a], f"illegal abstract history edge {a}->{b}")
    initial_counts = tuple(history.count(x) for x in nodes)
    if k is not None:
        require(k >= 2 and max(initial_counts) < k, "history already terminated")

    @lru_cache(None)
    def visit(s: str, counts: tuple[int, ...], remaining: int):
        # Original terminal results precede artificial draw conditions.
        if s == "TP":
            return 1, 0
        if (k is not None and counts[index[s]] >= k) or remaining == 0:
            return 0, None
        children = []
        for t in edges[s]:
            new_counts = list(counts)
            if t != "TP":
                new_counts[index[t]] += 1
            children.append(visit(t, tuple(new_counts), remaining - 1))
        value = (max if turns[s] == "P" else min)(v for v, _ in children)
        if value == 0:
            return 0, None
        distances = [d for v, d in children if v == value]
        winner_to_play = (turns[s] == "P") == (value == 1)
        return value, 1 + (min if winner_to_play else max)(distances)

    return visit(history[-1], initial_counts, horizon)


def run(engine_path: Path | None) -> dict:
    result = {"scope": "Abstract exact examples plus an optional supplied-engine replay",
              "abstract_examples": []}
    for detour in (False, True):
        turns, edges = game(detour)
        fresh = evaluate(turns, edges, ("s",), 2, 20)
        inherited = evaluate(turns, edges, ("a", "b", "r", "s"), 2, 20)
        # The explicit graph has a 3-ply forcing path and no shorter winning path.
        original_at_2 = evaluate(turns, edges, ("s",), None, 2)
        original_at_3 = evaluate(turns, edges, ("s",), None, 3)
        require(original_at_2 == (0, None), "unexpected victory before 3 ply")
        require(original_at_3 == (1, 3) and fresh == (1, 3), "fresh distance mismatch")
        require(inherited == ((1, 5) if detour else (0, None)), "scope counterexample failed")
        result["abstract_examples"].append({
            "name": "same winner but distance increases" if detour else "win becomes draw",
            "turns": turns, "edges": edges, "original_distance": 3,
            "fresh_k2": {"winner_value_P": fresh[0], "distance": fresh[1]},
            "history": ["a", "b", "r", "s"],
            "inherited_k2": {"winner_value_P": inherited[0], "distance": inherited[1]},
        })
    if engine_path is not None:
        spec = importlib.util.spec_from_file_location("provided_review_engine", engine_path)
        require(spec is not None and spec.loader is not None, "cannot load supplied engine")
        engine = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(engine)
        s = engine.parse("adh/bei;B")
        t = (s[0], s[1], 1 - s[2])
        require(not engine.legal(s), "expected no geometric move")
        ejections = [{"move": tag, "pushed": action["pushed"],
                      "after": engine.text(action["state"])}
                     for tag, action in engine.legal(t).items() if action["ejection"]]
        require(bool(ejections), "expected ejection after pass")
        require(s[:2] == t[:2] and s != t, "pass repetition-key check")
        result["abalone_board_only_repetition"] = {
            "engine_reused": str(engine_path), "initial": engine.text(s),
            "geometric_move_count": 0, "after_forced_pass": engine.text(t),
            "available_ejections": ejections, "original_value": "L",
            "original_distance": 2,
            "placement_only_k2_value": "D",
            "reason": "The first forced pass repeats both placements but changes the turn.",
        }
    result["all_checks_passed"] = True
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--engine", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output = guard_output_file(args.output, inputs=(args.engine,))
    report = run(args.engine)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(report, ensure_ascii=False, indent=2))
