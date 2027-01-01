"""Check the uploaded legal 15-ply history with the review's line engine.

The unchanged maximal-line move engine and its synchronous finite-horizon
solver are reused from review_input/line_engine_review.py.  All six line-engine
solutions are computed before comparing with history_game.solve_static, which
uses the package's ray engine and a heap-based retrograde algorithm.  This
wrapper is new; the independent move engine is not newly written here.

The 14/15-ply calculations below use the fixed draw-on-entry game.  The theorem
in proofs/ACCUMULATED_HISTORY.ko.md transfers their conclusions to the actual
accumulated history; this program does not enumerate all histories.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

from io_utils import ROOT, guard_output_file, load_json

POLICIES = ("pass", "loss", "draw")
EXPECTED_ROOT = "bgh/cej;B"
EXPECTED_F = {"efg/cij;G"}
EXPECTED_DISTANCE_CHANGES = {
    "bgh/cej;B": (11, 15),
    "fgh/cej;G": (10, 14),
    "fgh/cij;B": (9, 13),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_line_engine():
    source = ROOT / "review_input/line_engine_review.py"
    spec = importlib.util.spec_from_file_location("history15_attached_line", source)
    require(spec is not None and spec.loader is not None,
            "cannot load attached maximal-line engine")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module, source


def relative_value(absolute, turn):
    return "D" if absolute == 0 else "W" if absolute == (1 if turn == 0 else -1) else "L"


def validate_history(source, line, graph):
    """Inspect the actual named moves, nonterminal boundaries, and visit counts."""
    require(type(source) is dict, "history input must be an object")
    require(type(source.get("k")) is int and source["k"] == 3,
            "this example requires repetition threshold k=3")
    require(source.get("root") == EXPECTED_ROOT, "wrong claimed current state")
    require(type(source.get("history_plies")) is int and source["history_plies"] == 9,
            "wrong claimed history length")
    rows = source.get("history")
    require(type(rows) is list and len(rows) == 10, "history must contain ten states")
    states = []
    for row in rows:
        require(type(row) is dict and set(row) == {"state", "move"},
                "each history row must have exactly state and move")
        require(type(row["state"]) is str, "non-string history state")
        state = line.parse(row["state"])
        require(state in graph.index and line.name(state) == row["state"],
                "history state is outside the canonical 8400-state domain")
        require(graph.actions[graph.index[state]],
                "history already ended under an immediate no-move policy")
        states.append(state)
    require(line.name(states[-1]) == source["root"] and rows[-1]["move"] is None,
            "wrong current history row")
    counts = Counter()
    edges = []
    for i, state in enumerate(states):
        counts[state] += 1
        require(counts[state] < source["k"], "history already ended by repetition")
        if i == len(states) - 1:
            continue
        tag = rows[i]["move"]
        require(type(tag) is str, "non-string historical move")
        found = [action for action in graph.actions[graph.index[state]] if action.tag == tag]
        require(len(found) == 1, "historical move is not uniquely legal: " + tag)
        action = found[0]
        require(not action.ejection and action.successor == states[i + 1],
                "historical move has a wrong target or ends the game")
        require(action.pushed == "", "unexpected push in the submitted history")
        edges.append({"ply": i + 1, "from": line.name(state), "move": tag,
                      "to": line.name(action.successor), "ejection": action.ejection,
                      "pushed": action.pushed})
    forbidden = frozenset(graph.index[state] for state, n in counts.items()
                          if n == source["k"] - 1)
    names = {line.name(graph.states[i]) for i in forbidden}
    require(names == EXPECTED_F, "incorrect calculated saturated set")
    require(type(source.get("saturated_set")) is list and
            source["saturated_set"] == sorted(names), "incorrect claimed saturated set")
    return states, forbidden, {
        "k": source["k"], "history_plies": len(edges), "current_state": source["root"],
        "current_visit_is_counted": True,
        "past_counts": {line.name(state): n for state, n in sorted(counts.items(),
                                                                  key=lambda item: line.name(item[0]))},
        "saturated_set": sorted(names), "all_states_nonterminal_in_all_policies": True,
        "all_nine_moves_legal": True, "geometric_edges": edges,
    }


def action_outcomes(line, graph, policy, forbidden, values, distances, index):
    """Return every action, applying original terminals before the entry filter."""
    state = graph.states[index]
    actions = graph.actions[index]
    if not actions:
        if policy != "pass":
            return []
        candidates = [("PASS", (state[0], 1 - state[1]), False, "")]
    else:
        candidates = [(a.tag, a.successor, a.ejection, a.pushed) for a in actions]
    result = []
    for tag, target, ejection, pushed in candidates:
        reason = None
        if ejection:
            score, distance = (1 if state[1] == 0 else -1), 0
            reason = "original_ejection"
        else:
            child = graph.index[target]
            if not graph.actions[child] and policy != "pass":
                if policy == "loss":
                    score, distance = (1 if target[1] == 1 else -1), 0
                    reason = "original_no_move_loss"
                else:
                    score, distance = 0, None
                    reason = "original_no_move_draw"
            elif child in forbidden:
                score, distance = 0, None
                reason = "saturated_entry_draw"
            else:
                score, distance = values[child], distances[child]
        result.append({"move": tag, "to": line.name(target), "ejection": ejection,
                       "pushed": pushed, "black_value": score,
                       "successor_relative_value": relative_value(score, target[1]),
                       "remaining_distance_after_move": distance,
                       "total_distance_if_chosen": distance + 1 if distance is not None else None,
                       "terminal_reason": reason})
    return result


def optimal_actions(outcomes, value, distance):
    if value == 0:
        return [row["move"] for row in outcomes if row["black_value"] == 0]
    return [row["move"] for row in outcomes
            if row["black_value"] == value and
            row["remaining_distance_after_move"] == distance - 1]


def action_summary(line, graph, policy, forbidden, values, distances, index):
    """Distinguish preserving a win from obtaining the fastest win."""
    state = graph.states[index]
    mover = 1 if state[1] == 0 else -1
    outcomes = action_outcomes(line, graph, policy, forbidden, values, distances, index)
    optimal = sorted(optimal_actions(outcomes, values[index], distances[index]))
    winning = sorted(row["move"] for row in outcomes if row["black_value"] == mover)
    preserving = sorted(row["move"] for row in outcomes if row["black_value"] == values[index])
    return {
        "black_value": values[index], "relative_value": relative_value(values[index], state[1]),
        "distance": distances[index], "all_action_outcomes": outcomes,
        "all_optimal_actions": optimal, "unique_optimal_action": len(optimal) == 1,
        "current_player_winning_actions": winning,
        "unique_current_player_winning_action": len(winning) == 1,
        "actions_preserving_the_state_value": preserving,
    }


def principal_line(line, graph, policy, forbidden, values, distances, root):
    """Illustrate one line with fastest winner and longest-resisting loser.

    The complete minimax calculation proves the bound; a principal line alone
    would not cover all opponent replies or prove the lower bound.
    """
    index = root
    seen, result = set(), []
    expected_length = distances[root]
    require(values[root] == 1 and expected_length is not None, "root is not a Black win")
    for ply in range(1, expected_length + 1):
        require(index not in seen, "optimal principal line repeats a future state")
        seen.add(index)
        choices = action_outcomes(line, graph, policy, forbidden, values, distances, index)
        tags = optimal_actions(choices, values[index], distances[index])
        require(tags, "principal line has no distance-decreasing optimal action")
        selected = next(row for row in choices if row["move"] == min(tags))
        record = {"ply": ply, "from": line.name(graph.states[index]),
                  "distance": distances[index], **selected, "all_optimal_actions": sorted(tags)}
        result.append(record)
        if selected["terminal_reason"] is not None:
            require(selected["black_value"] == 1 and ply == expected_length,
                    "principal line ends at an incorrect boundary")
            break
        target = graph.index[line.parse(selected["to"])]
        require(distances[target] == distances[index] - 1,
                "principal-line distance does not decrease by one")
        index = target
    require(len(result) == expected_length and result[-1]["terminal_reason"] is not None,
            "principal line did not reach an actual winning boundary")
    return result


def finite_horizon_roots(graph, policy, forbidden, root, values, distances, maximum=15):
    """Direct synchronous minimax, independent of the supplied static evaluator."""
    adjacency = graph.adjacency(policy, forbidden=forbidden)
    terminal = {-1: 1, -2: -1, -3: 0}
    scores = [(1 if state[1] else -1) if not actions and policy == "loss" else 0
              for state, actions in zip(graph.states, graph.actions)]
    rows = []
    for horizon in range(maximum + 1):
        # Check the whole horizon layer, not merely the requested current state.
        for i, (score, value, distance) in enumerate(zip(scores, values, distances)):
            predicted = value if value and distance <= horizon else 0
            require(score == predicted, "finite-horizon layer differs from exact DTM: " + str(i))
        rows.append({"horizon": horizon, "black_value": scores[root],
                     "relative_value": relative_value(scores[root], graph.states[root][1])})
        if horizon == maximum:
            break
        next_scores = []
        for i, (state, edges) in enumerate(zip(graph.states, adjacency)):
            if not graph.actions[i] and policy != "pass":
                next_scores.append(scores[i])
                continue
            require(edges, "nonterminal has no permitted edge")
            candidates = [terminal[child] if child < 0 else scores[child] for child in edges]
            next_scores.append((max if state[1] == 0 else min)(candidates))
        scores = next_scores
    require(rows[14]["relative_value"] == "D" and rows[15]["relative_value"] == "W",
            "14/15-ply threshold mismatch")
    return rows


def run(history_path):
    source = load_json(history_path)
    line, engine_path = load_line_engine()
    graph = line.Graph()
    require(len(graph.states) == len(graph.index) == 8400, "line-engine state coverage")
    require(sum(map(len, graph.actions)) == 55736, "line-engine action count")
    history, forbidden, history_report = validate_history(source, line, graph)
    root = graph.index[history[-1]]

    # Construct all independent solutions before loading or solving the ray graph.
    solutions = {}
    for policy in POLICIES:
        solutions[(policy, "original")] = graph.solve(policy)
        solutions[(policy, "history")] = graph.solve(policy, forbidden=forbidden)

    import independent_engine as ray
    from history_game import abalone_game, saturated_set, solve_static

    ray_states = {line.name(state): ray.parse(line.name(state)) for state in graph.states}
    require(set(ray_states.values()) == set(ray.all_states()), "line/ray state-domain mismatch")
    ray_history = tuple(ray_states[line.name(state)] for state in history)
    for edge in history_report["geometric_edges"]:
        candidates = [move for move in ray.moves(ray_states[edge["from"]])
                      if move.tag == edge["move"]]
        require(len(candidates) == 1, "ray engine does not recognize historical action")
        move = candidates[0]
        require((ray.notation(move.successor), move.ejection, ray.letters(move.pushed)) ==
                (edge["to"], edge["ejection"], edge["pushed"]),
                "independent engines disagree about a historical action")

    require(type(source.get("policies")) is dict and set(source["policies"]) == set(POLICIES),
            "claimed policies are incomplete")
    require(type(source.get("original_distance")) is int and source["original_distance"] == 11,
            "wrong original-distance claim")
    require(type(source.get("history_distance")) is int and source["history_distance"] == 15,
            "wrong history-distance claim")
    require(type(source.get("relative_value")) is int and source["relative_value"] == 1,
            "wrong relative-value claim")
    report = {
        "status": "PASS",
        "scope": "One legal k=3 history and its single fixed saturated set; not the maximum over all histories.",
        "implementation_provenance": "Reuses the unchanged maximal-line engine supplied in the second review; this wrapper adds independent history checks.",
        "independent_algorithm": "Maximal-line rules plus fixed-Black synchronous finite-horizon minimax.",
        "comparison_algorithm": "Package ray rules plus heap-based static retrograde and Bellman validation.",
        "source_sha256": hashlib.sha256(Path(history_path).read_bytes()).hexdigest(),
        "line_engine_sha256": hashlib.sha256(engine_path.read_bytes()).hexdigest(),
        "active_states": len(graph.states), "geometric_actions": sum(map(len, graph.actions)),
        "history": history_report, "policies": {},
    }
    for policy in POLICIES:
        game = abalone_game(policy)
        ray_forbidden, ray_counts = saturated_set(game, ray_history, source["k"])
        require({ray.notation(s) for s in ray_forbidden} == EXPECTED_F,
                "engines disagree about the saturated set")
        require({ray.notation(s): n for s, n in ray_counts.items()} == history_report["past_counts"],
                "engines disagree about accumulated visit counts")
        base_values, base_distances, base_horizons = solutions[(policy, "original")]
        values, distances, horizons = solutions[(policy, "history")]
        require((base_values[root], base_distances[root]) == (1, 11), "wrong original root value/distance")
        require((values[root], distances[root]) == (1, 15), "wrong history root value/distance")
        comparisons = {}
        for label, boundary in (("original", frozenset()), ("history", ray_forbidden)):
            line_values, line_distances, _ = solutions[(policy, label)]
            ray_values, ray_distances = solve_static(game, boundary)
            for i, state in enumerate(graph.states):
                counterpart = ray_states[line.name(state)]
                require((line_values[i], line_distances[i]) ==
                        (ray_values[counterpart], ray_distances[counterpart]),
                        "line/ray static mismatch: " + policy + " " + label + " " + line.name(state))
            comparisons[label] = {"states_compared": 8400, "value_mismatches": 0,
                                  "distance_mismatches": 0}
        require(values == base_values, "this fixed set unexpectedly changes a winner")
        changes = {line.name(state): (base_distances[i], distances[i])
                   for i, state in enumerate(graph.states) if base_distances[i] != distances[i]}
        require(changes == EXPECTED_DISTANCE_CHANGES, "unexpected distance-change support")
        maximum = max(distance for distance in distances if distance is not None)
        maximum_states = sorted(line.name(state) for i, state in enumerate(graph.states)
                                if distances[i] == maximum)
        require(maximum == 15 and maximum_states == [EXPECTED_ROOT],
                "unexpected maximum for this fixed saturated set")
        claim = source["policies"][policy]
        require(type(claim) is dict and claim.get("value") == "W" and
                type(claim.get("distance")) is int and claim["distance"] == 15 and
                type(claim.get("global_max_distance_for_this_F")) is int and
                claim["global_max_distance_for_this_F"] == maximum,
                "input policy claim differs from independent calculation")
        original_actions = action_outcomes(line, graph, policy, frozenset(),
                                           base_values, base_distances, root)
        revised_actions = action_outcomes(line, graph, policy, forbidden, values, distances, root)
        old_opt = sorted(optimal_actions(original_actions, base_values[root], base_distances[root]))
        new_opt = sorted(optimal_actions(revised_actions, values[root], distances[root]))
        require(old_opt == new_opt == ["b→f"], "unexpected optimal first move")
        old_wins = sorted(row["move"] for row in original_actions if row["black_value"] == 1)
        new_wins = sorted(row["move"] for row in revised_actions if row["black_value"] == 1)
        require(old_wins == new_wins == ["b→f"], "root winning action is not unique")
        changed_action_rows = []
        for name in EXPECTED_DISTANCE_CHANGES:
            index = graph.index[line.parse(name)]
            before = action_summary(line, graph, policy, frozenset(), base_values, base_distances, index)
            after = action_summary(line, graph, policy, forbidden, values, distances, index)
            if name == "bgh/cej;B":
                require(before["current_player_winning_actions"] ==
                        after["current_player_winning_actions"] == ["b→f"],
                        "wrong root win-preserving action set")
            elif name == "fgh/cej;G":
                require(before["all_optimal_actions"] == after["all_optimal_actions"] == ["e→i"] and
                        before["current_player_winning_actions"] ==
                        after["current_player_winning_actions"] == [] and
                        len(before["actions_preserving_the_state_value"]) ==
                        len(after["actions_preserving_the_state_value"]) == 6,
                        "wrong Gray longest-resistance or losing-action set")
            else:
                require(before["current_player_winning_actions"] == ["h→d", "h→e"] and
                        before["all_optimal_actions"] == ["h→e"] and
                        after["current_player_winning_actions"] ==
                        after["all_optimal_actions"] == ["h→d"],
                        "wrong shortcut/detour winning-action sets")
            changed_action_rows.append({"state": name, "turn": name[-1],
                                        "original": before, "fixed_F": after})
        original_line = principal_line(line, graph, policy, frozenset(),
                                       base_values, base_distances, root)
        revised_line = principal_line(line, graph, policy, forbidden, values, distances, root)
        require(original_line[2]["move"] == "h→e" and original_line[2]["to"] in EXPECTED_F and
                revised_line[2]["move"] == "h→d", "wrong shortcut/detour identification")
        layers = finite_horizon_roots(graph, policy, forbidden, root, values, distances)
        counts = Counter(relative_value(value, state[1]) for state, value in zip(graph.states, values))
        report["policies"][policy] = {
            "relative_value": "W", "original_distance": 11, "history_distance": 15,
            "static_solver_comparisons": comparisons,
            "fixed_F_value_counts": dict(sorted(counts.items())),
            "value_change_states": 0,
            "distance_change_states": [{"state": name, "original_distance": pair[0],
                                        "history_distance": pair[1]}
                                       for name, pair in sorted(changes.items())],
            "maximum_distance_for_this_fixed_F": maximum,
            "maximum_states_for_this_fixed_F": maximum_states,
            "original_optimal_first_actions": old_opt, "history_optimal_first_actions": new_opt,
            "original_winning_first_actions": old_wins, "history_winning_first_actions": new_wins,
            "original_first_action_outcomes": original_actions,
            "history_first_action_outcomes": revised_actions,
            "changed_states_all_action_comparisons": changed_action_rows,
            "fixed_F_root_horizons_0_to_15": layers,
            "fixed_F_horizon_state_checks": 8400 * len(layers),
            "original_horizon_counts": base_horizons, "fixed_F_horizon_counts": horizons,
            "principal_line_warning": "Illustrations only; full statewise minimax provides the universal strategy bounds.",
            "original_optimal_principal_line": original_line,
            "history_optimal_principal_line": revised_line,
        }
    report["total_statewise_solver_comparisons"] = 3 * 2 * 8400
    report["total_fixed_F_horizon_state_checks"] = 3 * 16 * 8400
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, default=ROOT / "provenance/legal_15ply_history.json")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = guard_output_file(args.output, inputs=(args.history,))
    report = run(args.history)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": "PASS", "history_plies": 9, "k": 3,
                      "root": EXPECTED_ROOT, "original_distance": 11, "history_distance": 15,
                      "policies": list(POLICIES),
                      "statewise_solver_comparisons": report["total_statewise_solver_comparisons"],
                      "fixed_F_maximum_distance": 15, "fixed_F_maximum_state_count": 1,
                      "distance_change_state_count_per_policy": 3},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
