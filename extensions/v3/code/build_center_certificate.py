"""Construct small, local central-control certificates without solving the game.

Discovery uses only the 560 states with Black occupying e,f. The resulting
upper certificate has 15 representative strategy rows. Lower certificates
are bounded-horizon safety strategies in the unrestricted game. The separate
verifier does not run either discovery algorithm or any global solver.
"""
from __future__ import annotations

from functools import lru_cache
from pathlib import Path
import json
import argparse
from io_utils import guard_output_directory

import independent_engine as e

ROOT = Path(__file__).resolve().parent
NAMES = ("I", "L", "H", "R")


def center_ranks():
    states = [s for s in e.all_states() if s[0] & e.CENTER == e.CENTER]
    rank, chosen = {}, {}
    for _ in range(10):
        additions = {}
        for state in states:
            if state in rank:
                continue
            moves = e.moves(state)
            if state[2] == 0:
                candidates = [m for m in moves if m.ejection or
                              (m.successor[0] & e.CENTER == e.CENTER and m.successor in rank)]
                if candidates:
                    move = min(candidates, key=lambda m: (
                        0 if m.ejection else rank[m.successor], m.tag))
                    additions[state] = 1 + (0 if move.ejection else rank[move.successor])
                    chosen[state] = move
            elif moves and all(not m.ejection and m.successor in rank for m in moves):
                additions[state] = 1 + max(rank[m.successor] for m in moves)
        if not additions:
            break
        rank.update(additions)
    e.require(sum(s[2] == 0 for s in rank) == 280, "all center-owner turns covered")
    e.require(sum(s[2] == 1 for s in rank) == 260, "all safe opponent turns covered")
    return rank, chosen


def upper_certificate():
    rank, choice = center_ranks()
    representatives = sorted({e.canonical(s, colors=False) for s in rank
                              if s[2] == 0 and rank[s] > 1},
                             key=lambda s: (rank[s], e.notation(s)))
    ids = {s: f"C{i:02d}" for i, s in enumerate(representatives, 1)}
    rows = []
    for state in representatives:
        own_move = choice[state]
        replies = []
        for move in e.moves(own_move.successor):
            target = move.successor
            immediate = [m for m in e.moves(target) if m.ejection]
            result = {"move": move.tag, "state": e.notation(target)}
            if immediate:
                witness = min(immediate, key=lambda m: m.tag)
                result.update(kind="ejection", witness=witness.tag,
                              pushed=e.letters(witness.pushed))
            else:
                representative = e.canonical(target, colors=False)
                symmetry = next(k for k in range(4) if e.transform(target, k) == representative)
                result.update(kind="reference", reference=ids[representative],
                              symmetry=NAMES[symmetry])
            replies.append(result)
        rows.append({"id": ids[state], "state": e.notation(state), "bound": rank[state],
                     "move": own_move.tag, "after_move": e.notation(own_move.successor),
                     "replies": replies})
    return {"format": "abalone223-center-upper-v1", "owner": "B",
            "rows": rows}


@lru_cache(maxsize=None)
def avoids_black_victory(state, horizon):
    if horizon <= 0:
        return True
    moves = e.moves(state)
    # The certificates below never depend on a forced pass. Retaining this
    # rule makes the bounded discovery definition complete for other inputs.
    if not moves:
        return avoids_black_victory((state[0], state[1], 1 - state[2]), horizon - 1)
    if state[2] == 0:
        return all(not m.ejection and avoids_black_victory(m.successor, horizon - 1)
                   for m in moves)
    return any(m.ejection or avoids_black_victory(m.successor, horizon - 1)
               for m in moves)


@lru_cache(maxsize=None)
def safety_cost(state, horizon):
    if horizon <= 1:
        return 0
    moves = e.moves(state)
    e.require(bool(moves), "no pass is needed in this safety certificate")
    if state[2] == 0:
        return 1 + sum(safety_cost(m.successor, horizon - 1) for m in moves)
    return 1 + min(0 if m.ejection else safety_cost(m.successor, horizon - 1)
                   for m in moves if m.ejection or avoids_black_victory(m.successor, horizon - 1))


def lower_certificate(root_text: str, horizon: int):
    root = e.parse(root_text)
    e.require(root[2] == 0 and horizon in (3, 5), "supported proof dimensions")
    e.require(avoids_black_victory(root, horizon), "desired safety property")
    rows = {}

    def build(state, remaining):
        key = f"{e.notation(state)}@{remaining}"
        if key in rows:
            return key
        e.require(remaining >= 1 and remaining % 2 == 1 and state[2] == 0,
                  "odd horizon, Black to move")
        if remaining == 1:
            e.require(not any(m.ejection for m in e.moves(state)), "leaf has no black ejection")
            rows[key] = {"id": key, "state": e.notation(state), "horizon": 1,
                         "kind": "no_immediate_ejection"}
            return key
        responses = []
        for black in e.moves(state):
            e.require(not black.ejection, "no immediate black ejection")
            candidates = [m for m in e.moves(black.successor) if m.ejection or
                          avoids_black_victory(m.successor, remaining - 2)]
            e.require(bool(candidates), "a legal Gray safety response exists")
            gray = min(candidates, key=lambda m: (
                0 if m.ejection else safety_cost(m.successor, remaining - 2), m.tag))
            response = {"black_move": black.tag, "after_black": e.notation(black.successor),
                        "gray_move": gray.tag, "after_gray": e.notation(gray.successor)}
            if gray.ejection:
                response.update(kind="gray_ejection", pushed=e.letters(gray.pushed))
            else:
                response.update(kind="reference", reference=build(gray.successor, remaining - 2))
            responses.append(response)
        rows[key] = {"id": key, "state": e.notation(state), "horizon": remaining,
                     "kind": "responses", "responses": responses}
        return key

    root_id = build(root, horizon)
    return {"format": "abalone223-black-delay-v1", "root": root_id,
            "rows": sorted(rows.values(), key=lambda row: (-row["horizon"], row["state"]))}


def upper_markdown(certificate):
    lines = ["# 중앙 유지 15개 전략표", "", "각 행에서 흑은 중앙 e,f를 점유한다. "
             "표의 수는 그 두 칸을 유지한다. 회색 응수 열은 모든 합법 수를 열거한다. "
             "`X⇒y`는 흑 집단 X가 회색 구슬 y를 실제로 퇴장시키는 다음 수다. "
             "C번호는 해당 대표로 대칭 변환한 뒤 그 행의 전략을 실행한다는 뜻이다.", "",
             "대칭은 I=항등, L=좌우 반사, H=위아래 반사, R=180도 회전이다. "
             "정확한 거리표를 전제로 하지 않으며, bound는 이 제한 전략의 종료 상한이다.", "",
             "| ID | 시작 국면 | 상한 | 흑의 선택 | 회색 차례 국면 | 모든 회색 응수 → 다음 흑의 증거 |",
             "|---|---|---:|---|---|---|"]
    for row in certificate["rows"]:
        answers = []
        for reply in row["replies"]:
            if reply["kind"] == "ejection":
                evidence = reply["witness"].split("→")[0] + "⇒" + reply["pushed"]
            else:
                evidence = reply["reference"] + "(" + reply["symmetry"] + ")"
            answers.append(reply["move"] + ": " + evidence)
        lines.append(f"| {row['id']} | `{row['state']}` | {row['bound']} | {row['move']} | "
                     f"`{row['after_move']}` | " + "; ".join(answers) + " |")
    lines.extend(["", "각 참조의 상한은 현재 행보다 최소 2 ply 작다. "
                  "즉시 퇴장 증거는 다음 흑 차례의 1 ply 승리다. "
                  "따라서 현재 흑 수 1 + 회색 응수 1 + 후속 상한으로 모든 행을 검토할 수 있다.", ""])
    return "\n".join(lines)


def lower_markdown(certificates):
    lines = ["# 중앙 상한의 최선성: 전역 거리표 없이 검토하는 지연 전략", "",
             "아래는 흑 승리를 일정 수순 안에 강제할 수 없다는 증명서다. "
             "흑의 합법 수를 모두 열거하고 각 수에 대해 회색이 선택할 수 있는 한 응수를 제시한다. "
             "회색이 즉시 흑 구슬을 퇴장시키면 흑 승리를 저지한 것이므로 성공 경계로 센다. "
             "나머지 잎에서는 흑의 즉시 퇴장 수가 전혀 없다. 흑의 수를 중앙 유지 수로 제한하지 않는다.", ""]
    for certificate in certificates:
        root = next(row for row in certificate["rows"] if row["id"] == certificate["root"])
        lines.extend([f"## `{root['state']}`: {root['horizon']} ply 내 흑 강제 승리 불가", ""])
        nonleaves = [row for row in certificate["rows"] if row["kind"] == "responses"]
        for row in nonleaves:
            lines.extend([f"### `{row['state']}`, 남은 수순 {row['horizon']}", "",
                          "| 흑의 모든 합법 수 | 회색의 선택 응수 | 응수 후 국면 | 확인할 경계 |",
                          "|---|---|---|---|"])
            for response in row["responses"]:
                if response["kind"] == "gray_ejection":
                    evidence = "회색이 흑 " + response["pushed"] + " 퇴장"
                elif row["horizon"] == 3:
                    evidence = "흑의 즉시 퇴장 수 없음"
                else:
                    evidence = "이 국면의 아래 3-ply 표"
                lines.append(f"| {response['black_move']} | {response['gray_move']} | "
                             f"`{response['after_gray']}` | {evidence} |")
            lines.append("")
    lines.extend(["## 3/4, 5/6, 7/8 상한을 달성하는 예", "",
                  "- `aef/bch;B`에는 즉시 퇴장 수가 없으므로 1 ply 승리는 불가능하고, "
                  "중앙 유지 표 C01은 3 ply 승리를 보인다. "
                  "`aef/bdj;G`에서 회색 `d→h`는 C03의 3-ply 하한 상태로 간다.",
                  "- `bef/aci;B`의 표는 3 ply 내 흑 승리를 저지한다. 흑의 승리는 홀수 번째 ply에서만 "
                  "일어나므로 4 ply 내에도 강제할 수 없다. C06은 5 ply 상한을 준다. "
                  "`bef/ach;G`의 회색 `h→i`는 이 5-ply 상태로 간다.",
                  "- `efg/abj;B`의 표는 5 ply 내 흑 승리를 저지하므로 6 ply 내에도 불가능하다. "
                  "R로 변환하면 C15이며 7 ply 상한을 갖는다. `def/abh;G`의 "
                  "회색 `ab→bc`는 그 7-ply 상태의 L 대칭 사본으로 간다.", ""])
    return "\n".join(lines)


def main():
    global ROOT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT.parent / "recomputed_center")
    args = parser.parse_args()
    ROOT = guard_output_directory(args.output)
    ROOT.mkdir(parents=True, exist_ok=True)
    upper = upper_certificate()
    lower5 = lower_certificate("bef/aci;B", 3)
    lower7 = lower_certificate("efg/abj;B", 5)
    for filename, data in (("center_upper_certificate.json", upper),
                           ("center_lower_5_certificate.json", lower5),
                           ("center_lower_7_certificate.json", lower7)):
        (ROOT / filename).write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    (ROOT / "CENTER_STRATEGY_TABLE.ko.md").write_text(upper_markdown(upper))
    (ROOT / "CENTER_SHARPNESS_TABLE.ko.md").write_text(lower_markdown((lower5, lower7)))
    print(json.dumps({"upper_rows": len(upper["rows"]),
                      "upper_replies": sum(len(row["replies"]) for row in upper["rows"]),
                      "lower5_rows": len(lower5["rows"]), "lower7_rows": len(lower7["rows"])}, indent=2))


if __name__ == "__main__":
    main()
