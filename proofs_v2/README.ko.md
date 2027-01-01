# proofs_v2 입구: 사람이 따라가는 강한 해결과 최대 12

> **상태.** 2026-11-29. 2026-11-30에 5절을 라이브러리 편입에 맞춰 고쳤다. 이 문서는 `proofs_v2/`의 여섯 장과 여덟 Lean 모듈을 한 흐름으로 묶는 안내다. 새 정리도 새 Lean 코드도 없다.
> - 수치는 각 장, 각 검사기의 README와 `records/EXECUTIONS.json`에서 옮겼다. 이 문서와 장이 다르면 장이 맞다.
> - `proofs/`(v1, v1.1)는 그대로 있다. 이 판은 그것을 고치거나 대체한다고 선언하지 않는다.

## 1. 한눈에

**결론.**

- 2×2×3 Abalone의 살아 있는 8,400국면은 W 4,880, D 1,820, L 1,700 가운데 정확히 하나다. W는 둘 차례인 쪽의 유한 승리, L은 상대의 유한 승리, D는 두 쪽 모두 지지 않는 무승부다. 장은 D를 Z라고 적는다([S와 강한 해결](S_STRONG_SOLUTION.ko.md) 9절, Lean `StrongHuman.strong_solution`, `exclusive`, `counts`).
- 표준 시작 `cgj/adh`는 어느 쪽 차례든 무승부다(같은 장 9.3절, `StrongHuman.start_draw`).
- 최대 종료 거리는 정확히 12다. 이길 수 있는 쪽은 언제나 12 ply 안에 이길 수 있고, 12보다 작은 수로는 안 된다([거리 12의 상한](DISTANCE_UPPER.ko.md) 9절, `UpperHuman.maximum_twelve`).

**성격.**

- 같은 결론은 이미 `proofs/`의 v1과 [v1.1](../proofs/GEOMETRIC_SOLUTION_V1_1.md), 그리고 기존 Lean 라이브러리([formal/README](../formal/README.ko.md))에 있다. 이 판은 그 증명을 사람이 손으로 따라갈 수 있는 기하 증명으로 다시 쓴 것이다. 흑의 수는 규칙 표가 정하고, 독자는 표의 줄과 적힌 예외를 밀어내기 표로 확인한다.
- 장마다 Lean 4 대응이 있다. Lean은 이기거나 지키는 쪽의 수를 탐색하지 않는다. 장의 규칙이나 표가 적은 한 수를 실제 합법 수 가운데서 찾고, 상대의 수는 실제 합법 수를 모두 본다. 끝의 닫힘(즉시 퇴장, 두 중앙, 한 수의 안전 진입)만 실제 수 목록에서 읽는다(4.3절).
- 옛 증명의 단계 표, 거리 표, 탐색, R 출발의 표에는 기대지 않는다. 무엇이 사라졌고 무엇이 남았는지는 4절에 적는다.
- 현재 상태와 실행 기록의 요약은 [START_HERE](../START_HERE.ko.md)에 있다.

## 2. 읽는 순서와 의존성

### 2.1 전제 0: 규칙과 중앙 승리

여섯 장은 다음을 기존 문서에서 가져다 쓴다. 다시 증명하지 않는다.

- 게임 규칙과 보드의 기하: [v1.1](../proofs/GEOMETRIC_SOLUTION_V1_1.md) 1–2절. 밀어내기 표(열네 쌍)는 [R의 기초와 일곱 문](R_BRACE_AND_GATES.ko.md) 1절에 다시 싣는다.
- 중앙 승리: v1.1 3절. 두 중앙 e, f를 가진 쪽이 둘 차례이면 셋째 구슬에 따라 3, 5, 7 ply 안에 이긴다. 상대가 둘 차례이고 그 상대에게 즉시 퇴장(W0)이 없으면 4, 6, 8 ply 안에 이긴다. 상대에게 즉시 퇴장이 있으면 상대가 이긴다.
  - 남는 유한 확인은 다섯 전술의 22응수([부록](../proofs/GEOMETRIC_SOLUTION_APPENDIX.md) A1)와 안전 끝칸 준비의 9응수(A2), 합쳐 31응수다.
- Lean에서는 `Rules`(규칙), `ImmediateWin`(즉시 퇴장), `CenterWin`(중앙 승리)이다. 기존 라이브러리의 모듈이고 이 판에서 바꾸지 않았다.

### 2.2 핵심 사슬: 강한 해결과 최대 12

다섯 장, Lean 여섯 모듈이다. 이 순서로 읽는다.

1. [R의 기초와 일곱 문](R_BRACE_AND_GATES.ko.md) (`RBaseGates`). 지키는 쪽이 지지 않는 닫힘(기초, 문)을 만든다.
2. [빈 중앙과 한 중앙의 방어](EB_DEFENSE.ko.md) (`EBDefense`). 부류 E와 B.
3. [S와 강한 해결](S_STRONG_SOLUTION.ko.md) (`SDefense`, `StrongHuman`). 부류 S와 다섯 부류의 조립.
4. [거리 12의 하한](DISTANCE_LOWER.ko.md) (`LowerHuman`). 세 뿌리에서 11 ply 안에는 이길 수 없다. 1번만 쓰므로 1번 뒤 어디서 읽어도 된다.
5. [거리 12의 상한](DISTANCE_UPPER.ko.md) (`UpperHuman`). W는 11, L은 12 ply 안이고, 4번과 묶어 최대 12다.

### 2.3 별도 가지: R 출발의 첫 수

[R 출발의 첫 수](R_START_ENTRIES.ko.md) (`RStartCentral`, `RStartOuter`)는 R 출발 전체에서 흑의 첫 수가 W1의 도착, 기초, 높이 3 이하의 문 가운데 하나에 든다는 독립된 결과다(정리 S, 따름정리 R). R 출발은 측정으로 1,784국면이다. 핵심 사슬의 결론은 이 결과를 쓰지 않는다. 다만 두 가지를 구별해야 한다.

- **사람 읽기.** 핵심 사슬의 두 장이 이 장의 표와 기하를 빌려 읽는다. R 출발이라는 개념과 R의 정의는 쓰지 않는다.
  - `EB_DEFENSE`는 5.2절의 EE 기하(E1–E3), 규칙 표 5.2.3, 확인 5.2.4만 쓴다(그 장 0절).
  - `S_STRONG_SOLUTION`은 1.4절의 e-틀과 3.2절의 SP 표(W0 배제표, 규칙표, 꼴별 확인표), "R 밖" 22배치를 쓴다(그 장 0절). 22배치에서는 흑의 각 수 뒤 회색에게 무엇이 있는지만 읽는다(2.3절). 본문은 그 밖에 3.3절의 보조정리(표의 수가 합법이라는 확인)와 1.2절의 도착 확인 방식도 부른다(2.2절, 9.3절).
  - 그래서 핵심 사슬만 읽는 독자도 이 장의 1.2절, 1.4절, 3.2절, 3.3절, 5.2절은 읽어야 한다.
- **Lean.** 핵심 사슬의 여섯 모듈은 `RStartCentral`, `RStartOuter`를 import하지 않는다(직접으로도, 거쳐서도).
  - 두 규칙은 핵심 모듈 안에 다시 적혀 있다. 검사기가 소스를 대조한다. `EBDefense`의 EE 규칙은 `RStartOuter.eeRule`과 두 줄만, `SDefense`의 SP 규칙은 `RStartCentral.spRule`과 bej 한 줄만 다르다.
  - 파일 `RSource`는 `RBaseGates`를 거쳐 들어온다. 핵심 모듈이 `RSource`에서 쓰는 것은 실제 합법 수의 목록 `targets`와 그 성질 `mem_targets_iff`다. R 출발의 정의 `RSource.Source`, `admitted`, `protectedSource`는 쓰지 않는다. 검사기가 이것을 확인하는 깊이는 세 가지다(5.1절).
    - `eb_defense`, `s_strong`, `upper_human`은 정리가 닿는 `RSource` 상수가 이 둘과 Lean의 보조 선언 셋뿐임을 확인한다.
    - `lower_human`은 R 출발의 상수 셋에 닿지 않음을 확인한다.
    - `r_brace_gates`는 모듈 수준만 본다.

### 2.4 도식

화살표는 "위의 것을 아래가 쓴다"는 뜻이다. 거꾸로 가는 화살표는 없다. 가장 가까운 의존만 그렸다(뒤의 장은 앞의 장 전부를 쓸 수 있다).

사람 읽기. 실선은 결과를 쓰는 것, 점선은 표와 기하만 빌려 읽는 것이다.

```text
[0] rules, ejection table, centre win (v1.1 sections 1-3, appendix A1-A2)
     |
     v
R_BRACE_AND_GATES ----------+----------------------+
     |                      |                      |
     |                      v                      v
     |               R_START_ENTRIES         DISTANCE_LOWER
     |                 :         :                 |
     v                 :         :                 |
EB_DEFENSE <. . . . . .:         :                 |
     |        (5.2 EE)           :                 |
     v                           :                 |
S_STRONG_SOLUTION <. . . . . . . :                 |
     |        (1.2, 1.4, 3.2-3.3 SP)               |
     v                                             |
DISTANCE_UPPER <-----------------------------------+
```

Lean 모듈의 import. `RStartOuter`에서 나가는 화살표는 없다.

```text
Rules, ImmediateWin, CenterWin, RSource (move lists), AbstractGame
     |
     v
RBaseGates ---------+----------------------+
     |              |                      |
     v              v                      v
EBDefense      RStartCentral          LowerHuman
     |              |                      |
     v              v                      |
SDefense       RStartOuter                 |
     |                                     |
     v                                     |
StrongHuman                                |
     |                                     |
     v                                     |
UpperHuman <-------------------------------+
```

| 모듈 | 직접 import | 이 모듈을 import하는 v2 모듈 |
|---|---|---|
| `RBaseGates` | `RSource`, `CenterWin`, `ImmediateWin`, `AbstractGame.Rank` | `EBDefense`, `LowerHuman`, `RStartCentral` |
| `EBDefense` | `RBaseGates`, `AbstractGame.WinTail`, `AbstractGame.Composition` | `SDefense` |
| `SDefense` | `EBDefense` | `StrongHuman` |
| `StrongHuman` | `SDefense`, `AbstractGame.DrawClosure` | `UpperHuman` |
| `LowerHuman` | `RBaseGates`, `AbstractGame.WinTail`, `AbstractGame.Composition` | `UpperHuman` |
| `UpperHuman` | `StrongHuman`, `LowerHuman` | 없음 |
| `RStartCentral` | `RBaseGates`, `RSource` | `RStartOuter` |
| `RStartOuter` | `RStartCentral` | 없음 |

## 3. 장별 안내

행 수는 파일의 줄 수다. 커밋은 그 단위를 처음 넣은 커밋이다.

| 장 (줄) | 핵심 정리 | Lean 모듈 (줄) | 검사기 | 커밋 |
|---|---|---|---|---|
| [R의 기초와 일곱 문](R_BRACE_AND_GATES.ko.md) (607) | 정리 B: 기초의 회색 차례에서 흑은 지지 않는다. 정리 G: 높이 h인 문에서 흑은 지지 않고 흑의 수 h번 안에 이기거나 기초에 든다 | [`RBaseGates`](../formal/Abalone/RBaseGates.lean) (970) | [r_brace_gates](../verification/r_brace_gates/README.ko.md) | `456cda2` |
| [R 출발의 첫 수](R_START_ENTRIES.ko.md) (1,158) | 정리 S: R 출발에서 규칙의 첫 수는 합법이고 W1의 도착, 기초, 높이 3 이하의 문에 든다. 따름정리 R: R 출발에서 흑은 지지 않고, 7 ply 안에 기초나 승리로 넘어간다 | [`RStartCentral`](../formal/Abalone/RStartCentral.lean) (576), [`RStartOuter`](../formal/Abalone/RStartOuter.lean) (585) | [r_start_entries](../verification/r_start_entries/README.ko.md), [r_start_outer](../verification/r_start_outer/README.ko.md) | `b4dece8`, `be2d44e` |
| [거리 12의 하한](DISTANCE_LOWER.ko.md) (537) | 정리 V3, V5: 두 중앙을 가진 회색은 `aci/bef;회`에서 4 ply, `abj/efg;회`에서 6 ply 안에 이길 수 없다. 정리 L: 세 뿌리에서 11 ply 안에 이길 수 없다 | [`LowerHuman`](../formal/Abalone/LowerHuman.lean) (314) | [lower_human](../verification/lower_human/README.ko.md) | `d78266d` |
| [빈 중앙과 한 중앙의 방어](EB_DEFENSE.ko.md) (981) | 보조정리 Q, 정리 E-DIRECT, 보조정리 K_E, 정리 E-DN, 정리 11, 보조정리 BX, 정리 B9, 따름정리 Q_B, 정리 B-DN | [`EBDefense`](../formal/Abalone/EBDefense.lean) (928) | [eb_defense](../verification/eb_defense/README.ko.md) | `464397b` |
| [S와 강한 해결](S_STRONG_SOLUTION.ko.md) (866) | 정리 S-DIRECT, 보조정리 H_L·H_W, 정리 DN-S, 정리 WL(W 15, L 14 ply 안), 정리 DN, 정리 Z, 강한 해결(4,880 / 1,700 / 1,820), 표준 시작의 무승부 | [`SDefense`](../formal/Abalone/SDefense.lean) (598), [`StrongHuman`](../formal/Abalone/StrongHuman.lean) (2,003) | [s_strong](../verification/s_strong/README.ko.md) | `bf63637` |
| [거리 12의 상한](DISTANCE_UPPER.ko.md) (549) | 보조정리 느린 C1, 보조정리 Q8, 부류별 상한, 정리 DB-G(W 11, L 12 ply 안), 정리 최대 12 | [`UpperHuman`](../formal/Abalone/UpperHuman.lean) (1,172) | [upper_human](../verification/upper_human/README.ko.md) | `418a92d` |

장마다 끝에 "옛 장과의 대응", "측정 대조(증명이 아님)", "Lean 대응" 절이 있다. 설계와 결정의 기록은 목표 계약에 있다: [R_BRACE_GATES](../docs/R_BRACE_GATES_GOAL.ko.md), [R_START_ENTRIES](../docs/R_START_ENTRIES_GOAL.ko.md), [DISTANCE_LOWER](../docs/DISTANCE_LOWER_V2_GOAL.ko.md), [EB_DEFENSE](../docs/EB_DEFENSE_V2_GOAL.ko.md), [S_STRONG_SOLUTION](../docs/S_STRONG_SOLUTION_V2_GOAL.ko.md), [DISTANCE_UPPER](../docs/DISTANCE_UPPER_V2_GOAL.ko.md).

## 4. 검토 부담 장부

v1의 장부는 [PROOF_BURDEN_LEDGER](../docs/PROOF_BURDEN_LEDGER.md)다. 아래는 이 판의 장부다. 단위(줄, 꼴, 배치, 궤도, 국면, 수)는 서로 바꿔 세지 않는다. 수치는 장에 적힌 그대로다.

### 4.1 사람이 손으로 확인하는 유한 부담

| 자리 | 규칙과 표 | 예외와 목록 | 손으로 따라가는 수 |
|---|---|---|---|
| 전제 0, 중앙 승리 | 밀어내기 표 열네 쌍 | 다섯 전술, 안전 끝칸 준비의 세 배치 | 22응수 + 9응수 = 31응수 |
| `R_BRACE_AND_GATES` | 받침의 일곱 꼴(받친 흑 배치 26), BR3의 일곱 줄 규칙, 일곱 문의 표(높이 1–3) | BR2의 세 봉쇄(대표 11), BR4의 직전 배치(대표 26), 두 왕복의 다섯 국면(K0, K1, K2, A0, A1) | 문마다 회색의 수와 흑의 답(4.3–4.5절) |
| `EB_DEFENSE` | E의 열일곱 꼴(줄 쌍 여섯 꼴, EE 열한 꼴), 줄 쌍 규칙(예외 네 배치: K_E 둘과 문으로 가는 수 둘), EE 규칙(빌린 표에서 두 줄 바꿈), 정리 11의 16꼴(30후보) | Q 13국면, K_E 여섯 궤도, BX1–BX6과 BX7, 아홉 후보 | Q의 74수, K_E의 흑 수 40, 회색 응수 표 일곱 행(K_E 여섯과 H_L 하나), BX의 흑 수 여덟(첫 수 여섯, 둘째 수 둘), 아홉 후보의 흑 규칙 한 줄과 회색 쪽 13도착 |
| `EB_DEFENSE`가 빌려 읽는 것 | `R_START_ENTRIES` 5.2절: EE 열한 꼴의 규칙 표와 확인, E1–E3 | | |
| `S_STRONG_SOLUTION` | BR3와 SP 규칙(한 줄 바꿈), 다섯 부류의 정의 | 규칙이 서지 않는 33배치(바꾼 줄로 32배치, 108국면 = Q 100 + H_L 8), H_L 세 궤도, H_W | 작은 Q 넷의 20수(SQ3은 여섯 수), SD1–SD6, DS1–DS10, 표준 시작의 흑 한 수와 흑의 일곱 수마다 회색의 답 |
| `S_STRONG_SOLUTION`이 빌려 읽는 것 | `R_START_ENTRIES` 1.4절, 3.2절: e-틀 아홉 꼴, SP 81배치(확인표 59 + "R 밖" 22). 1.2절의 도착 확인 방식, 3.3절의 합법성 확인 | | |
| `DISTANCE_LOWER` | 흑의 수의 표 50궤도(네 틀로 200쌍) | 행은 뿌리 3 + 10, 진입 14(W1 4, 받침 기초 5, 왕복 2, 문 3), 면역 모양 여덟 | 바닥 6국면의 회색 수 42(W0 6, 회피 36) |
| `DISTANCE_UPPER` | 비용 b, q의 정의, 이 장의 작은 Q 일곱 | 느린 C1의 세 모양(네 틀 열 단어), Q8의 29배치에서 남는 세 배치(두 궤도, 8국면), Q*, X*, T1·T2 | QP1–QP2, NX1–NX4, EB1–EB3의 세 우회, QE1–QE3의 14응수, BX1 중간 국면의 회색 여덟 수 |
| 가지 `R_START_ENTRIES` 전체 | SE 표 10행, SP 표 59행, OE 스물한 꼴, EE 열한 꼴 | "R 밖"의 근거 넷(N0, N1, NX, NV), SP의 "R 밖" 22배치(19궤도), 보조정리 O1–O5, E1–E3 | 규칙이 통하지 않는 배치가 R 출발이 아니라는 손 증명 |

이 표의 수를 더해 한 숫자로 만들지 않는다. 단위가 다르고, 한 줄이 여러 배치를 덮는 곳이 있다.

### 4.2 v1과 견주어 달라진 것

가운데 칸은 v1 장부(2026-10-18)의 판정이다. 괄호는 그 장부의 말이다(`RETAINED`는 남는 부담, `RELOCATED`는 자리를 옮긴 것, `REMOVED`는 전제에서 뺀 것). v1이 이미 전제에서 뺀 것은 이 판이 새로 줄인 것으로 세지 않는다.

| 옛 것 | v1 장부의 지위 | 이 판의 핵심 사슬 |
|---|---|---|
| R 출발의 정의(`RSource.Source`)와 그 비패, 위협의 다섯 무리 Ⅰ–Ⅴ, 남는 응수 n ≥ 1·n ≥ 2, R-HANDOFF(`R_OUTER_HANDOFF`) | 장부의 "R 출발" 행: `RETAINED`(1,784국면의 정적 분할). "DN-B" 행과 "S 현재 선수 방어" 행의 논증이 R에 기댄다. 다섯 무리와 R-HANDOFF에는 따로 행이 없다 | 쓰지 않는다(`EB_DEFENSE` 0절·5절, `S_STRONG_SOLUTION` 0절·10절, `DISTANCE_LOWER` 0절). R 출발은 가지 `R_START_ENTRIES`에만 있다 |
| 옛 기초와 문의 이름: PF, PK, SB, ST, SG, AK, 문 T, F, N, W, I, J, X, CA, CH, CJ | 장부의 "R 기초" 행: 보충 장 `RETAINED`(R 전체 읽기 범위 18구간) | 받침 기초(BR1–BR4), 두 왕복, 일곱 문으로 다시 묶었다. 결론은 같다. 기초 다섯은 셋이 되었고, PK3의 25응수와 Q3·T3는 BR3·BR4 안에 든다. 문 셋은 바뀌었다. 문⟨abf⟩는 흑 수 하나를 바꿔 높이 2에서 1, 문⟨aej⟩는 높이 3에서 2가 되었고, 문⟨bei⟩는 조건을 넓혔다. 왕복의 출구는 이름이 받침 기초로 바뀌었다(`R_BRACE_AND_GATES` 6절) |
| P′의 346국면, G8 | 이미 뺐다(주증명 전제 `REMOVED`, 자료는 보존) | 쓰지 않는다(`S_STRONG_SOLUTION` 10절) |
| F70 좌표 목록 | 이미 뺐다(구조적 S에서 `REMOVED`) | 쓰지 않는다. H_L이 F60·F68·F69, H_W가 F70이라는 것은 이름의 대응이다 |
| S-CURRENT의 이중 위협 SI1–SI6, 가로 밀기 3×10칸, 외길 SS1–SS7(SS4와 SS6이 추가 피신 둘) | 장부의 "S 현재 선수 방어" 행: 새 완전 기하 분류, 선행 R 기초 비용 `RETAINED`. 왼쪽 칸이 그 행의 양이다 | S-DIRECT로 바뀌었다. 확인은 사라지지 않고 자리를 옮겼다. SI1–SI6은 e-틀의 N0 목록, 가로 밀기 3×10은 SP 규칙표와 N0 목록, SS1–SS7은 SP 표의 다섯 행과 H_L과 바꾼 줄이 되었다(`S_STRONG_SOLUTION` 2.3절, 10절). 그 표는 빌려 읽는 `R_START_ENTRIES` 3.2절에 있다 |
| DB-G의 역상 16행(QP 2, NP 7, NX 4, EB 3), B 진입 4행(BS2, BS3, BS4, BS6), Q 36응수(QN 22 + QE 14) | 장부의 "DB-G" 행: 새 유한 부담으로 명시. 왼쪽 칸이 그 양이다 | NP 7행과 QN 22응수는 없다. B·S의 W가 X* 밖에서 9 ply 안이라 필요 없다. QP 2, NX 4, EB 3행과 QE 14응수는 남는다. B 진입은 `EB_DEFENSE`의 Q 일곱에 비용을 붙인 것으로 바뀌었다(`DISTANCE_UPPER` 10절) |
| DB27과 높은 경계 92국면 | 이미 뺐다(`REMOVED`, 원래 표는 대체 증명으로 보존) | 쓰지 않는다 |
| DL 15행 | 남는 부담(`RELOCATED`) | 뼈대 H01–H15는 따른다. 승패 분류로 버리던 승자 행의 22수는 W0 6, W1 4, 받침 기초 5, 왕복 2, 바닥의 회피 5로 닫는다(`DISTANCE_LOWER` 7절) |
| 부록 C의 중앙 하한 62행 | 남는 부담(`RELOCATED`, 0행 제거) | V3·V5의 표 넷과 바닥 넷(`DISTANCE_LOWER` 7절) |
| Lean의 단계 표·거리 표 증명서, 상한 탐색(`UpperSearch`), 옛 하한의 회피 규칙과 응수 행(`LowerDodge`, `LowerPrincipal`) | 기존 Lean 라이브러리의 증명 경로(장부 밖) | 이 판의 모듈은 닿지 않는다(5절의 금지 모듈과 금지 상수) |

### 4.3 사람의 논증과 Lean의 확인

두 경로는 같은 결론을 다른 길로 확인한다. Lean은 장의 손 논증을 한 줄씩 옮긴 것이 아니다. 장의 규칙과 표를 가지고, 결론이 모든 살아 있는 보드에서 서는지를 커널이 계산한다. 그래서 Lean이 통과했다는 것은 결론이 맞고, Lean에 옮긴 표의 행이 그 국면에서 맞다는 뜻이다. 장의 손 표 가운데 Lean에 없는 것이 있다(`EB_DEFENSE` 1절의 74수 표, `DISTANCE_LOWER` 2–5절의 회색 수 표 등). 그 표와 손 논증의 각 단계가 옳다는 것은 사람이 읽어야 한다.

공통인 것은 넷이다.

- **한 수 지정.** 이기거나 지키는 쪽은 규칙이나 표가 적은 수 하나만 둔다. Lean은 그 수가 실제 합법 수 목록에 있는지와 도착이 무엇인지를 확인한다. 더 좋은 수를 찾지 않는다. 예외는 끝의 닫힘이다. W0, 두 중앙, 한 수의 안전 진입(W1)은 실제 수 목록에 그런 수가 있는지로 읽는다(`EBDefense`의 `entry`, `UpperHuman`의 `closeIn`).
- **상대의 수는 전부.** 상대의 수는 실제 합법 수(`Rules.successors`)를 모두 본다. 장이 사본으로 줄여 적은 곳도 Lean은 다시 계산한다.
- **표를 인자로 받는 건전성.** `holdWith_sound`, `winWith_sound`, `winIn_sound`는 표가 무엇이든 성립한다. 표가 틀리면 계산이 거짓이 될 뿐이다. 표 자체를 믿을 필요가 없다.
- **블록.** 모든 살아 있는 보드에 대한 계산은 흑 세 칸마다 블록 하나, 120블록으로 나눈다. `StrongHuman`의 개수 세기만 차례까지 나눠 240블록이다. `LowerHuman`은 보드 전체를 돌지 않아 블록이 없다.

| 장 | 사람의 논증 | Lean의 커널 확인 | Lean이 옮기지 않은 것 |
|---|---|---|---|
| `R_BRACE_AND_GATES` | BR1–BR4, 두 왕복, 문의 층별 증명 | 120블록. 기초와 문의 회색 수마다 W0이거나 규칙의 한 수가 W1이나 더 낮은 층으로 간다 | BR1–BR4를 따로 증명하지 않는다. "봉쇄에서 흑은 진다"(BR2)는 Lean에 없다 |
| `R_START_ENTRIES` | 규칙 표와, 규칙이 통하지 않는 배치가 R 밖이라는 손 증명 | 120블록 둘(두 모듈). R의 정의를 계산해, R 출발이면 규칙의 한 수가 실제 수이고 도착이 맞다 | "R 밖" 손 증명, W1 보조정리, O1–O5, E1–E3 |
| `DISTANCE_LOWER` | 예산과 네 닫힘. 회피를 밀어내기 표와 면역 모양으로 확인 | 확인 다섯과 표의 사실 넷. 예산 재귀를 표로 계산한다 | 1.2절의 밀어내기 표, 1.3절의 면역 모양, 1.5절의 회색 수 목록, 2–5절의 회색 수 표. Lean은 회색의 실제 수를 모두 계산한다 |
| `EB_DEFENSE` | Q의 74수, 열일곱 꼴의 규칙, K_E, 정리 11(밀어내기 표), BX, 아홉 후보 | 120블록과 확인 여덟 | 1절의 74수 표, 3.1절의 밀어내기 표와 두 중앙 수 목록, 3.3절의 회색 쪽 구슬별 확인. 보조정리 EF의 기하 진술(결론만 계산한다). 다른 틀로 읽어도 닫힘이라는 것. E-DIRECT는 도착이 닫힘(W1의 도착, 기초, 높이 3 이하의 문)이라는 데까지다. 장의 더 좁은 진술(받침 기초, 높이 2 이하의 문)은 Lean에 없다 |
| `S_STRONG_SOLUTION` | 33배치의 분류, H_L의 흑 수, DN-S의 역이동 열거, 부류 사이의 수 | `SDefense` 120블록과 확인 다섯. `StrongHuman` 수 블록 120, 개수 블록 240, 확인 셋 | 33배치의 손 분류(규칙이 서지 않는 국면이 Q와 H_L뿐이라는 것은 계산의 결론으로 나온다). S-DIRECT는 도착이 닫힘이라는 데까지다. 9.2절의 부류별 개수는 세지 않고 합만 센다. 9.1절의 따름정리와 9.3절의 표는 모듈의 정리가 아니라 검사기의 참 예제가 확인한다 |
| `DISTANCE_UPPER` | 느린 C1과 Q*·X*·T1·T2 직전의 역이동 열거, Q8의 29배치 포함 논증, 수 목록 | 120블록과 표 확인 열셋. 정리의 증명에는 블록과 표 확인 다섯이 쓰이고, 나머지 여덟은 장의 표를 그 국면에서 확인한다 | 역이동 열거와 포함 논증. 비용 b, q는 값이 아니라 부등식으로만 확인한다 |

## 5. Lean 4 검증 요약과 신뢰 경계

### 5.1 일곱 검사기의 기록

각 검사기는 정적 확인, 엄격 빌드, 의존성과 공리의 보고, 예제(참과 거부), 모듈의 커널 재검사(`leanchecker`)를 차례로 돌린다. 아래 수치는 `records/EXECUTIONS.json`과 그 README의 "기록" 절에서 옮겼다. 일곱 기록 모두 `PASS`이고, 공리는 모두 표준 셋(`propext`, `Classical.choice`, `Quot.sound`)뿐이다.

| 검사기 | 모듈 | 선언 | 허용 모듈 | 대조군 | 예제(참 / 거부) | `leanchecker` | 전체, 메모리 최대 | 검수 |
|---|---|---:|---:|---|---|---|---|---|
| [r_brace_gates](../verification/r_brace_gates/README.ko.md) | `RBaseGates` | 310 | 10 | `RFoundation.nonloss` | 1 / 8 | 673초 | 단계 합 732초, 3.5 GB | [11건](../verification/r_brace_gates/records/DOC_REVIEW.ko.md) |
| [r_start_entries](../verification/r_start_entries/README.ko.md) | `RStartCentral` | 270 | 11 | `RWhole.nonloss` | 1 / 9 | 714초 | 1,452초, 1.59 GB | [11건](../verification/r_start_entries/records/DOC_REVIEW.ko.md) |
| [r_start_outer](../verification/r_start_outer/README.ko.md) | `RStartOuter` | 269 | 12 | `RWhole.nonloss` | 1 / 9 | 762초 | 871초, 1.99 GB | [10건](../verification/r_start_outer/records/DOC_REVIEW.ko.md) |
| [lower_human](../verification/lower_human/README.ko.md) | `LowerHuman` | 57 | 11 | `LowerPrincipal.h01_no_eleven` | 3 / 16 | 67초 | 274초, 3.61 GB | [12건](../verification/lower_human/records/DOC_REVIEW.ko.md) |
| [eb_defense](../verification/eb_defense/README.ko.md) | `EBDefense` | 325 | 21 | `StructuralDNB.dn_b`, `StructuralEDirect.e_exit` | 4 / 19 | 352초 | 665초, 4.16 GB | [13건](../verification/eb_defense/records/DOC_REVIEW.ko.md) |
| [s_strong](../verification/s_strong/README.ko.md) | `SDefense`, `StrongHuman` | 1,130 | 23 | `StrongSolution.strong_solution`, `StructuralSDefense.draw_prose` | 5 / 14 | 315초, 6,888초 | 7,681초, 9.30 GB | [12건](../verification/s_strong/records/DOC_REVIEW.ko.md) |
| [upper_human](../verification/upper_human/README.ko.md) | `UpperHuman` | 339 | 25 | `MaximumTwelve.maximum_twelve`, `StructuralClasses.dbg_win`, `StructuralClasses.dbg_loss` | 4 / 19 | 576초 | 839초, 5.27 GB | [26건](../verification/upper_human/records/DOC_REVIEW.ko.md) |

- **선언.** 모듈의 정리와 Lean이 스스로 만든 보조 선언이다. 선언마다 닿는 상수 전체의 모듈과 공리를 보고한다.
- **`RSource`의 상수.** `eb_defense`, `s_strong`, `upper_human`의 기록은 닿는 `RSource` 상수를 다섯으로 적는다. `targets`, `mem_targets_iff`와 Lean의 보조 선언 셋이다. `lower_human`은 R 출발의 상수 셋(`admitted`, `Source`, `protectedSource`)에 닿지 않음을 확인한다. `r_brace_gates`는 모듈 수준만 본다. 그 소스가 부르는 `RSource`의 이름은 `targets`, `mem_targets_iff` 둘뿐이다. 가지의 두 모듈은 R의 정의를 쓴다. 그것이 그 장의 주제다.
- **색교환.** `eb_defense`, `s_strong`, `upper_human`의 허용 모듈에는 `ColorSwap`과 `RColorNonloss`가 있다. `r_brace_gates`와 `lower_human`에는 없다. 색을 바꿔도 승패와 비패가 옮겨진다는 사실(`nonloss_iff`, `colors`)만 쓴다. 같은 파일의 R 비패 정리 `RColorNonloss.protected_nonloss`는 금지 상수다.
- **대조군.** 같은 보고가 옛 증명을 금지 상수와 금지 모듈로 잡아내는지 본다. 일곱 기록 모두 잡았다.
- **거부 예제.** 거짓 주장은 커널이 거짓임을 증명해야 통과한다. `s_strong`의 14와 `upper_human`의 19에는 정리보다 센 상한 둘이 들어 있다(타입 검사가 실패해야 통과).
- **검수.** 장과 Lean을 대조한 AI 서브에이전트의 지적 수다. `upper_human`은 세 번, 나머지는 한 번씩이다. 외부 인간 심사가 아니다.

기록과 지금 파일의 관계는 다음과 같다. 일곱 기록 모두 그 단위가 쓰는 Lean 모듈, 예제, `deps.lean`의 해시가 지금 파일과 같다.

| 검사기 | 기록 뒤 바뀐 입력 | 그 뒤 다시 돌린 것 |
|---|---|---|
| `r_brace_gates` | `check.py`(해시 고정 두 줄) | `--static-only` |
| `r_start_entries` | `check.py`, 장(단위 B와 1.1절의 (NV) 통합) | `--static-only` |
| `r_start_outer` | `check.py`, 장(1.1절의 (NV) 통합) | `--static-only` |
| `lower_human` | `check.py`, 장(상태 줄) | `--static-only` |
| `eb_defense` | `check.py`(2026-11-30의 변경뿐) | `--static-only` |
| `s_strong` | `check.py`, 장(상태 줄) | `--static-only` |
| `upper_human` | `check.py`(2026-11-30의 변경뿐) | `--static-only` |

표의 괄호와 장의 변경은 편입 전의 것이다. 2026-11-30의 라이브러리 편입으로 바뀐 것은 셋이고, 표의 `check.py`는 모두 이 변경을 담고 있다.

- 뿌리 `formal/Abalone.lean`과 감사 파일 `formal/Audit.lean`. 일곱 기록 모두 이 두 파일의 해시를 담고 있고, 둘 다 지금 파일과 다르다(표에는 적지 않았다).
- `lower_human`, `eb_defense`, `s_strong`, `upper_human`의 `check.py`가 고정해 둔 뿌리의 해시. 새 값으로 바꿨다.
- 일곱 `check.py`의 머리 주석. "뿌리가 모듈을 import하지 않는다"는 문장을 고쳤다(일곱 README의 같은 문장도 고쳤다. README는 기록의 입력이 아니다).

검사의 논리는 바뀌지 않았고, 일곱 단위의 전체 실행은 다시 하지 않았다. 여덟 모듈, 여섯 장, 예제, `deps.lean`은 편입 전후가 같다.

### 5.2 신뢰 경계

- 믿어야 하는 것은 Lean 4의 커널과 `leanchecker`, 표준 공리 셋, 그리고 진술이 뜻하는 바다. 진술의 뜻은 규칙의 정의 `Rules`와 유한 승리·비패의 정의(`AbstractGame`)에 달려 있다. 이것은 사람이 읽어 판단한다.
- 검사기(Python)는 증명이 아니다. 소스의 금지 이름, 해시, 장의 표와 Lean의 행이 같은지를 본다. 변조를 막는 장치가 아니라 실수를 잡는 장치다.
- 여덟 모듈은 각각 단독으로 `leanchecker`를 통과했다(5.1절의 기록). `leanchecker Abalone.X`는 그 모듈의 선언을 다시 검사한다. 그 기록에서 앞 모듈의 선언은 그 단위의 재검사 기록과 해시 고정에 기댄다.
- **`formal/Abalone.lean`에 편입했다(2026-11-30, 사용자 결정).** 뿌리가 앞선 70개 모듈 뒤에 여덟 모듈을 import한다. 편입은 새 정리를 더하지 않았다.
  - 라이브러리 전체의 재검사 `leanchecker Abalone`이 여덟 모듈을 포함해 빌드된 모듈을 한 번에 다시 검사했고 통과했다(30,527초).
  - [`formal/Audit.lean`](../formal/Audit.lean)의 공리 감사는 선언 4,032개다(앞선 2,650개와 여덟 모듈의 정리 1,382개). 모두 표준 공리 셋 이하다.
  - 검사기와 기록은 [v2_library](../verification/v2_library/README.ko.md)에 있다.
  - 세 장의 Lean 대응 절([EB_DEFENSE](EB_DEFENSE.ko.md) 7절, [S_STRONG_SOLUTION](S_STRONG_SOLUTION.ko.md) 12절, [DISTANCE_UPPER](DISTANCE_UPPER.ko.md) 12절)에는 `formal/Abalone.lean`이 그 모듈을 import하지 않는다는 문장이 남아 있다. 편입 전의 서술이다. 장은 검사 기록의 입력이라 그대로 두었다. 목표 계약 문서(`docs/`의 `*_GOAL.ko.md`)의 "넣지 않는다"도 그때의 결정이다.
- 장의 "측정 대조" 절은 증명의 근거가 아니다. 저장소 엔진으로 잰 값을 견주어 적은 것이다.

## 6. 이 판이 말하지 않는 것

- **국면마다의 정확한 종료 거리.** 이 판의 수치는 전략의 종료 상한이다. 8,400국면의 정확한 거리 표는 여기 없다. 정확한 거리를 보인 것은 세 뿌리의 12뿐이다(`UpperHuman.root_exact`). 거리 증명서는 기존 라이브러리 쪽에 있다([formal/README](../formal/README.ko.md)).
- **거리 12인 국면이 정확히 24개라는 것.** 이 판은 보이지 않는다. 세 뿌리의 하한을 보드 대칭으로 사본에 옮겨야 하는데, `DISTANCE_UPPER` 9절이 그렇게 적는다. `UpperHuman`의 정리는 옛 `BoardSymmetry`에 닿지 않는다(`upper_human` 검사기의 금지 모듈). 그 진술은 기존 라이브러리에 있다.
- **다른 규칙의 게임.** 이 판의 규칙에서는 합법 수가 없으면 패스하고, 끝없이 이어지는 대국은 무승부다. 반복 이력을 세는 규칙과, 이동 불능을 패배나 즉시 무승부로 치는 규약은 다른 게임이다. [extensions/v3](../extensions/v3/README.ko.md)와 [WHAT_IS_NOT_PROVED](../docs/WHAT_IS_NOT_PROVED.md)가 다룬다.
- **외부 인간 동료 심사.** 없었다. 검토는 저장소 주인과 AI 서브에이전트가 했다. 서브에이전트의 지적과 조치는 각 검사기의 `records/DOC_REVIEW.ko.md`에 있다.
- **손 논증의 형식화.** Lean은 장의 손 논증을 단계별로 옮기지 않았다(4.3절). 역이동 열거나 배치 분류가 빠짐없다는 것은 사람이 읽어 확인하고, Lean은 그 결론을 모든 보드에서 계산한다.
- **가장 적다는 것.** 표의 행 수나 예외의 수가 가장 적다는 것은 보이지 않았다.
