# S와 강한 해결(사람용 장 12절과 Lean) 검수 기록 (2026-11-28)

검수자: Claude 서브에이전트(설정 모델 Opus 5.5, reasoning medium). 단위당 한 번 허용된 읽기 전용 검토다. 검수자는 Lean과 lake를 돌리지 않았다. 함께 읽은 것은 다음과 같다.

- 사람용 장 [S와 강한 해결](../../../proofs_v2/S_STRONG_SOLUTION.ko.md). 0–11절은 사용자가 먼저 검수했으므로(오류 0건) 12절, 그리고 장과 Lean의 일치에 무게를 두었다.
- Lean 모듈 [`SDefense`](../../../formal/Abalone/SDefense.lean), [`StrongHuman`](../../../formal/Abalone/StrongHuman.lean)
- 이 검사기(`check.py`, `fixtures.py`, `deps.lean`, README)
- [목표 계약](../../../docs/S_STRONG_SOLUTION_V2_GOAL.ko.md) 6, 11절

이것은 AI 내부 검토이며 외부 인간 심사가 아니다. 주 작업자는 지적마다 근거로 든 원문 줄을 직접 확인한 뒤 반영했다.

검수자가 맞는다고 확인한 것은 다음이다.

- 상한 W 15, L 14와 부류별 상한 9, 8, 13, 10, 12, 13, 14, 15.
- 고정한 진술의 수(`SDefense` 8, `StrongHuman` 16)와 커널 계산의 수(125, 363).
- `dnsCheck`와 `dns_rows_check`가 양쪽 방향(H_L로 가는 수가 있으면 W0·W1·H_W, 그런 쌍은 모두 열 행의 사본)을 본다는 것.
- 장 12절이 부르는 Lean 이름이 실제로 있다는 것, 거짓 주장 열둘의 국면·차례·수 표기.

결과: 높음 0, 중간 5, 낮음 7. 손 증명의 수학, Lean의 건전성, 정리의 진술에 대한 반박은 없었다. 지적은 장 12절·README·목표 계약의 서술과, 검사기가 고정하는 범위에 관한 것이다.

| # | 등급 | 지적 | 조치 |
|---|---|---|---|
| 1 | 중간 | 장 12.2절이 "흑 세 칸 하나를 한 번에 세면 흑 d, g, i의 블록에서 14 GB를 넘었다"고 썼다. 목표 계약 11절의 기록은 다르다. dgi의 개수만 센 시험 빌드는 10.87 GB로 통과했다. 14 GB에 닿은 것은 `transCheck`와 두 차례의 개수를 한 블록에 묶은 첫 빌드다. 그 블록이 dgi라는 것도 순서로 짐작한 것이다 | 기록(`stronghuman_build.log`, 목표 계약 11절)과 대조해 확인했다. "첫 빌드는 흑 세 칸마다 `transCheck`와 두 차례의 개수를 한 블록에 묶었고, 한 블록(순서로 보아 흑 d, g, i)이 감시 상한 14 GB에 닿아 멈췄다"로 고쳤다 |
| 2 | 중간 | README가 엄격 빌드와 재검사를 "각각 한 시간 가까이", 메모리를 "11 GB 가까이"라고 썼다. 측정은 6,896초, 메모리 최대 9.53 GB다 | 측정값으로 고쳤다. 재검사의 시간과 메모리는 전체 검사의 기록 절에 적는다 |
| 3 | 중간 | 장 12.3절과 README의 "이 예제만 옛 모듈을 import한다"가 거짓이다. `old_wl`도 `StrongSolution`, `StructuralClassBridge`를 import한다. 또 장의 그 항목은 SD4와 `keGray`의 대조를 함께 묶는데, 그 대조는 옛 모듈을 import하지 않는 `chapter_tables`에 있다 | 예제의 import를 확인했다. 장 12.3절을 두 항목으로 나눴다(SD4 대조, 옛 이름 대조). README에는 예제마다 import하는 옛 모듈을 적었다. `RStartCentral`은 `old_rule`만 import한다는 문장은 원래 맞아 그대로 두었다 |
| 4 | 중간 | 검사기가 6.1절 정의(`winA` … `lossAt`), `kindOf`, `allowed`, `transCheck`, `step`, `tally`, `boardsTurn`, `boardsOf`, `hwBoards`의 본문을 고정하지 않는다. `MODULE_SHA`가 파일을 고정하지만, README가 말하는 정의 대조가 장의 핵심 표를 빠뜨린다 | `S_DEFINITIONS`에 `kindOf`, `hwBoards`, `hwMoves`, `sMove`를, `H_DEFINITIONS`에 `winA` … `lossAt`, `allowed`, `transCheck`, `boardsTurn`, `boardsOf`, `step`, `tally`를 넣었다. `hwBoards`의 행 `aei/cfj`는 이제 문자열로 고정되고, 같은 행은 장 4.4절 표와 대조하는 `hwMoves`에도 있다. README 1절의 목록도 고쳤다 |
| 5 | 중간 | 상한 예제 둘(W를 14 ply로, L을 13 ply로)은 거짓 주장이 아니다. 엔진 최댓값이 W 11, L 12이므로 그 상한은 사실 참이다. 예제가 보이는 것은 정리의 진술이 그 상한을 주지 않는다는 것뿐이다 | README를 "거부되어야 할 예제 열넷(거짓 주장 열둘, 정리보다 센 상한 둘)"로 고쳤다. `FIXTURE_COUNTS`의 설명과 `fixtures.py` 머리말도 맞췄다. 단위 1의 같은 꼴은 고치지 않는다(옛 검사기) |
| 6 | 낮음 | `check.py`의 docstring과 scope 문자열이 개수 블록을 "120 blocks"라고 썼다. 개수 블록은 240개이고, `transCheck` 블록 120개는 따로 있다 | 두 곳을 "transitions in 120 blocks, tallies in 240 blocks"의 뜻으로 고쳤다 |
| 7 | 낮음 | README가 거울로 확인한 Boolean 주장을 "여덟"이라고 썼다. `claims.out`의 일곱과 `s12_blocks.json`의 블록 개수 셋을 더해 열이다 | "열 개(일곱, 그리고 블록 개수를 바꾼 셋)"로 고쳤다 |
| 8 | 낮음 | 장 10절의 DS 순서("DS02, DS05, …")와 예제 `old_names`의 `[1, 4, 3, 2, 5, 0, 7, 6, 8, 9]`가 대조되지 않는다. 지금은 실제로 일치한다 | `static_checks`가 장 10절의 그 줄을 읽어 예제의 순서 목록과 비교하게 했다. 처음에는 목록을 `chapter_tables`에서 찾게 잘못 적었다. 정적 검사가 실패해 `old_names`로 바로잡았다. README 1절에도 적었다 |
| 9 | 낮음 | Lean의 `winN`, `lossN`은 `lossLow`, `winLow`(A, B, S)를 부르는데, docstring과 장 6.1절은 B·S라고만 쓴다. N의 수가 A로 가지 않으므로 값은 같다 | 장 12.2절에 문장을 보탰다. 정의가 A, B, S를 읽지만 N의 도착이 B와 S뿐이라는 것(1.2절, `transCheck`)이다. 같은 꼴인 `winE`와 `lossMid`도 적었다. Lean docstring은 고치지 않았다. 고치면 `StrongHuman`을 다시 빌드해야 하고(약 2시간), 정의 본문은 바뀌지 않는다. 장 6.1절은 사용자가 검수한 본문이라 그대로 두었다 |
| 10 | 낮음 | 목표 계약 11절의 `sCheck` 식에 Lean에 없는 이름 `inHL x`가 있다 | 실제 정의대로 `!isS x \|\| RMemory.immediate x \|\| quiet x \|\| hlBoards.contains x \|\| sGood x`로 고쳤다. 6절의 제안 식은 당시의 제안이므로 그대로 두었다 |
| 11 | 낮음 | 장 12.2절 표의 DS 쌍이 "40쌍"으로만 적혀 있다(다른 쌍 24). 또 `k_…` 행의 "그 35국면"은 블록이 35국면만 도는 것처럼 읽힌다 | "40쌍(다른 쌍 24)"으로 고쳤다. `k_…` 행은 "회색 세 칸 120가지 가운데 살아 있는 35국면", `t_…` 행은 "회색 세 칸과 차례 240가지 가운데 살아 있는 흑 차례 35국면"으로 고쳤다 |
| 12 | 낮음 | 장 12.2절이 9.1절의 따름정리(승, 패, 무)를 참 예제가 보인다고 쓰지만, 예제가 진술하는 것은 W와 L의 동치, 그리고 옛 판정과의 일치뿐이다. Z의 동치는 따로 진술되지 않는다 | `old_wl`에 정리 `new_Z`(`Zp s ↔ ¬ FiniteWin … s.val.turn s ∧ ¬ FiniteWin … s.val.turn.other s`)를 더했다. `new_W`, `new_L`, `Zp_of`에서 나온다. 이 예제만 다시 돌려 통과했다(`.review/s_strong_20261128/fixtures_try/summary.txt`). 장 12.2절의 문장에 세 동치를 적었다 |

검수자는 Lean 실행으로 확인할 것(대조군이 실제로 잡히는지, 예제의 진단 문구, 엄격 빌드와 재검사)을 확인하지 않았다. 이것은 주 작업자의 시험 실행과 전체 검사가 확인한다(README 기록).

검수 뒤 주 작업자가 시험 실행에서 찾아 고친 것도 적는다. `deps.lean`의 보고에 Lean이 `inductive Kind`에서 스스로 만든 선언(`Kind.A.sizeOf_spec` 등 다섯, `Kind.ofNat_ctorIdx`)이 나왔다. 이것을 생성 선언의 패턴에 넣었다. 이 보조 선언도 같은 의존성·공리 검사를 받는다.
