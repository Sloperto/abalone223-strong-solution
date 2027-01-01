# HO: 왕복 높이를 실제 ply 순위로 바꾸기

2026-10-18. [공통 전략 산문 §3](../proofs/COMMON_STRATEGY_PRINCIPLES.md#3-ho-왕복-순위와-선행-전략으로의-이양)의
HO를 [기존 FR](AbstractGame/Rank.lean)에 환원했다. 기존 v1·공통 산문·경우표와 기존 Lean 정리는 수정하지 않았다.
[실행 기록](../verification/ho_rank/README.ko.md)은 이 일반 정리와 실제 R 기하 가정의 경계를 구분한다.

## 무엇을 기억하며 세는가

보호 선수를 P, 상대를 O라 하고, 상태 s에는 필요하면 실제 보드와 선택한 문·대칭틀·높이 기억을 포함한다.
상대 수 전에 문과 틀을 고정하고, 그 응수를 본 뒤 그 틀에서 대응한다.
P가 대응하고 다음 문에 도착했을 때에만 더 낮은 문을 선택한다.
상대가 수를 둔 뒤 과거의 문을 다시 고르는 전략은 전제가 아니다.

`phaseRank G p height s`는 실제 차례에 따라 다음과 같다.

| 단계 | 높이의 뜻 | FR 순위 |
|---|---|---:|
| O 차례의 문 | 지금 선택한 문의 높이 h | 2h |
| 그 수 뒤 P의 대응 대기 | 직전 문의 높이 h를 기억 | 2h−1 |
| P 대응 뒤 다음 O 문 | 새로 선택한 높이 h′<h | 2h′≤2h−2 |

여기서 뺄셈은 자연수의 절단 뺄셈이다. **지역 H에서 h>0**이므로 P 단계도 양의 순위다.
`2h−1`만 적고 h>0을 생략하면 h=0에서 양의 순위를 얻을 수 없다.
높이 0의 유효한 문은 이미 B라는 별도 전제를 사용해 `ho_zero_entry`로 0 ply에 이양한다.
일반적인 B 출발도 `ho_base_entry`가 초기 기억부터 기초 전략을 실행함을 증명한다.

## 명시적인 계약

[HandoffOrder.lean](AbstractGame/HandoffOrder.lean)의 `HandoffOrderConditions`에는 다음이 필요하다.

- H는 비종료이고 높이는 양수다.
- P 차례에는 **합법 수 하나**로 B에 가거나, H의 O 차례에 더 낮은 높이로 간다.
- O 차례에는 **모든 합법 수**가 B에 가거나, H의 P 차례에 기존 높이 이하로 간다.

원문의 상대 수 뒤 높이를 그대로 기억하는 경우는 `≤`의 특수한 경우다. 상대가 높이를 더 낮춰도 된다.
Core의 일반 `Game`은 엄격한 차례 교대를 보장하지 않으므로, 두 지역 조건에 도착 차례를 명시했다.
현재 Abalone Game에는 선행 `Rules.move_turn`이 있으나, HO는 그 게임을 import하거나 가정하지 않는다.
강제 패스도 Game의 합법 수이면 O의 전칭 조건에서 빠질 수 없다.

B는 모든 허용 출구다. P의 승리 종료를 사용하면 그것도 B에 포함하고 그 기초 증명을 공급한다.
H가 비종료이므로, 패배 종료를 H의 양의 높이로 숨길 수 없다.
HO의 도달 정리 자체는 기초가 좋은지 인증하지 않는다. 비패·승리를 결론내릴 때 기초 전략의 해당 증명이 필요하다.

`rankConditions`는 이 계약을 FR의 `RankConditions`로 바꾼다.
P의 **같은 존재 증거**가 합법성·낮아진 높이·FR 감소를 함께 증명하며, FR의 선택 함수가 그 증거를 선택한다.
‘안전한 수 하나’와 ‘별개의 감소 수 하나’를 섞지 않는다.

## FR에서 얻는 결론

| 정리 | 결론 |
|---|---|
| `ho_handoff_by_rank` | 초기 순위 이상 지난 모든 도달 접두는 고정 기초 전략을 실행 중 |
| `ho_exists_target_entry` | 초기 순위 이내 실제 B 방문이 존재 |
| `ho_base_entry`, `ho_zero_entry` | 이미 기초이면 0 ply에 해당 기초를 시작 |
| `ho_nonloss` | 모든 기초의 P 비패가 주어지면 H의 P 비패 |
| `ho_finiteWin` | 모든 기초의 P 유한 승리가 주어지면 H의 P 유한 승리 |
| `ho_exists_winWithin` | 기초의 공통 승리 상한 b가 있으면 초기 순위+b의 승리 상한 |

O 문에서 초기 순위는 2h, P 대응 단계에서는 2h−1이다.
기초에 들어가면 FR의 기존 구현대로 **실제 방문한 기초 인덱스와 그 전략 기억을 잠근다**.
이후 기초를 재선택하거나 높이를 다시 올려 이양을 새로 시작하지 않는다.
질적 유한 승리에는 기초들의 공통 시간 상한이 필요 없다.
이 순위는 선택한 전략의 상한이며 정확 DTM이나 최적성의 증명이 아니다.

## 최초 진입 한 수: 1+2h

`withEntry`는 지역 H와 구분되는 최초 P 차례 영역 I를 추가한다.
각 I에서 합법 수 하나가 바로 B로 가거나, 높이≤k인 H의 O 문에 가야 한다.
`entryRank`는 I에서 1+2k, H에서는 원래 phase 순위다.
`ho_withEntry_target_entry`는 실제 최초 수를 포함해 1+2k 이내 도달을 증명한다.
직접 B로 가는 첫 수도 허용한다.

I와 H의 분리는 초기 진입 기억과 이미 선택한 문 기억을 구분하는 조건이다.
같은 보드가 두 단계에 나타나면 확장 상태의 기억으로 구분할 수 있다.
이 기억과 실제 갱신이 계약에 맞는지는 적용 게임에서 증명해야 한다.
k=3이면 7이지만, **기초 도달≤7과 게임 종료≤7은 다르다**.

[HandoffOrderExamples.lean](AbstractGame/HandoffOrderExamples.lean)은 실제로 7 ply가 필요한 도달을 증명한다.
같은 예제는 기초 이후 끝없이 순환하고, P 비패지만 P 유한 승리가 아님도 증명한다.
따라서 이 구분은 문서상의 주의만이 아니라 Lean으로 확인한 반례다.

## 보드·기억 적합성과 실제 R의 남은 경계

[HandoffOrderTransfer.lean](AbstractGame/HandoffOrderTransfer.lean)의
`ho_nonloss_lower`, `ho_finiteWin_lower`, `ho_exists_winWithin_lower`는
기존 `MemoryExtension`의 적합성에 연결한다.
확장 Game의 결정적 갱신을 따르는 모든 실제 수순을 보드 전략으로 구현하며 추가 ply를 만들지 않는다.
최초 진입을 붙인 계약도 `withEntry`의 FR 증명서를 기존 FR 적합성 정리에 직접 넣으면 된다.

이제 **일반 HO→FR와 그 보드 전달은 증명되었다**.
실제 R에 남은 일은 이미 구현된 문·틀 제어기의 모든 도달 단계에서
초기/대기/다음 문 높이, 합법 대응, 상대 모든 응수, 기초 증명을 이 계약의 값으로 구성하는 것이다.
현재 일반 정리를 실제 R 전체의 HO 증명서나 최대12의 Lean 인증으로 소개하지 않는다.
원래 자연어 R 증명과 그 계산 교차검산은 그대로 보존된다.

## 재현

고정 Lean4.35.0, 외부 Lake 패키지·Mathlib 없이 `formal/`에서 실행한다.

```text
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env leanchecker AbstractGame
lake env leanchecker Abalone
```

입력 해시와 종료코드 기록, 캐시 없는 재빌드, Python 정상/O/OO의 경계 검사는
[검증 안내](../verification/ho_rank/README.ko.md)를 따른다.
