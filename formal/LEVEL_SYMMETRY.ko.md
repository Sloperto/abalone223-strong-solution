# 단계 표 증명서를 8원소 대표만 확인

2026-10-27 작성. 목표 계약은 [LEVEL_SYMMETRY_GOAL](LEVEL_SYMMETRY_GOAL.ko.md), 검사 기록은 [level_symmetry](../verification/level_symmetry/README.ko.md)다. 같은 방식을 먼저 쓴 거리 표 쪽 설명은 [DISTANCE_SYMMETRY](DISTANCE_SYMMETRY.ko.md)다.

## 결과

강한 해결이 기대는 단계 표의 커널 확인(`Abalone.LevelCheck.checked_pos`, 살아 있는 모든 국면에서 `checkPos s = true`)은 이제 8원소 대표 증명서에서 나온다(`Abalone.LevelSymmetry.checked_pos`). `checked_pos`와 강한 해결의 공개 정리(`StrongSolution.levels`, `strong_solution`, 개수)의 진술은 바뀌지 않았다.

| 증명서 | 이동을 생성하는 국면 | 표 대칭 확인 | 모듈 빌드 시간 |
|---|---:|---|---:|
| 처음의 전수 증명서 `LevelFamilies`(제거) | 8,400 | — | 993초 |
| **8원소 대표, 궤도 확인 `LevelRepFamilies`(채택)** | **1,080** | **대표에서 궤도 7사본** | **359초** |

처음 대비 약 36%다. 시간은 lake가 보고하는 모듈 빌드의 벽시계 시간이다(파싱·elaboration·커널 검사·olean 쓰기 포함). 같은 PC에서 같은 우선순위(BelowNormal)로 한 모듈씩 한 번씩 쟀다. 측정 방법과 로그 줄은 [TIMING.json](../verification/level_symmetry/records/TIMING.json)에 있다.

## 증명의 흐름

거리 표 쪽과 같은 뼈대이고, 여덟 사상·대표·궤도 논증·후속 대응은 두 증명서가 함께 쓰는 모듈 `BoardImages`로 옮겼다.

1. **여덟 사상과 대표.** 네 보드 대칭 각각에 색 교환을 하거나 하지 않은 여덟 사상 `img f c`를 둔다. 모두 대합이고 서로 합성된다. 여덟 사본 가운데 색인이 가장 작은 국면을 대표(`canonical8`)라 한다. 모든 국면은 어떤 사상으로 대표에 간다(`exists_canonical8`).
2. **무엇이 대칭이어야 하는가.** 단계 표의 한 수 방정식은 표 값만이 아니라 W 0·L 0의 경계 판정도 쓴다. 경계 판정은 "한 수에 이기거나 중앙을 차지함"(`base0`)과 "상대가 중앙을 차지하고 즉시 승리가 없음"(`baseL0`)이라는 점유 조건이다(`wle_zero`, `lle_zero`). 이 둘의 대칭을 구조적으로 증명하는 대신, 표 값과 함께 묶은 열쇠 `keyL = (표 값, base0, baseL0)`를 증명서가 확인한다.
3. **열쇠의 대칭은 대표에서만 확인한다(`keyInv`).** 증명서는 대표마다 열쇠가 그 궤도의 일곱 사본에서 같은 값임을 확인한다(`orbitConst keyL`). 일반 정리 `invariant_of_orbits`가 이것을 모든 국면·모든 사상에서의 불변성으로 바꾼다.
4. **한 수 방정식의 대칭(`checkPos_pos`, `checkPos_swap`).** `checkPos`는 후속들의 L 단계 최솟값과 W 단계 최댓값을 접어서 계산한다(`optMin`, `optMaxAll`). 대칭이나 색 교환을 한 국면의 후속은 원래 후속의 사본이다. 이것은 [보드 대칭 정리](BOARD_SYMMETRY.ko.md)의 게임 대칭과 실제 게임의 색 교환 `ColorSwap.move_iff`에서 나온다.
   후속 목록의 순서와 중복은 다를 수 있다. 그래서 두 접기가 "나오는 값의 집합"에만 의존한다는 보조정리(`minFold_spec`·`minFold_congr`, `maxFold_spec`·`maxFold_congr`)를 증명해, 후속 목록이 순열이라는 사실 없이 결과가 같음을 얻었다.
   단계 표에 기대는 W·L 불변성(`SymmetryInvariance`)은 쓰지 않는다. 그것을 쓰면 순환이다.
5. **조립(`LevelSymmetry.checked_pos`).** 임의의 살아 있는 국면을 대표로 옮기면, 증명서가 대표의 방정식을 확인했으므로 4에 의해 원래 국면의 방정식도 성립한다. `StrongSolution`의 `LevelCheck.checked_pos`는 이 정리를 그대로 쓴다.

## 가족별로 보면

- 대표 국면은 거리 쪽과 같은 1,080개이고, 120가족 가운데 대표가 있는 가족은 33개다(Python으로 따로 셈). 대표가 없는 가족은 대표 판정만 한다: cef는 9.07초에서 2.86초, H 대칭에 고정되는 검은 세 칸 bei는 9.35초에서 3.48초로 줄었다.
- 대표가 52개인 가족 aef는 9.05초에서 11.18초로 오히려 늘었다. 궤도 확인에서 일곱 사본마다 경계 판정(즉시 승리와 중앙 차지)과 표 조회·색인을 다시 계산하기 때문으로 보인다(원인별로 재지는 않음).
- 그래서 전체로는 거리 표(911초 → 320초, 약 35%)와 비슷한 비율로 줄었다(993초 → 359초). 거리 표의 320초는 공유 모듈 `BoardImages`로 정리하기 전 정의로 잰 값이다. 정리 뒤 거리 증명서의 정의는 같은 계산을 일반 함수 `orbitConst`를 거쳐 하며, 따로 다시 재지는 않았다.
- 가족별 측정은 [FAMILY_PROBES.txt](../verification/level_symmetry/records/FAMILY_PROBES.txt)에 있다(벽시계, import 약 1.6초 포함).

## 신뢰 경계와 하지 않은 것

- 전수 증명서 `LevelFamilies`는 빌드에서 빠졌다. 파일은 커밋 `a6a51d9`에 있고, 사본은 `.review/levelsym_20261027/removed/`에 있다.
- R 소속 대조의 증명서는 그대로다. 이제 세 커널 증명서 가운데 단계 표와 거리 표 둘이 대표 방식이다.
- 경계 판정의 대칭은 일반 정리로 증명하지 않고 증명서의 유한 확인에 맡겼다. 확인 범위는 모든 대표의 궤도이므로 빠지는 국면은 없다.
