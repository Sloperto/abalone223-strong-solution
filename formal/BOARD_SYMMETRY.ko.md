# 보드 대칭 정리 (유한 확인 줄이기 1단계)

2026-10-25. 목표 계약은 [SYMMETRY_GOAL](SYMMETRY_GOAL.ko.md), 검사 기록은 [board_symmetry](../verification/board_symmetry/README.ko.md)다.

## 무엇을 증명했나

| 정리 | 내용 | 파일 |
|---|---|---|
| `AbstractGame.Symmetry` | 차례·승자를 보존하고 합법 수를 합법 수로 옮기는 대합은 비패(`nonloss_iff`), n ply 안의 승리(`exists_winWithin_iff`), 유한 승리(`finiteWin_iff`)를 보존한다. 전략은 같은 기억으로 옮기고 ply 수는 그대로다 | [Symmetry.lean](AbstractGame/Symmetry.lean) |
| `BoardSymmetry.symmetry f` | 네 보드 대칭 I/L/H/R 각각이 실제 게임 `Rules.game`의 대칭이다 | [BoardSymmetry.lean](Abalone/BoardSymmetry.lean) |
| `SymmetryInvariance.W_pos`, `L_pos`, `dist_pos` 및 `W_swap`, `L_swap`, `dist_swap` | 살아 있는 국면에서 W와 L이, 결정 국면(W 또는 L)에서 정확 거리가 네 대칭과 색 교환에 불변이다 | [SymmetryInvariance.lean](Abalone/SymmetryInvariance.lean) |
| `SymmetryInvariance.twelve_iff_orbit_pos` | 살아 있는 국면 s가 결정 국면이고 거리가 12인 것은, s가 v1.1 12.2절의 세 뿌리를 네 대칭과 색 교환으로 옮긴 24국면(`rootOrbit`) 중 하나인 것과 동치다 | 같은 파일 |

공리는 표준 셋(`propext`, `Classical.choice`, `Quot.sound`)뿐이고 `sorry`·`native_decide`는 없다.

## 증명의 흐름

**1. 대칭은 좌표의 아핀 변환이다.** `RGeometry`의 네 칸 치환은 이미 축 좌표 사상으로 확인되어 있었다(`frameCell_coord`). 예를 들어 L은 (x, y) ↦ (2 − x − y, y)다. 이 사상의 선형 부분 `dirMap`(L이면 (x, y) ↦ (−x − y, y))이 방향을 옮긴다.
따라서 "s에서 방향 d로 한 칸 가면 t"는 "대칭한 s에서 방향 `dirMap d`로 한 칸 가면 대칭한 t"와 같다(`step_map_iff`). 판 밖으로 나가는 것도 같다(`outside_map_iff`).
여섯 방향은 여섯 방향으로 간다(`unit_map`).
이 단위의 유한 확인은 모두 이 정도 크기다.
- 방향 6개와 양의 축 3개를 대칭 4개로 옮긴 값(`unit_map`, `axis_map`)
- 칸 10개 각각이 칸 목록에 있다는 것과, 칸 치환이 칸 10개를 다시 나열한다는 것(`mem_all`, `count_transform`)
- 6절의 24개 사본 보드가 서로 다르고 24개라는 것(`rootBoards_nodup`, `rootBoards_length`), 세 뿌리가 살아 있다는 것(`orbit_facts`의 `decide` 셋)

8,400국면이나 이동 생성을 열거하는 확인은 없다. 궤도 쪽은 24개 사본 보드만 계산한다.

**2. 이동 명세의 조항이 하나씩 옮겨진다.** 독립 이동 명세 `MoveSpec`은 수를 "고른 무리, 평행 이동, 밀리는 상대 줄, 상대 줄의 이동, 점유의 동시 갱신"의 관계로 적는다. 각 관계가 칸 치환과 방향 사상으로 옮겨진다.
- 평행 이동 `Translate`, 상대 줄 `Run`, 상대 이동 `Transport`는 한 칸 이동의 연쇄라 1에서 바로 따른다.
- 새로 들어가는 칸 `entries`, 자기 구슬 조건 `AllOwn`, 빈칸 조건 `Vacant`, 점유 갱신 `Rearrange`는 칸의 소속만 묻는다. 칸 치환이 소속을 보존하므로 옮겨진다.
- 밀기 `Push`는 위 조건들과 "미는 쪽이 더 많다"(목록 길이)의 결합이라 그대로 옮겨진다.

**3. 대칭으로 무리의 축이 뒤집히면 순서를 뒤집는다.** 명세는 무리를 양의 축(세 방향) 순서로 적는다. 대칭은 양의 축을 음의 축으로 보낼 수 있다(`axis_map`). L은 (1,0)을, H는 (0,1)과 (−1,1)을, 회전 R은 세 축 모두를 뒤집고, I만 뒤집지 않는다.
그때는 옮긴 무리를 거꾸로 적고 축을 반대로 잡는다. 수의 내용은 순서와 무관하므로 그대로 성립한다(`action_reverse`). 미는 수의 앞 칸은 하나뿐이라 뒤집어도 같다.

**4. 강제 패스와 실제 게임.** "살아 있음"(겹치지 않는 3·3)은 칸 수만 보므로 보존된다. 강제 패스는 "합법 수가 없음"이므로 1–3의 양방향 보존에서 따른다.
그러면 독립 명세의 `Turn`이 보존되고(`turn_iff`), 이미 증명된 생성기 = 명세 동치(`RuleEquivalence.game_move_iff`)로 실제 게임의 수가 보존된다. 승자는 구슬 수로 정해지므로 같다(`boardWinner_transform`).
8,400국면이나 이동 목록을 하나도 열거하지 않는다.

**5. 승패와 거리의 불변.** 강한 해결에서 W는 "두는 쪽의 유한 승리", L은 "상대의 유한 승리"와 같다(`W_iff`, `L_iff`). 정확 거리는 "n ply 안에 이길 수 있음 ⇔ dist ≤ n"으로 정해진다(`optimal_W`, `optimal_L`).
대칭이 유한 승리와 n ply 안의 승리를 보존하므로 W·L·거리가 불변이다. 색 교환은 이미 있던 `RColorNonloss.colors`(선수를 바꾸는 대칭)로 같은 논증을 한다.

**6. 24국면 = 세 뿌리의 궤도.** 세 뿌리 각각에 대칭 4개 × 색 교환 유무 2개를 적용한 24국면을 `rootOrbit`이라 한다.
- 24개가 서로 다름은 24개 보드의 직접 비교다(`rootBoards_nodup`).
- 각 원소가 L이고 거리 12임은 5의 불변성과 `roots_lost`, `roots_twelve`에서 나온다. 원소마다 승패나 거리를 다시 계산하지 않는다.
- 3단계의 `twelve_count`가 거리 12인 결정 국면이 24개라고 말하므로, 이 밖에 하나가 더 있으면 서로 다른 25개가 되어 모순이다(비둘기집 원리, `Nodup.length_le_of_subset`).

## 무엇이 바뀌었나

- 프로젝트 3단계의 "거리 12인 국면 24개"(`twelve_count`)는 개수였다. 이제 그 24개가 무엇인지가 "세 뿌리의 대칭 사본"이라는 구조로 증명되었다. 외부 독립 계산 두 번([10-23](../verification/external_crosscheck_20261023/README.ko.md), [10-24](../verification/external_crosscheck_20261024/README.ko.md))이 확인했던 명제다.
- v1의 증명은 여러 곳에서 "대칭 사본은 같은 논증"이라고 쓴다. 그 바탕인 "대칭이 게임을 보존한다"는 지금까지 사람이 받아들이는 전제였고, 이제 Lean 정리다.
  다만 v1이 쓰는 각 집합(R, S, 이름 붙은 가족 등)이 대칭에 닫혀 있다는 것은 이 정리에 들어 있지 않다. 대칭 사본을 대표로 줄이는 데 쓰려면 집합마다 따로 확인해야 한다(측정 결과 R 보충에는 줄일 사본이 거의 없어, 2단계는 [R 보충 지도](../docs/R_LEAN_READING_MAP.ko.md)로 바뀌었다).

## 신뢰 경계와 하지 않은 것

- 대칭 보존은 독립 명세 `MoveSpec`에서 증명하고 생성기 동치로 옮겼다. 규칙 해석의 경계(형식 규칙 = 자연어 규칙)는 그대로다.
- W·L·거리의 불변성은 `W_iff`·`L_iff`를 거쳐 강한 해결(`strong_solution`, 프로젝트 2단계의 단계 표 증명서)과 정확 거리(`optimal_W`, `optimal_L`, 프로젝트 3단계의 거리 표 증명서)에 기댄다.
- 24국면 정리는 뿌리의 값(`roots_lost`, `roots_twelve`)과 개수(`twelve_count`)에도 기댄다. 거리 표를 대칭 대표만 확인하게 바꾸는 일(유한 확인 줄이기 2단계 (가))은 하지 않았다.
- v1 원문과 77장 증명 문서는 바꾸지 않았다.
