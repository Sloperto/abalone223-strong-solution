# Lean 형식화: 무엇이 증명되었고 무엇이 남았나

2026-10-21 정돈, 같은 날 [즉시 퇴장의 1-ply 승리](IMMEDIATE_WIN.ko.md), [중앙 전략](CENTER_WIN.ko.md), [1단계 승패 목록](STRUCTURAL_WIN.ko.md), [2단계 강한 해결](STRONG_SOLUTION.ko.md) 단위를 더함. 2026-10-22 [3단계 정확 거리](DISTANCE.ko.md)와 4단계 R 소속 대조. 2026-10-23 외부 크로스체크 반영과 [표준 시작 국면](../verification/start_position/README.ko.md). 2026-10-25 [보드 대칭 정리](BOARD_SYMMETRY.ko.md)(유한 확인 줄이기 1단계), 2026-10-26 [거리 표 대표 증명서](DISTANCE_SYMMETRY.ko.md). 2026-11-30 사람이 따라가는 판 `proofs_v2/`의 여덟 모듈을 라이브러리에 넣음([v2_library](../verification/v2_library/README.ko.md)). 전체를 한 번에 읽는 안내는 [끝에서 끝까지](END_TO_END.ko.md). 남은 순서는 [작업 순서](../docs/ROADMAP.ko.md). Lean 4.35.0, 외부 패키지 없음.
이 폴더는 [공통 전략 정리](../proofs/COMMON_STRATEGY_PRINCIPLES.md)의 FR·NL과 그 Abalone 적용을 별도 Lean 프로젝트로 형식화한다.
기존 v1, 77개 proof Markdown, 게임별 경우표, Python 해결기는 수정하지 않았다.
**추상 정리의 증명과 Abalone에 그 가정을 성립시키는 증명은 구분한다.** 아래 첫 표가 그 구분이다.
최종 검사 상태는 [START_HERE](../START_HERE.ko.md), 다음 작업은 [다음 방향](../docs/NEXT_STEPS.ko.md)에 있다.

## 한눈에: 증명된 것 / 가정·신뢰 경계 / 다음

모든 공개 선언은 표준 공리 `propext`, `Classical.choice`, `Quot.sound`만 쓴다(`sorry`·새 공리·`native_decide` 없음).

| 대상 | 증명된 것 | 가정으로 받는 것, 신뢰 경계 | 다음 |
|---|---|---|---|
| 추상 게임 커널 (`AbstractGame`) | 반복 방어 `nl_nonloss`, 유한 이양 `fr_handoff_by_rank`·`fr_finiteWin`·`fr_exists_winWithin`, 기억 확장의 적합성(`nl_nonloss_lower` 등), HO의 왕복 높이(`ho_nonloss` 등) | 영역·순위 자료 `RegionData`·`RankConditions`는 게임마다 공급해야 하는 입력이다 | 순환을 허용하는 시간 하한(FH), 유한 분기에서 질적 승리를 일률 상한으로 바꾸는 논증 |
| 실제 규칙 (`Abalone.Rules` 등) | 첫 퇴장·강제 패스의 `Rules.game`, 원시 보존·필터 무손실, 생성기와 독립 관계 명세의 동치 `game_move_iff` | 자연어 규칙을 형식 명세로 옮긴 해석은 사람이 검토하는 경계다. 외부 세션의 독립 이동 생성기와 Lean 이동 생성 결과가 전이 55,740개 모두 같았다([외부 크로스체크](../verification/external_crosscheck_20261023/README.ko.md)) | 다섯 부류와 개수, 8,400국면 분류 |
| 1-ply 승리 (`OneMoveWin`, `ImmediateWin`) | 일반: 차례인 선수의 승리 종료 수 ⇔ `WinWithin 1`(`winWithin_one_iff`). 실제 게임: 두 선수 각각 `WinWithin 1` ⇔ 그 선수 차례이고 즉시 퇴장 14쌍 중 하나(`winWithin_one_iff_player`). 120가족 커널 인증서 | 14쌍 목록과 v1.1 2절은 글자 대조. 전략은 `noncomputable` | — |
| 중앙 전략 (`CenterCertificate`, `CenterWin`) | 두 중앙 소유자 차례 7, 상대 차례(즉시 퇴장 없음) 8, 안전한 중앙 확보 9 ply 안의 승리, 양색(`owner_to_move`, `owner_waiting`, `safe_entry`). 8가족 순위 인증서와 FR | 순위는 v1.1 3절의 ρ를 옮긴 것이고 정확 거리가 아니다 | — |
| 승패 목록 (`Composition`, `StructuralWin`, `StructuralNamed`) | 일반 한 수 합성 정리. 경계 거리 단계 W^≤5·L^≤6이 두 색 모두 13·14 ply 안의 유한 승리·패배, 서로 소, L의 두는 쪽은 비패 불가. v1.1 4절의 이름 붙은 13국면이 말한 단계 이하 | 단계 건전성은 일반 역추적의 귀납이다 | (목록이 전체라는 것은 아래 강한 해결 행) |
| R (`Abalone.R*`) | 원래 R 소속 출발 전체에서 흑의 비패 `RWhole.nonloss`, 7 ply 안 기초 이양 `handoff_by_seven`·`exists_entry_by_seven`. 기초는 독립 안전 영역으로 닫았다 | Lean의 R 소속 정의는 v1 R₀∪C의 Python 구현에서 만든 비트 표와 국면마다 같음을 커널로 확인(4단계, 1,784개). 표가 Python 출력이라는 것은 재생성 확인, Python 구현이 v1 산문과 같다는 것은 사람의 검토(외부 세션의 독립 재구현이 1,784칸 모두 일치, 증명은 아님). 첫 진입 선택이 Python 선택기와 같다는 정리 없음. 전략은 `noncomputable` | (선택) 실행 전략 추출, 국소 유한 인증의 기하 압축 |
| 색 교환 (`ColorSwap`, `ColorRelabel`, `RColorNonloss`) | 실제 Game의 색·차례 교환과 합법 수 쌍방 대응 `move_iff`, 같은 ply·같은 기억의 전략 전달, `protected_nonloss`: `protectedSource p s`이면 p의 비패 | 정상 `Position`에서만 성립(임의 raw Board에는 주장하지 않음). 같은 R 국면에서 양쪽 비패를 뜻하지 않음 | — |
| 무승부의 일반 논리 (`DrawClosure`, `StrategyConfrontation`) | 한쪽 비패와 상대 유한 승리의 양립 불가, `both_nonloss`(ZD), `s0_chosen`(S0), `both_nonloss_from_current` | **가정을 받는 형태.** 공통: 현재 선수 기준 W/L과 경계 조건(살아 있는 도착의 차례 교대, 즉시 자기 승리 포함, DN). `both_nonloss`(ZD)는 여기에 Z 유지와 W의 선행 **비패**를 받는다. `both_nonloss_from_current`는 W의 선행 **유한 승리**와 Z의 현재 선수 비패를 받고, Z 유지는 S0로 유도한다 | 실제 Abalone의 W/L/Z 공급: 즉시 퇴장, 중앙 전략, 승패 목록 W·L의 유한 승리(완료, 2026-10-21) → 커널 열거와 개수 → 구체 DN·S 방어 → 실제 ZD 인스턴스 |
| 강한 해결 (`LevelTable`, `LevelCheck`, `LevelRep`, `LevelCorr`, `StrongSolution`; 2026-10-27까지는 `LevelFamilies`) | 모든 살아 있는 국면이 W(두는 쪽 유한 승리)·L(상대 유한 승리)·Z(두 선수 각각 비패) 중 정확히 하나(`strong_solution`, `exclusive`, `draw`). 커널 개수 W 4,880 / L 1,700 / Z 1,820(`counts`), 목록의 포함·중복 없음 | 단계 표는 증명서이며 커널이 120가족의 대표에서 검증하고, 아래 단계 표 대표 증명서 행이 모든 칸으로 옮긴다. 무승부는 단계 집합의 닫힘으로 증명하고 v1의 R·S 방어 기하는 따르지 않는다. 규칙 명세의 자연어 대응, 커널·GMP·표준 라이브러리 신뢰 | (정확 거리는 아래 행) |
| 정확 거리 (`WinTail`, `DistanceTable`, `DistanceCheck`, `DistanceColorRep`, `DistanceProof`, `Distance`; 2026-10-26까지는 `DistanceFamilies`, 10-27까지는 `DistanceRep`) | 일반 꼬리 정리. 모든 W·L 국면에서 "이긴 쪽이 n ply 안에 반드시 이긴다 ⇔ d ≤ n"(`optimal_W`, `optimal_L`), d ≤ 12, d = 12인 국면 24개, 세 뿌리에서 12 안에 이기고 11 안에는 못 이김 | 거리 표는 증명서이며 커널이 120가족에서 검증한다. v1.1 12절의 사람용 논증은 따르지 않는다. 24개가 세 뿌리의 대칭 사본이라는 것은 아래 보드 대칭 행에서 증명 | 4단계(마무리), 그 뒤 보드 대칭과 유한 확인 줄이기 실험 |
| 표준 시작 국면 (`StartPosition`) | 표준 시작 `cgj/adh`와 색 교환 `adh/cgj`는 어느 쪽이 먼저 두어도 Z: 두 선수 각각 비패, 어느 쪽도 유한 승리 없음(`start_draw`) | 강한 해결의 따름정리. 이 보드가 출처 논문 그림 5의 C0라는 것은 사람의 확인(2026-10-23, [규칙 출처 대조](../docs/RULE_SOURCE_CHECK.md)) | — |
| 보드 대칭 (`AbstractGame.Symmetry`, `BoardSymmetry`, `SymmetryInvariance`) | 네 보드 대칭이 실제 게임을 보존(`symmetry`, 독립 명세에서 기하로 증명, 국면 열거 없음). W·L·거리가 네 대칭과 색 교환에 불변. 거리 12인 결정 국면 = 세 뿌리의 궤도 24개(`twelve_iff_orbit_pos`) | 규칙 해석의 경계는 그대로. 불변성은 강한 해결·정확 거리(단계 표·거리 표 증명서)를 거치고, 24국면 정리는 `roots_lost`·`roots_twelve`·`twelve_count`에도 기댐 | 2단계: R 보충의 대칭 사본을 대표로 줄인 읽기판 |
| 거리 표 대표 증명서 (`DistanceSymmetry`, `DistanceColorSymmetry`, `DistanceColorRepFamilies`, `DistanceColorRep`) | 네 대칭과 색 교환의 여덟 사상, 대표의 궤도에서 표가 같으면 표가 불변(`table_of_orbits`), 방정식의 대칭(`checkPos_pos`, `checkPos_swap`)으로 대표 1,080개만 확인해 모든 국면의 거리 방정식(`checked_pos8`). 모듈 빌드 911초 → 320초 | 사용자 결정으로 `Distance`가 이 증명서를 씀. 전수 증명서와 4원소 대표 증명서는 빌드에서 뺌. 여덟 사상·대표·후속 대응은 2026-10-27 공유 모듈 `BoardImages`로 옮김 | (아래 행) |
| 단계 표 대표 증명서 (`BoardImages`, `LevelSymmetry`, `LevelRepFamilies`, `LevelRep`) | 같은 8원소 대표 방식. 표 값과 경계 판정(W 0·L 0)을 묶은 열쇠가 대표의 궤도에서 같으면 불변(`keyInv`), 접기의 순서 무관 보조정리로 방정식의 대칭(`checkPos_pos`, `checkPos_swap`), 대표 1,080개만 확인해 모든 국면의 단계 방정식(`LevelSymmetry.checked_pos`). 모듈 빌드 993초 → 359초 | `StrongSolution`이 이 증명서를 씀(거리 쪽 결정과 같은 방식). 경계 판정의 대칭은 일반 정리가 아니라 유한 확인 | R 소속 대조 증명서는 R 정의의 대칭 닫힘이 필요해 그대로 |
| 사람이 따라가는 판 (`RBaseGates`, `RStartCentral`, `RStartOuter`, `LowerHuman`, `EBDefense`, `SDefense`, `StrongHuman`, `UpperHuman`; 2026-11-30에 라이브러리에 편입) | [proofs_v2 입구](../proofs_v2/README.ko.md)의 여섯 장의 Lean 대응. 기초와 일곱 문에서 흑의 비패, R 출발의 첫 수, 세 뿌리에서 11 ply 안의 승리 없음, 빈 중앙·한 중앙·S의 방어와 패배 직전 정리, 강한 해결(`StrongHuman.strong_solution`, `exclusive`, `counts`와 `allBoards_cover`, `allBoards_nodup`: 8,400국면 가운데 4,880 / 1,700 / 1,820)과 표준 시작의 무승부(`start_draw`), W는 11 ply·L은 12 ply 안이고 최대 12(`UpperHuman.maximum_twelve`) | 이기거나 지키는 쪽은 장의 규칙이나 표가 적은 한 수를 두고, 상대의 수는 실제 합법 수를 모두 본다. 끝의 닫힘(W0, 두 중앙, 한 수의 안전 진입)만 실제 수 목록에서 읽는다. 장의 손 논증을 Lean이 단계별로 옮긴 것은 아니다. 국면마다의 정확 거리와 거리 12인 24국면은 이 모듈들에 없다. 핵심 여섯 모듈이 단계 표·거리 표·탐색에 닿지 않는다는 것은 각 단위의 검사기가 본다. R 출발의 정의에 닿지 않는다는 것은 단위에 따라 상수 수준이나 모듈 수준으로 본다(입구 문서 2.3절과 5.1절) | — |

그러므로 지금 Lean은 **강한 해결 자체**를 말한다: 8,400국면이 W 4,880 / D 1,820 / L 1,700으로 나뉘고, 각각 두는 쪽 승리·양쪽 비패·상대 승리다.
정확한 종료 거리와 최대 12도 인증했다(3단계). 아직 Lean으로 하지 않은 것은 사람의 증명(R·S 방어·패배 직전 정리·12절 거리 논증의 기하)을 그대로 따라가는 형식화다(보드 대칭 정리는 2026-10-25에 증명). 2026-11-30에 편입한 사람이 따라가는 판은 v1의 논증 그대로가 아니라 새로 쓴 장([proofs_v2 입구](../proofs_v2/README.ko.md))의 Lean 대응이다.

## 단위별 기록

표의 행은 42단위다. 대체로 위에서 아래로 쌓았지만 11월 단위들은 순서가 섞여 있다(행의 날짜를 본다). 각 단위의 설명 문서가 범위와 신뢰 경계를, 검증 기록이 실제 명령·해시·NOT_RUN을 적는다.

| 단위 (날짜) | 설명 | 얻은 것 | 검증 기록 |
|---|---|---|---|
| FR·NL 커널 (10-18) | 아래 "먼저 읽는 세 파일" | 반복 방어와 유한 이양의 일반 정리 | [lean_kernel](../verification/lean_kernel/README.ko.md) |
| 기억 확장 | [MEMORY_EXTENSION](MEMORY_EXTENSION.ko.md) | 고정한 결정적 기억 갱신 아래 확장 전략을 원래 보드에 구현하고 수순·비패·승리·상한을 보존 | [memory_extension](../verification/memory_extension/README.ko.md) |
| R의 문·대칭틀 기억 | [R_MEMORY](R_MEMORY.ko.md) | 초기값·관측 갱신·지정 응답을 구체 함수로 정의하고 기존 Python과 대조, 추상 적합성에 연결 | [r_memory](../verification/r_memory/README.ko.md) |
| 실제 합법 게임 | [RULES_GAME](RULES_GAME.ko.md) | 첫 퇴장·강제 패스의 `Rules.game`과 정상 상태 부분타입, `RGame`에서 R 기억 연결 | [rules_game](../verification/rules_game/README.ko.md) |
| 원시 보존·필터 무손실 | [RAW_PRESERVATION](RAW_PRESERVATION.ko.md) | 비겹침·자기 구슬 수 유지·상대 최대 한 구슬 감소와 원시 도착의 정상성, 필터의 순서·중복 보존 | [raw_preservation](../verification/raw_preservation/README.ko.md) |
| 독립 합법 수 명세 | [RULE_SPEC](RULE_SPEC.ko.md) | 좌표·직선 집단·동시 이동·상대 줄의 관계 명세와 생성기의 양방향 동치(강제 패스 Game까지) | [rule_spec](../verification/rule_spec/README.ko.md) |
| HO의 왕복 높이 | [HO_RANK](HO_RANK.ko.md) | O 문 2h·P 대응 2h−1, 최초 진입 1+2h, 0-ply 기초 이양을 FR로 환원 | [ho_rank](../verification/ho_rank/README.ko.md) |
| X 문 | [R_X_GATE](R_X_GATE.ko.md) | 네 기억틀의 모든 합법 응수, 지정 대응·기억 갱신, 기초 도달 ≤2 | [r_x_gate](../verification/r_x_gate/README.ko.md) |
| X의 W0·ST 기초 | [R_X_BASES](R_X_BASES.ko.md) | 독립 점유 영역·NL·기억 lift로 무조건 `RXComplete.nonloss` | [r_x_bases](../verification/r_x_bases/README.ko.md) |
| R 전체 (10-18) | [R_WHOLE_NONLOSS](R_WHOLE_NONLOSS.ko.md), [완료 계약](R_NONLOSS_GOAL.ko.md) | 출발 술어·첫 실제 수·모든 문·독립 기초를 연결한 `RWhole.nonloss` | [r_all](../verification/r_all/README.ko.md) |
| 색 교환과 무승부 연결 (10-20) | [DRAW_BRIDGE](DRAW_BRIDGE.ko.md), [완료 계약](DRAW_BRIDGE_GOAL.ko.md) | 실제 색 교환, 양색 R 비패, 후속 안전성·전략 대결, 일반 ZD/S0(새 5개 모듈) | [draw_bridge](../verification/draw_bridge/README.ko.md) |
| 즉시 퇴장의 1-ply 승리 (10-21) | [IMMEDIATE_WIN](IMMEDIATE_WIN.ko.md) | 일반 1수 승리 정리, 14쌍 = 실제 1수 승리의 커널 인증서, 양색 1 ply 승리의 정확한 특징(새 3개 모듈) | [immediate_win](../verification/immediate_win/README.ko.md) |
| 중앙 전략 (10-21) | [CENTER_WIN](CENTER_WIN.ko.md) | v1.1 3절의 순위 ρ 인증서와 FR, 중앙 소유·안전한 중앙 확보의 7/8/9 ply 승리(새 2개 모듈) | [center_win](../verification/center_win/README.ko.md) |
| 1단계 승패 목록 (10-21) | [STRUCTURAL_WIN](STRUCTURAL_WIN.ko.md), [완료 계약](STRUCTURAL_WL_GOAL.ko.md) | 일반 합성 정리, 경계 거리 단계의 건전성, v1.1 4절 이름 붙은 국면(새 3개 모듈) | [structural_win](../verification/structural_win/README.ko.md) |
| 2단계 강한 해결 (10-21) | [STRONG_SOLUTION](STRONG_SOLUTION.ko.md), [완료 계약](STRONG_SOLUTION_GOAL.ko.md) | 단계 표 증명서와 커널 검증, 1단계와의 대응, 닫힘, Z의 양쪽 비패, 강한 해결과 개수(새 5개 모듈) | [strong_solution](../verification/strong_solution/README.ko.md) |
| 3단계 정확 거리 (10-22) | [DISTANCE](DISTANCE.ko.md), [완료 계약](DISTANCE_GOAL.ko.md) | 전략 꼬리 정리, 거리 표 증명서와 커널 검증, 정확한 최적 시간, 최대 12와 24국면, 세 뿌리(새 6개 모듈) | [distance](../verification/distance/README.ko.md) |
| 4단계 R 소속 대조 (10-22) | [END_TO_END](END_TO_END.ko.md), [완료 계약](../docs/FINISH_GOAL.ko.md) | Lean의 R 소속 = v1 R₀∪C의 Python 구현에서 만든 비트 표(살아 있는 모든 국면), 1,784개, 그 출발마다 흑의 비패(새 4개 모듈) | [r_source](../verification/r_source/README.ko.md) |
| 표준 시작 국면 (10-23) | [start_position](../verification/start_position/README.ko.md), [외부 크로스체크](../verification/external_crosscheck_20261023/README.ko.md) | 외부 검토가 남긴 경계에 대한 따름정리: `cgj/adh`의 양쪽 차례 무승부 | [start_position](../verification/start_position/README.ko.md) |
| 보드 대칭 (10-25) | [BOARD_SYMMETRY](BOARD_SYMMETRY.ko.md), [완료 계약](SYMMETRY_GOAL.ko.md) | 일반 대칭 정리, 네 대칭의 게임 보존, 승패·거리 불변, 거리 12의 24국면 = 세 뿌리의 궤도(새 3개 모듈) | [board_symmetry](../verification/board_symmetry/README.ko.md) |
| 거리 표 대표 증명서 (10-26–27) | [DISTANCE_SYMMETRY](DISTANCE_SYMMETRY.ko.md), [완료 계약](DISTANCE_SYMMETRY_GOAL.ko.md) | 색 교환을 포함한 8원소 대표와 궤도 확인으로 대표만 확인하는 거리 증명서. `DistanceSymmetry`와 색 교환 모듈 3개, 모두 4개가 남고 4원소 모듈 2개는 제거. 모듈 빌드 약 35% | [distance_symmetry](../verification/distance_symmetry/README.ko.md) |
| 단계 표 대표 증명서 (10-27) | [LEVEL_SYMMETRY](LEVEL_SYMMETRY.ko.md), [완료 계약](LEVEL_SYMMETRY_GOAL.ko.md) | 같은 8원소 대표 방식을 강한 해결의 단계 표 증명서에 적용. 공유 모듈 `BoardImages`와 새 3개 모듈, `LevelFamilies` 제거 | [level_symmetry](../verification/level_symmetry/README.ko.md) |
| 세 지도 모듈 (11-01–02) | [중앙 하한](../docs/CENTER_LOWER_MAP.ko.md), [거리 하한](../docs/DISTANCE_LOWER_MAP.ko.md), [DB-G](../docs/STRUCTURAL_DISTANCE_MAP.ko.md) | 부록 C의 62행과 DL 15행에서 만든 증명, 전체 W/L의 상한 12. 최대 12의 상·하한을 거리 증명서 없이 얻음. DB-G의 산문은 따라가지 않음 | [map_library](../verification/map_library/README.ko.md) |
| 퇴장 쌍 (11-10) | [중앙 하한](../docs/CENTER_LOWER_MAP.ko.md)의 "두 표의 압축" 절 | 회색이 b, c, i 또는 b, c, f일 때 흑의 즉시 퇴장은 정해진 두 칸 쌍뿐(`bci_noExit`, `bcf_noExit`), 두 표의 흑 수는 한 수를 빼고 ab→bc로 답함(`abi_good`, `abf_good`). 손으로 쓴 모듈, 원문의 행은 그대로 | [map_library](../verification/map_library/README.ko.md) |
| 가장자리 줄 (11-10) | [중앙 하한](../docs/CENTER_LOWER_MAP.ko.md)의 "가장자리 줄" 절 | 흑 차례 살아 있는 모든 국면에서 즉시 퇴장 ⇔ 가장자리 줄 14개 가운데 하나에 흑 둘과 끝의 회색(`noExit_iff`), 퇴장 없는 회색 배치 8개, 3 ply 표 8개의 "즉시 퇴장 없음" 51행이 그 패턴으로 섬(`row_good`). 손으로 쓴 모듈, 원문의 행은 그대로 | [map_library](../verification/map_library/README.ko.md) |
| 거리 바닥 (11-11) | [거리 하한](../docs/DISTANCE_LOWER_MAP.ko.md)의 "4·6 ply 바닥" 절 | 거리 하한 지도의 표 아홉 개가 중앙 하한 표와 행마다 같고(`same_rows`), 한 수 깊은 바닥이 중앙 하한의 바닥과 같아(`noExit_eq`, 전수 계산 없음) 가장자리 줄 패턴(`noExit_iff`, `no_two`), "즉시 퇴장 없음" 51행이 그 패턴으로 섬(`row_good`). 손으로 쓴 모듈 | [map_library](../verification/map_library/README.ko.md) |
| 회피 규칙 (11-12) | [거리 하한](../docs/DISTANCE_LOWER_MAP.ko.md)의 "응수 표 없이" 절 | 회색 차례 살아 있는 모든 국면에서, 퇴장이나 줄을 남기지 않는 응수가 있음 ⇔ 회피 규칙(`dodge_iff`). 그 위 응수는 커널 탐색(`safeB`, `safeG`)으로 V3·V5(`bef_no_four`, `efg_no_six`)와 세 뿌리(`h01_no_eleven`–`h03_no_eleven`)를 응수 표와 승패 분류 없이(DL 15행은 첫 수 셋만 증인으로) 증명. 손으로 쓴 모듈 | [map_library](../verification/map_library/README.ko.md) |
| 상한 탐색 (11-13) | [UPPER_SEARCH](../docs/UPPER_SEARCH.ko.md) | [UpperSearch](Abalone/UpperSearch.lean): 규칙의 기하에서 계산한 수의 틀 112개와 비트 마스크로 게임 전체를 역방향으로 풂. 틀의 결과가 `Rules.successors`와 같음을 살아 있는 국면마다 확인(흑 삼중항 120개), 층은 12에서 고정, 바깥은 무승부. 이길 수 있으면 12 ply 안에 이김(`twelve`). Rules와 그 기하 모듈(RGeometry·RMemory·XBaseGeometry), AbstractGame만 import | [maximum_twelve](../verification/maximum_twelve/README.ko.md) |
| 구조적 무승부 (11-21) | [STRUCTURAL_ROUND](../docs/STRUCTURAL_ROUND.ko.md) | [StructuralRound](Abalone/StructuralRound.lean): 모든 살아 있는 국면이 구조적 승리, 구조적 패배, 양쪽 비패 가운데 적어도 하나(`trichotomy`, `z_draw`). 양쪽 비패는 R 출발에서 한 라운드 안(`held`)에서 나온다. 보드별 확인은 3 ply 깊이의 커널 계산(검은 삼중항 120블록)이고 왜 Z가 덮이는지의 기하 설명은 아니다. R 소속은 4단계 10번의 대조된 비트 표로 읽음. 장의 표, 단계 표, 탐색, `strong_solution` 없음. 배타성과 개수는 없음 | [structural_classes](../verification/structural_classes/README.ko.md) |
| S-CURRENT의 결론 (11-19) | [STRUCTURAL_S_DEFENSE](../docs/STRUCTURAL_S_DEFENSE.ko.md) | [StructuralSDefense](Abalone/StructuralSDefense.lean): 5절의 경우 나눔을 R의 위협 무리로 모든 S 보드에서(Ⅰ과 W0 밖의 n=0은 양보, Ⅱ/Ⅴ에서 n≥1은 X 밖이면 R, X 가운데 S는 깊은 패배, Ⅲ/Ⅳ에서 n≥2는 R, n=1은 외길 사본), 두 피신이 R 기초에 닿음, 양보도 깊은 패배도 아닌 S 국면에서 현재 선수의 비패, 6절의 경로를 탐색의 W/L로(새 결론은 아님). 장의 표, 단계 표, `strong_solution` 없음 | [structural_classes](../verification/structural_classes/README.ko.md) |
| 깊은 응수의 주 변화 (11-18) | [LOWER_PRINCIPAL](../docs/LOWER_PRINCIPAL.ko.md) | [LowerPrincipal](Abalone/LowerPrincipal.lean): `LowerDodge`가 탐색한 깊은 응수를 응수 13행(네 틀)과 R의 비패로 바꿔 V5의 6 ply, H05·H04의 10 ply, 세 뿌리의 11 ply를 다시 증명. 확인은 어떤 응수 목록에도 건전함. `LowerDodge`는 그대로 | [map_library](../verification/map_library/README.ko.md) |
| 산문 분류의 나머지 (11-15) | [STRUCTURAL_PROSE_REST](../docs/STRUCTURAL_PROSE_REST.ko.md) | [StructuralProseRest](Abalone/StructuralProseRest.lean): S-CURRENT 4절의 외길 SS1–SS7(남는 수 하나와 근거, 30칸 표의 n=1 일곱 칸), 5절의 위협 Ⅲ/Ⅳ를 모든 보드에서(남는 수 0이면 패배, 1이면 외길의 사본, 둘 이상이면 R), DN-S의 원점 배제(직전은 정확히 열 행, 모든 S 직전이 그 가운데 하나). 장의 표와 단계 표 없음. 국면의 상태는 탐색에서 읽음 | [structural_classes](../verification/structural_classes/README.ko.md) |
| 탐색으로 읽는 강한 해결 (11-15) | [SEARCH_SOLUTION](../docs/SEARCH_SOLUTION.ko.md) | [SearchSolution](Abalone/SearchSolution.lean): 같은 탐색의 고정점에서 승·패·무 분류(`classify`, 승리는 11 ply 안), 탐색만의 최대 12(`maximum_twelve_search`, `LowerDodge` 없음), 거리 12인 국면이 정확히 세 뿌리의 상 24개(`exactly_twelve`). 쓰는 상수 기준으로 `strong_solution`, 단계 표, 하한 지도에 닿지 않음. `W_iff`, `L_iff`는 대조를 위해 `strong_solution`을 씀 | [maximum_twelve](../verification/maximum_twelve/README.ko.md) |
| 최대 12의 한 정리 (11-02) | [MaximumTwelve](Abalone/MaximumTwelve.lean) | 어느 쪽이든 강제 승리가 있으면 12 ply 안에 이기고, 더 작은 상한은 없음(`maximum_twelve`). 거리 증명서를 import하지 않음. 상한은 `UpperSearch`(11-13부터, 규칙의 비트 병렬 역방향 탐색), 하한은 `LowerDodge`(11-12부터, DL 행·응수 표 없음). 11-13부터 정리 전체가 쓰는 상수 기준으로 `strong_solution`, 단계 표, DB-G 주장 목록에 닿지 않음(검사기가 확인. import로는 `DistanceLowerMap`을 거쳐 `StrongSolution`이 들어옴). 12인 국면이 정확히 24개라는 것은 거리 증명서 쪽(탐색으로는 11-15의 `SearchSolution`) | [maximum_twelve](../verification/maximum_twelve/README.ko.md) |
| DB-G 장의 Lean 진술 (11-02) | [STRUCTURAL_CHAPTER](../docs/STRUCTURAL_CHAPTER.ko.md), [완료 계약](../docs/STRUCTURAL_CHAPTER_GOAL.ko.md) | 비용 κ·b·q, 느린 C1, Q8, W9, 부류별 상한, 역상과 우회 행, 정리 DB-G를 일반 진술로 증명. 증명은 표와 전수 확인이고 산문의 논증을 따라가지 않음. 승패 분류는 단계 표 | [structural_chapter](../verification/structural_chapter/README.ko.md) |
| DB-G 장의 논증 (11-02) | [STRUCTURAL_ARGUMENT](../docs/STRUCTURAL_ARGUMENT.ko.md), [완료 계약](../docs/STRUCTURAL_ARGUMENT_GOAL.ko.md) | 느린 C1, Q8, W9, 역상 네 표, H_L, H_W, X*, T1·T2의 상한을 표와 단계 표 없이 다시 증명. 일부는 다른 경로와 구체 국면 계산. 장의 나열에서 빠진 네 모양을 찾음. 비용이 승리 예산이라는 정리도 기존 중앙·즉시 정리만 씀. 부류별 상한은 앞 단위의 표 증명 | [structural_argument](../verification/structural_argument/README.ko.md) |
| DB-G 부류별 상한 (11-03) | [STRUCTURAL_CLASSES](../docs/STRUCTURAL_CLASSES.ko.md), [목표 계약](../docs/STRUCTURAL_CLASSES_GOAL.ko.md) | 장의 구조적 W/L을 층으로 정의(`sWin`, `sLoss`). 부류별 상한, 정리 DB-G, `sWin ⊆ W`, `sLoss ⊆ L`을 표 없이 증명. 반대 방향(완전성)은 새 전수 넷과 `b_loss_orbit`으로 표에 기대고, 앞 단위와 같은 진술의 상한은 그 길로만 표에 닿음(11-09–11-10에 DN-B, E-DIRECT, DN-S, S-CURRENT가 모두 없애 지금은 표 없음) | [structural_classes](../verification/structural_classes/README.ko.md) |
| DN-B (11-09) | [STRUCTURAL_DNB](../docs/STRUCTURAL_DNB.ko.md) | 정리 DN-B(`dn_b`)와 B의 완전성(`b_of_W`, `b_of_L`)을 표 없이 증명. 정리 11의 후보는 규칙만으로 전수 계산, 아홉 후보는 R의 비패. 브리지의 전수 정리가 셋으로 줄어듦 | [structural_classes](../verification/structural_classes/README.ko.md) |
| E-DIRECT (11-09) | [STRUCTURAL_EDIRECT](../docs/STRUCTURAL_EDIRECT.ko.md) | E 승리의 완전성(`e_exit`)과 E의 패배는 K_E뿐(`e_L_in_K`)을 표 없이 증명. 정리 E-DIRECT와 보조정리 EF를 모든 E 보드에서 계산, 진입 뒤는 R의 비패. 브리지의 전수 정리가 둘로 줄어듦 | [structural_classes](../verification/structural_classes/README.ko.md) |
| DN-S (11-10) | [STRUCTURAL_DNS](../docs/STRUCTURAL_DNS.ko.md) | S 승리의 완전성(`s_of_W`)과 가정을 넓힌 정리 DN-S(`dn_s`)을 표 없이 증명. 모든 S 보드에서 구조적 S 승리이거나 모든 수가 상대를 `L` 밖에 둠을 계산, 비패는 R. 브리지의 전수 정리가 하나로 줄어듦(같은 날 S-CURRENT가 마지막 하나를 없앰) | [structural_classes](../verification/structural_classes/README.ko.md) |
| S-CURRENT (11-10) | [STRUCTURAL_SCURRENT](../docs/STRUCTURAL_SCURRENT.ko.md) | S 패배의 완전성(`s_of_L`: S의 `L`은 Q 또는 깊은 패배)을 표 없이 증명. 모든 S 보드가 깊은 패배의 사본, Q, 또는 `keeps`임을 계산, 비패는 R. 브리지의 마지막 전수 정리가 없어져 완전성과 DB-G가 장의 표 없이 섬 | [structural_classes](../verification/structural_classes/README.ko.md) |
| 산문 분류 (11-12) | [STRUCTURAL_PROSE](../docs/STRUCTURAL_PROSE.ko.md) | E-DIRECT의 ED1–ED8(즉시 퇴장·K_E 밖 E 보드에서 모든 틀의 규칙 수가 중앙 진입이고 막음, `e_not_L_rule`, `targets_center`), 17행, EF 일반형, DN-S 열 행의 완전성, S-CURRENT 이중 위협·정규화를 모든 보드에서, 30칸 표를 칸마다 증명. 결론의 증명 경로는 바꾸지 않음 | [structural_classes](../verification/structural_classes/README.ko.md) |
| proofs_v2 여덟 모듈의 라이브러리 편입 (11-30) | [proofs_v2 입구](../proofs_v2/README.ko.md) | 사람용 장 여섯의 Lean 대응 [RBaseGates](Abalone/RBaseGates.lean), [RStartCentral](Abalone/RStartCentral.lean), [RStartOuter](Abalone/RStartOuter.lean), [LowerHuman](Abalone/LowerHuman.lean), [EBDefense](Abalone/EBDefense.lean), [SDefense](Abalone/SDefense.lean), [StrongHuman](Abalone/StrongHuman.lean), [UpperHuman](Abalone/UpperHuman.lean)을 뿌리 `Abalone.lean`에 넣음. 새 정리 없음. 모듈마다 단위 검사기가 따로 있다(11-26–11-29, 입구 문서 5.1절). `Audit.lean`의 선언은 2,650개에서 4,032개가 되었고, 라이브러리 전체의 커널 재검사가 PASS | [v2_library](../verification/v2_library/README.ko.md) |

선행 FR·NL·기억·R 단위의 서브에이전트 검토와 합법 Game 단위의 주 에이전트 검증은 구분한다(각 기록 참조).
이 표는 2026-10-21 이전 이 문서 첫머리의 단계별 서술을 대신한다. 각 단계의 서술은 해당 설명 문서에 있다.

## 먼저 읽는 세 파일

1. [Core.lean](AbstractGame/Core.lean): 게임·기억 전략·실제 수순·비패와 유한 승리의 의미.
2. [Invariant.lean](AbstractGame/Invariant.lean): NL과 선행 전략의 실제 접합.
3. [Rank.lean](AbstractGame/Rank.lean): FR의 기초 도달, 질적 유한 승리, 정량 상한.

[Examples.lean](AbstractGame/Examples.lean)은 순환 방어·적대적 응수·자연수 감소 게임을 시험한다.
[Audit.lean](Audit.lean)은 공개 정리의 타입과 전이적 공리 의존을 출력한다.
[실제 실행·검토 기록](../verification/lean_kernel/README.ko.md)에서 환경·명령·해시·실패 이력을 확인한다.

## 어떤 게임과 전략을 말하는가

`Game State`는 `turn`, 종료 승자 `winner`, 합법 관계 `Move`와 두 법칙을 받는다.
수의 출발은 비종료여야 하고(`move_live`), 모든 비종료 국면에는 합법 수가 있어야 한다(`live_move`).
종료 국면에서 계속 움직이거나, 수가 없는 비종료 국면을 안전한 것으로 처리할 수 없다.
실제 `Rules.game`은 강제 패스를 이 합법 관계에 포함한다.
현재 커널은 차례의 엄격한 교대나 유한 분기까지 요구하지 않는 더 일반적인 정리를 증명한다.

`Strategy`에는 임의의 `Memory`, 초기 기억, 선택 함수, 관찰한 실제 이동에 대한 기억 갱신과
자기 차례의 합법성 증명이 있다. `Strategy.ofHistory`는 이전 관찰 국면 목록을 기억하는 전략을 제공한다.
상대가 보호 선수의 기억을 고르는 것이 아니다. `Reach`의 시작은 그 전략의 초기 기억이고,
한 합법 수 뒤에는 그 전략의 `update`로만 바뀐다. 기억 갱신 자체는 ply를 쓰지 않는다.

- `Nonloss G p s`: **하나의 전략을 먼저 고른 뒤**, 그 전략을 따르는 모든 유한 합법 접두 수순에서
  상대 승리 종료가 없다. 끝없는 합법 대국을 무승부로 읽는 승리 조건이다.
- `WinFrom σ s`: 위 안전성과, 같은 전략을 따르는 무한 합법 대국이 없다는 조건이다.
- `WinWithin σ s n`: 같은 전략이 안전하고, 모든 아직 비종료인 접두 수순의 길이가 n 미만이다.
  정확히 n번째 수의 승리는 허용한다. `WinWithin.exists_win`은 실제 자기 승리 종료에
  도달하는 길이≤n 수순도 증명하므로 빈 수순 집합에 대한 공허한 상한이 아니다.

무한 대국은 매 ply 실제 합법 수가 있는 `InfinitePlay`다. 종료 뒤의 가상 제자리 이동은 사용하지 않는다.
한쪽 `Nonloss`를 `FiniteWin`이나 양쪽 무승부로 바꾸는 정리는 없다.

## NL: 반복 방어와 고정된 선행 전략

`RegionData G p H B`는 H가 비종료이고, 보호 선수 차례에는 H 또는 B로 가는 수가
존재하며 상대 차례의 모든 합법 수도 H 또는 B로 간다는 자료다.
실제로 사용할 자기 수를 `selection`에 지정할 수 있다.
**B는 허용하는 출구 전체**다. 원문의 별도 자기 승리 종료도 사용하려면 B에 포함하고,
그 종료의 선행 비패 증명을 공급한다. 패배 종료를 출구로 몰래 허용하지 않는다.

`nl_nonloss`는 각 B 출발의 선행 비패로부터 H의 비패를 증명한다.
기초 진입 전의 기억은 `pending`이고, 진입하면 실제 방문한 B 국면 b와 그때 선택한
기초 전략의 기억을 함께 저장한다. 이후에는 **같은 b의 같은 전략**을 갱신한다.
`handoff_entry`는 저장한 b가 실제 방문한 국면임을 증명한다.
따라서 매 수마다 새로운 기초 전략을 고르거나 기억을 초기화하는 접합이 아니다.

## FR: 정수 순위가 주는 세 결론

`RankConditions`는 H에서 양의 자연수 순위와, 보호 선수의 감소 수 하나,
상대 모든 수의 감소 또는 기초 진입을 받는다. `region`과 `ranked`가 그 **같은 선택 수**를
NL 전략과 순위 증명에 사용하게 만든다. 안전한 수와 별도의 감소 수를 혼동하지 않는다.

| 공개 정리 | 증명한 결론 |
|---|---|
| `fr_handoff_by_rank` | 초기 순위 이상 지난 모든 도달 접두는 이미 고정 기초 전략을 실행 중 |
| `fr_exists_target_entry` | 초기 순위 이내 실제 B 방문 수순이 존재 |
| `nl_nonloss` + `RankConditions.region` | 기초들이 비패이면 전체도 비패 |
| `fr_finiteWin` | 기초마다 유한 승리이면 전체에 하나의 유한 승리 전략이 존재 |
| `fr_exists_winWithin` | 기초의 공통 승리 상한 b가 있으면 전체 승리 상한은 초기 순위+b |

질적 `fr_finiteWin`에는 기초들의 **공통 시간 상한을 요구하지 않는다**.
무한 합성 대국이 있다고 가정하면 순위 이내 기초에 들어간 뒤 같은 기초 전략의
무한 꼬리를 얻어 그 기초의 유한 승리와 모순됨을 증명한다.
이것은 정확 DTM이나 최적 수의 정리가 아니다.

## 아직 연결하지 않은 경계

실행 전략은 일반 기억을 지원하지만, `RegionData`의 H/B와 순위 증명서는 **주어진 State 기준**이다.
[MemoryExtension](AbstractGame/MemoryExtension.lean)과 [MemoryTransfer](AbstractGame/MemoryTransfer.lean)는
q=(보드, 기억)에서 정해진 갱신을 따르는 게임을 구성하고, 그 게임의 FR·NL 결론을 원래 보드로 옮긴다.
이 일반 적합성에 실제 R의 초기 기억과 문·틀 갱신을 연결했고, 실제 합법 수와 승자는 `Rules.game`으로 정의해 R에 연결했다.
R의 문과 기초는 X에서 시작해 R 전체까지 실제 Game의 증명서로 만들었다(`RWhole.nonloss`).

아직 Lean 인스턴스가 아닌 것은 다음이다.

- (2026-10-25에 증명됨) 보드 네 대칭(I/L/H/R)이 게임을 보존한다는 정리(`BoardSymmetry.symmetry`, [BOARD_SYMMETRY](BOARD_SYMMETRY.ko.md)).
- v1의 기하 논증 그대로의 형식화. 2026-11에 상당 부분이 구조 경로로 옮겨졌다. 패배 직전 정리의 B·E·S 논증은 DN-B, E-DIRECT, DN-S 단위로, S 방어의 분류는 S-CURRENT, 산문 분류, S-CURRENT의 결론 단위로 옮겨졌다. Z의 비패는 [구조적 무승부](../docs/STRUCTURAL_ROUND.ko.md)가 v1의 10절과 다른 길(R의 한 라운드, 3 ply 커널 계산)로 보였다. 남은 차이는 위 단위 표와 각 단위 문서의 "장과 다른 곳"에 있다. 2단계의 Lean 강한 해결(`StrongSolution`)은 여전히 이것들 대신 단계 집합의 닫힘을 쓴다. 2026-11-24–29에는 같은 결론을 사람이 따라가는 새 장(`proofs_v2/`)과 그 Lean 대응으로 다시 썼다. v1의 논증 그대로는 아니다([proofs_v2 입구](../proofs_v2/README.ko.md)).
- 순환을 허용하는 시간 하한(FH)의 일반 정리(`∃σ_B ∀σ_A` 꼴), 유한 분기에서 질적 승리를 일률 상한으로 바꾸는 논증. 추상 커널(`AbstractGame/`)에는 한 수 보조정리 `WinTail.lean`의 `WinWithin.step`만 있다. Abalone의 거리 하한은 일반 FH 없이, `DistanceLowerMap.rows_claim`이 n에 대한 귀납과 `NoWin`으로 직접 보인다.

일반 정리의 구조체 가정을 실제 경우표로 확인했다는 뜻으로 사용하지 않는다.

## 재현

Lean **4.35.0**을 [lean-toolchain](lean-toolchain)에 고정했다. Mathlib와 외부 Lake 패키지는 없다.
정식 Lean 도구 모음을 설치한 환경에서 이 `formal/` 폴더를 작업 디렉터리로 실행한다.

```text
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
python -B run_leanchecker.py --target full
```

[run_leanchecker.py](run_leanchecker.py)는 `leanchecker`를 무거운 모듈은 하나씩, 가벼운 모듈은 몇 개씩 나누어 부르고, 빌드된 모듈이 빠짐없이 한 번씩 재생되었는지 확인한다. 소스와 `.olean`의 SHA-256 요약, 작업 집합과 커밋 메모리를 함께 찍는다. 빌드는 하지 않으므로 `lake build`를 먼저 한다. `--target core`는 사람용 사슬(`StrongHuman`, `UpperHuman`)과 그 import 53모듈만 본다. 한 프로세스로 전체를 재생하는 `lake env leanchecker Abalone`은 v1.2 기록에서 8.5시간, 21.81 GB가 들었다.

지금 라이브러리가 v1.2와 같은 진술·정의인지, 공리·의존성·예제까지 한 번에 보는 검사기는 [lean_v1_3](../verification/lean_v1_3/README.ko.md)다.

원 저장소에서는 출력 보호와 실행 원장을 포함한 래퍼도 쓸 수 있다.

```text
python -X utf8 -B verification/lean_kernel/check.py --output .review/lean-NEW
```

Lake가 PATH에 없으면 `--lake 절대경로/lake.exe`로 지정한다.
이번 Windows 도구는 `.review/lean_kernel_20261018/toolchain/lean-4.35.0-windows/bin/`에 준비했다.
전역 PATH/elan 설정은 바꾸지 않았다. 빌드 산출물은 무시되는 `formal/.lake/`에 기록한다.
실행 래퍼의 출력은 새 `.review/` 경로여야 한다.

`autoImplicit=false`, `warningAsError=true`로 검사한다. 핵심 정리의 `#print axioms`를 읽고
허용하는 표준 공리 `propext`, `Classical.choice`, `Quot.sound` 밖의 의존을 거부한다.
`sorry`·새 공리·`native_decide`를 사용하지 않았다. `leanchecker`는 새 모듈을 커널로 재생하며
이미 설치된 표준 라이브러리 입력은 신뢰한다(`--fresh` 검사는 아니다).
`Abalone`은 구체 R 제어기의 별도 라이브러리다. `AbstractGame`만 재생해서 두 라이브러리를 모두 검사했다고 하지 않는다.
정리의 타입/정의와 자연어 뜻의 대조는 각 단위의 실제 검토 기록을 따른다.
선행 FR·NL/기억/R 단위의 서브에이전트 검토와 이번 합법 Game의 주 에이전트 검증은 구분한다.

도구 출처: [공식 4.35.0 릴리스](https://github.com/leanprover/lean4/releases/tag/v4.35.0),
[도구 모음 고정](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Managing-Toolchains-with-Elan/),
[공리와 검증의 의미](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).
