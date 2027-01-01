# 끝에서 끝까지: 규칙에서 강한 해결과 거리 12까지

2026-10-22, 2026-10-23 보충(외부 크로스체크 반영), 2026-11-30 보충(`proofs_v2/` 여덟 모듈의 라이브러리 편입). Lean 형식화 전체를 한 번에 읽기 위한 안내다. 각 단계의 상세는 링크한 단위 문서에, 무엇이 증명되었는지의 표는 [formal/README](README.ko.md)에 있다.
사람이 읽는 증명은 [v1.1](../proofs/GEOMETRIC_SOLUTION_V1_1.md)(읽기용)과 [v1](../proofs/GEOMETRIC_SOLUTION_MAIN.md)(기준 문서)이다. Lean과 v1.1은 서로를 전제로 쓰지 않는다.

## 최종 정리

실제 게임 `Rules.game`의 살아 있는 모든 국면 s에 대해:

| 정리 | 내용 | 파일 |
|---|---|---|
| `StrongSolution.strong_solution`, `exclusive` | s는 W(두는 쪽의 유한 승리), L(상대의 유한 승리), Z(두 선수 각각 비패) 중 정확히 하나 | [StrongSolution.lean](Abalone/StrongSolution.lean) |
| `StrongSolution.counts`, `allBoards_cover`, `allBoards_nodup` | 8,400국면 중 W 4,880 / L 1,700 / Z 1,820 | 같은 파일 |
| `Distance.optimal_W`, `optimal_L` | W·L에서 이긴 쪽이 n ply 안에 반드시 이긴다 ⇔ `dist s ≤ n` (정확한 종료 거리) | [Distance.lean](Abalone/Distance.lean) |
| `Distance.distance_le_twelve`, `twelve_count`, `root_exact` | 최대 거리 12, 그 값의 국면 24개, v1.1 12.2절의 세 뿌리에서 12 안에 이기고 11 안에는 못 이김 | 같은 파일 |
| `StartPosition.start_draw` | 표준 시작 `cgj/adh`와 그 색 교환 `adh/cgj`는 어느 쪽이 먼저 두어도 두 선수 각각 비패, 어느 쪽도 유한 승리 없음(2026-10-23) | [StartPosition.lean](Abalone/StartPosition.lean) |
| `BoardSymmetry.symmetry`, `SymmetryInvariance.twelve_iff_orbit_pos` | 네 보드 대칭이 실제 게임을 보존하고, W·L·거리가 대칭과 색 교환에 불변이며, 거리 12인 결정 국면은 정확히 세 뿌리의 궤도 24개다(2026-10-25) | [BoardSymmetry.lean](Abalone/BoardSymmetry.lean), [SymmetryInvariance.lean](Abalone/SymmetryInvariance.lean) |

이것이 [README](../README.ko.md)의 계산 결과(W/D/L = 4,880 / 1,820 / 1,700, 최대 거리 12)의 Lean판이다.

2026-11-30부터 라이브러리는 같은 결론을 다른 길로 증명한 여덟 모듈도 담는다. 사람이 따라가는 판 [proofs_v2](../proofs_v2/README.ko.md)의 Lean 대응이다. 라이브러리에는 그 전에도 위 표의 증명서 경로 말고 다른 길이 있었다(탐색으로 읽는 강한 해결 `SearchSolution`, 구조적 무승부 `StructuralRound`. [README](README.ko.md)의 단위 표). 여덟 모듈의 결론은 `StrongHuman.strong_solution`, `exclusive`, `counts`와 `allBoards_cover`, `allBoards_nodup`(8,400국면 가운데 4,880 / 1,700 / 1,820), `start_draw`, `UpperHuman.maximum_twelve`(모든 유한 승리가 12 ply 안이고 더 작은 상한은 없음)다. 위 표의 증명서 경로와 달리 단계 표와 거리 표를 쓰지 않는다. 이기거나 지키는 쪽은 장의 규칙이나 표가 적은 한 수를 둔다. 끝의 닫힘(W0, 두 중앙, 한 수의 안전 진입)만 실제 수 목록에서 읽는다. 국면마다의 정확 거리와 거리 12인 24국면은 이 여덟 모듈에 없다.

## 사슬

1. **규칙** — [RULES_GAME](RULES_GAME.ko.md), [RULE_SPEC](RULE_SPEC.ko.md), [RAW_PRESERVATION](RAW_PRESERVATION.ko.md).
   `Rules.game`은 첫 퇴장 승리와 강제 패스를 가진 게임이다. 생성기와 독립된 관계 명세가 같다는 `RuleEquivalence.game_move_iff`, 원시 보존과 필터 무손실을 증명했다.
2. **전략의 일반 이론** — [README](README.ko.md)의 FR·NL 절, [HO_RANK](HO_RANK.ko.md), [MEMORY_EXTENSION](MEMORY_EXTENSION.ko.md), [DRAW_BRIDGE](DRAW_BRIDGE.ko.md).
   기억 전략, 비패와 유한 승리, 순위 이양(FR), 반복 방어(NL), 색 교환, 전략 대결, 무승부 닫힘(ZD). 그리고 한 수 합성(`Composition`)과 전략 꼬리(`WinTail`).
3. **기초 승리** — [IMMEDIATE_WIN](IMMEDIATE_WIN.ko.md), [CENTER_WIN](CENTER_WIN.ko.md).
   즉시 퇴장 14쌍 = 1 ply 승리. 두 중앙을 쥐면 7·8 ply, 안전하게 쥘 수 있으면 9 ply 안의 승리(v1.1 3절의 순위 ρ).
4. **승패 목록** — [STRUCTURAL_WIN](STRUCTURAL_WIN.ko.md). 경계 거리 c의 단계 W^≤5·L^≤6이 13·14 ply 안의 유한 승리·패배다. v1.1 4절의 이름 붙은 국면이 말한 단계에 있다.
5. **강한 해결** — [STRONG_SOLUTION](STRONG_SOLUTION.ko.md). 단계 표 증명서를 커널이 모든 국면에서 확인하고(대칭 대표에서 확인해 증명된 대칭으로 옮김, [LEVEL_SYMMETRY](LEVEL_SYMMETRY.ko.md)), 단계 집합의 닫힘에서 Z에 머무는 수를 얻어 ZD로 무승부를 증명한다.
6. **정확 거리** — [DISTANCE](DISTANCE.ko.md). 거리 표 증명서를 커널이 확인하고, 상한은 한 수 합성, 하한은 전략 꼬리와 5번의 분류로 증명한다.
7. **R(사람의 증명의 방어 전략)** — [R_WHOLE_NONLOSS](R_WHOLE_NONLOSS.ko.md), [R 소속 대조](../verification/r_source/README.ko.md).
   Lean의 R 소속 정의 `RSource.Source`의 출발 전체에서 흑의 비패(`RWhole.nonloss`)와 7 ply 안의 기초 이양을 증명했다.
   그 R 소속이 v1 R₀∪C의 Python 구현과 같다는 것은 세 조각으로 확인한다: 커널이 "Lean의 R = 비트 표"(`RSourceCheck.admitted_eq`, 1,784개)를 증명하고, "비트 표 = Python 출력"은 재생성으로, "Python = v1 산문"은 사람이 확인했다.
   5번의 무승부 증명은 이 R을 쓰지 않는다. R은 사람의 증명이 무승부를 설명하는 길이며, Lean에서 그 핵심 전략이 실제로 지지 않음을 따로 확인한 것이다.

## 어떻게 증명했나: 두 방식

- **사람이 정한 구조를 커널이 국면별로 확인** — 즉시 퇴장, 중앙 전략의 순위, R의 문·기초. 정의와 순위·수는 사람의 증명에서 오고, 커널은 각 국면에서 한 수씩 확인한다.
- **증명서 표를 커널이 국면별로 확인** — 강한 해결의 단계 표, 정확 거리의 거리 표. 표는 생성 스크립트가 만들지만 증명의 일부가 아니다. 틀린 칸이 하나라도 있으면 커널 확인이 실패한다.
- **R 소속의 비트 표는 다르다.** 이 표는 정리의 진술(`admitted_eq`의 `rbit`)에 들어간다. 커널은 Lean의 R이 이 표와 같음을 증명하고, 표가 Python 정의의 출력이라는 것은 증명 밖의 재생성 확인이다.
  이 방식은 결론이 참임을 인증한다. 그러나 사람의 기하 논증(v1.1 9–10절의 R·S 방어, 12절의 거리 논증)을 따라가지는 않는다. [작업 순서](../docs/ROADMAP.ko.md)의 원칙에 이 예외를 적었다.

## 두 경로: 사람의 증명과 Lean의 증명

같은 결론에 이르는 서로 독립된 두 길이다. 어느 쪽도 다른 쪽을 전제로 쓰지 않는다.

```text
            공통 출발: 규칙(10칸, 3구슬, 첫 퇴장 승리, 강제 패스, 반복 무시)
                 │                                      │
   사람이 읽는 증명 v1 / v1.1                  Lean 형식화 (formal/)
                 │                                      │
   중앙 확보 → 양보 강제 → W/L 목록              Rules.game, 생성기 = 독립 명세
   (경계 거리 c, B·S·N·E 분류)                    즉시 퇴장·중앙 전략·단계 W/L (1단계)
                 │                                      │
   R·S 반복 방어로 무승부                        단계 표 증명서 → 닫힘 → ZD (2단계)
   (R₀∪C 1,784, 외길·B 예외)                      거리 표 증명서 → 정확 거리 (3단계)
                 │                                      │
   느린 양보·지연 전략으로 거리 12               R 소속 = 비트 표 (7번, 결론에 안 씀)
                 │                                      │
   유한 확인은 장부에 공개                       커널이 표의 모든 칸을 확인
                 └──────── W/D/L = 4,880/1,820/1,700, 최대 12 ────────┘
```

- 왼쪽은 **왜 그런지**를 설명한다. 명시적 유한 확인(경우표, 국소 응수)을 포함하며, 그 목록은 [검토 의무 장부](../docs/PROOF_BURDEN_LEDGER.md)에 있다.
- 오른쪽은 **참임을 커널이 인증**한다. 증명서 표를 국면마다 확인할 뿐 왼쪽의 기하 논증(R·S 방어, 거리 논증)을 따라가지 않는다.
- 오른쪽은 왼쪽의 **정의**를 빌려 쓴다: 규칙, 즉시 퇴장 14쌍(v1.1 2절과 글자 대조), 중앙 순위 ρ와 경계 거리 c(사슬 3–4번), v1.1의 이름 붙은 국면과 12.2절의 세 뿌리, R의 정의(사슬 7번). 그러나 왼쪽의 **논증**을 전제로 삼지는 않는다. 7번은 왼쪽의 핵심 전략이 실제로 지지 않음을 오른쪽에서 따로 확인한 것이고, 오른쪽의 무승부 증명은 R을 쓰지 않는다.
- 따라서 "Lean으로 강한 해결을 증명했다"와 "v1의 논증을 형식화했다"는 다른 말이다. 앞의 것만 참이다.
- 보충(2026-11-30): `proofs_v2/`의 장과 그 Lean 대응은 왼쪽(v1의 글)과도 오른쪽(증명서 표)과도 다른 길이다. 사람이 따라가도록 다시 쓴 기하 증명이고, Lean은 그 규칙과 표를 모든 살아 있는 보드에서 계산한다. v1의 논증을 형식화한 것은 아니다. 장의 손 논증을 Lean이 단계별로 옮긴 것도 아니다([proofs_v2 입구](../proofs_v2/README.ko.md) 4.3절).

## 남은 신뢰 경계

1. **규칙의 해석.** 형식 규칙 `Rules.game`이 자연어 규칙(보드, 밀기, 첫 퇴장 승리, 강제 패스, 반복 무시)을 옮긴 것이라는 대응은 사람이 검토했다([RULE_SPEC](RULE_SPEC.ko.md), [규칙 출처 대조](../docs/RULE_SOURCE_CHECK.md)).
   보충(2026-10-23): Lean의 `Rules.successors`를 8,400국면 전부에서 실행한 결과가 외부 세션이 새로 짠 이동 생성기와 전이 55,740개 모두 같았다([외부 크로스체크](../verification/external_crosscheck_20261023/README.ko.md)). 구현의 일치이지, 해석이 옳다는 증명은 아니다.
   표준 시작 `cgj/adh`가 출처 논문 그림 5의 "Board C0"와 같다는 것은 2026-10-23 저장소 소유자가 눈으로 확인했다([규칙 출처 대조](../docs/RULE_SOURCE_CHECK.md) 끝 절). 그림의 방향·색 이름과 무관하도록 Lean 정리는 색 교환 사본까지 다룬다.
2. **R 정의의 해석.** Lean의 R = 비트 표는 커널, 비트 표 = Python 구현의 출력은 재생성 확인(증명 밖), Python 구현 = v1의 산문 정의는 사람의 검토다. 2026-10-23에 외부 세션이 [LEMMA_R_INVARIANT](../proofs/LEMMA_R_INVARIANT.md) 1–2절과 v1.1 7절의 산문에서 R₀∪C를 다시 구현했고(코드를 보지 않았다는 것은 그 세션의 진술), 1,784칸 모두 비트 표와 같았다. 독립 재구현의 일치이며 증명은 아니다. 강한 해결과 거리는 R을 쓰지 않으므로 이 경계에 기대지 않는다.
3. **Lean 커널과 도구.** Lean 4.35.0 커널을 믿는다. 큰 Nat 리터럴의 GMP 가속 연산과 대량 `decide +kernel` 계산이 여기에 포함된다. `sorry`·새 공리·`native_decide`는 없다. [Audit.lean](Audit.lean)에 나열한 선언은 2026-11-30에 4,032개다. 2026-11-24의 2,650개에 `proofs_v2/` 여덟 모듈의 정리 1,382개(모듈 순서로 153, 139, 137, 31, 164, 144, 429, 185)를 더했다. 2,650개 가운데 아래 괄호의 내역은 회피 규칙 모듈까지의 2,143개이고, 그 뒤 상한 탐색, 탐색 해결, 산문 분류와 그 나머지, 깊은 응수의 주 변화, S-CURRENT의 결론, 구조적 무승부 모듈이 더해졌다(모듈별 수는 각 검사 기록). 2,143개 선언(2026-10-22의 949개에 시작 국면 5개, 보드 대칭 76개, 공유 대표 모듈과 거리 표 대표 증명서 178개, 단계 표 대표 증명서 146개, 세 지도 모듈 53개, 최대 12 모듈 8개, DB-G 장 모듈 238개, DB-G 논증 모듈 108개, DB-G 부류 여섯 모듈 304개, 퇴장 쌍 모듈 10개, 가장자리 줄 모듈 20개, 거리 바닥 모듈 6개, 회피 규칙 모듈 47개를 더하고, 빠진 두 전수 증명서의 5개를 뺌)(주요 정리와 그 전이 의존 포함). 4,032개 모두 `propext`, `Classical.choice`, `Quot.sound`만 쓴다([v2_library 기록](../verification/v2_library/records/EXECUTIONS.json), 2026-11-30. 2,650개까지는 [structural_classes 기록](../verification/structural_classes/records/EXECUTIONS.json), 2026-11-24).
4. **표준 라이브러리.** 커널 재검사(`leanchecker`)는 이미 설치된 표준 라이브러리 olean을 믿는다(`--fresh`가 아니다).
   보충(2026-10-23): 외부 세션이 주요 정리 14개를 표준 라이브러리 의존까지 내보내 Lean과 별개인 커널 검사기 둘(con-ron, con-leche, `--verified`)로 4,316개 선언 모두 수용을 확인했다. 그 14개에 대해서는 표준 라이브러리 쪽도 독립 검사기가 다시 확인했다. 다만 내보내기 도구 `leanexport`는 여전히 믿는다.
5. **증명 밖의 도구.** 표 생성 스크립트와 Python 대조는 증명의 일부가 아니다.

## 재현

Lean 4.35.0(외부 패키지 없음)으로 `formal/`에서:

```text
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env leanchecker AbstractGame
lake env leanchecker Abalone
```

캐시 없는 첫 빌드는 큰 커널 인증서(즉시 퇴장 약 14분, 단계 표 약 16분(2026-10-27부터 8원소 대표 증명서로 약 6분), 거리 표 약 17분(2026-10-27부터 8원소 대표 증명서로 약 5분), R 소속 대조 약 45분 등, 각 단위의 첫 빌드 때 측정, [이정표 기록](../docs/STATUS_HISTORY.ko.md))를 포함해 이 PC(메모리 31.9GB)에서 77–95분 걸렸다(날짜별 측정은 [패키지 안내](../docs/CROSSCHECK_PACKAGE.ko.md)의 "측정한 시간" 표). `Abalone` 커널 재검사는 36–48분이다(같은 표, 2026-10의 값). 그 뒤의 재검사는 훨씬 길다. 2026-11-24에 20,831초였고([structural_classes 기록](../verification/structural_classes/records/EXECUTIONS.json)), `proofs_v2/` 여덟 모듈을 넣은 2026-11-30에는 스레드 하나로 30,527초(약 8시간 29분)였다. 이때 Lean 프로세스 하나의 작업 집합은 최대 21.81 GB였다(실행을 시작한 래퍼가 잰 값. [v2_library](../verification/v2_library/README.ko.md)). 모듈이 늘었고 실행 설정도 달라 10월의 값과 바로 견줄 수 없다. 메모리가 작은 클라우드 컨테이너에서는 개수 증명서에서 메모리 부족으로 중단된 사례가 있다.
단위별 검사기는 `verification/*/check.py`, 표 재생성과 대조는 각 폴더의 `generate_table.py`, `python_crosscheck.py`다. 계산 쪽 전체 재현은 `python -X utf8 -B tools/reproduce.py --output .review/NEW`다.
크로스체크 패키지의 사용법은 [CROSSCHECK_PACKAGE](../docs/CROSSCHECK_PACKAGE.ko.md)에 있다.
