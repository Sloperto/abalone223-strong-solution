# 2026-10-22 2×2×3 Abalone 전체 강해·Lean 형식화 — 신규 세션 교차검증

검토 대상: `abalone223_crosscheck_20261022.zip`  
입력 ZIP SHA-256: `2b4f6a32d658154ab1c9a9d5fce1eaf54f0cd15c2734a3e937757a21f13e5177`  
실행 환경: Linux, Python 3.13.5; **Lean/Lake 미설치 — 신규 커널 빌드 NOT_RUN**.  
검토 범위: 첨부 패키지 내부. 원래 비공개 GitHub 저장소, 외부 동료 심사, 원본 논문 PDF 재검토는 이 검토의 범위 밖.

## 요약 판정

**핵심 W/D/L·정확 거리 12의 수치적 반례 없음. 제출된 Lean 증명 구조는 실제 게임 모델을 대상으로 하는 전체 강한 해결과 거리 최적성을 진술하고, 이전 부분 R 비패에 머물러 있지 않다.** 현재 독립 검산도 전체 그래프·이동 증거·Lean 단계/거리 리터럴에서 이 결과를 지지한다.

단, **이번 실행 환경에는 Lean 4.35.0과 Lake가 없어 Lean 커널의 새 재빌드·`leanchecker` 재실행은 수행하지 못했다.** 따라서 "이번 새 세션에서 Lean 커널이 PASS했다"고 말해서는 안 된다. 제출된 Windows 기록의 59단계 성공과 그 기록에 해당하는 코드가 최종 ZIP에서 변하지 않았다는 해시 대조는 완료했다. 이는 커널 검증 성공의 *기록된 증거*이지 현 환경의 독립 재실행은 아니다.

필수 수학적 결과의 주된 신규성은 **사용자가 작성한 기하학적 논증을 모든 문장 그대로 형식화한 것**이 아니라, **규칙 → 검증된 유한 인증서 → 전역 강한 해결 → 정확 거리**의 별도 커널 인증 경로를 제시했다는 점이다. 이 구분을 제출 자료도 명시하므로 현재 문서의 핵심 표현은 타당하다.

## 1. 패키지 무결성·코드 식별

`docs/CROSSCHECK_PACKAGE.ko.md`를 먼저 읽고 작업을 진행했다.

- ZIP 전체 1,219개 파일. `PACKAGE_INDEX.json`의 1,218개 해시 대상이 모두 일치. 색인 자기 자신은 대상 밖.
- 루트 `MANIFEST.sha256`: 1,217개 일치. 하위 네 매니페스트도 각각 78, 17, 179, 6항목 일치. 여러 매니페스트 사이의 중복을 합산하여 독립 파일 수라고 말하지 않는다.
- `verification/finish/records/TEST_PACKAGE_INDEX.json`와 최종 `PACKAGE_INDEX.json`을 직접 대조한 결과, Lean·Python 소스와 빌드 설정의 바이트 해시는 그대로다. 차이는 매니페스트·인계 문서·새 실행 기록 중심이며, 제거된 파일은 없다.
- `verification/finish/records/EXECUTIONS.json`에는 **59단계 모두 `ok=true`**로 기록되어 있다. `lean-fresh-build` 성공(기록된 약 5,316초), r_source 검증(약 3,000초; `leanchecker` Abalone 약 2,851초), 별도 단위 fixture 및 Python 대조, 전체 `tools/reproduce.py` 32명령이 포함된다.
- 실제 출력 저장본의 `#print axioms` 로그에서 949개 선언 각각의 의존 결과를 확인했다. 허용된 세 표준 공리 `propext`, `Classical.choice`, `Quot.sound` 밖의 기록은 없다. 현재 Lean 소스 87개에서 주석을 제외하고 `sorry`, `admit`, 새 `axiom`, `native_decide`, `unsafe`도 발견되지 않았다. 이는 정적·기록 감사이며 새 컴파일과 동일하지 않다.

## 2. 이번에 실제로 실행한 검사

| 검사 | 결과 | 정확한 범위 |
|---|---|---|
| `tools/check_manifests.py` | PASS | 명시된 파일 5개 매니페스트 검사 |
| `verify.py` | PASS | 세 정책 각각 8,400개 WDL·DTM = 총 25,200개씩 비교 |
| `independent.py --no-move-policy pass --validate-222` | PASS | 별도 이동/역산 경로 및 2×2×2 참고값 |
| `verify_written_proof.py` | PASS | 구조화된 1,080대표·응수/거리·전체 상태 조건; 인간 자연어 전체 검사는 아님 |
| `verify_written_proof.py` (`-OO`) | PASS | 최적화 모드에서 정상 인증서 검사 유지 |
| 유효하지 않은 퇴장 증거 (`be⇒h` → `ab⇒c`) | 일반·`-OO` 모두 거부 | **임시 복사본**의 distance_proof/COVERAGE.md에 변조 |
| `strong_solution/python_crosscheck.py` | PASS | Lean 단계표 재생성 바이트 일치 + 별도 Python solver WDL 비교 |
| `distance/python_crosscheck.py` | PASS | Lean 거리표 재생성 바이트 일치 + DTM·24개 최대 국면 비교 |
| `r_source/python_crosscheck.py` | PASS | R 소속표 바이트 일치; Python R 정의와 연결은 형식 증명 밖 |
| `center_win/python_crosscheck.py` | PASS | 중앙 전략 순위 540국면 |
| `structural_win/python_crosscheck.py` | PASS | 단계 W/L와 별도 Python 결과 일치 |
| `v1_1_reading/check.py`, `docs_tidy/check.py` | PASS | 문서 전사·링크·용어/정리의 명시적 검사 |
| **추가 작성한 세 번째 엔진** | **PASS** | 전체 8,400/55,736, 이동 증거, WDL, 유한 수순 minimax 및 실제 Lean 리터럴 직접 대조 |

### 추가 독립 엔진의 구현과 한계

`code/third_engine.py`는 프로젝트의 `solve`, `independent`, `extensions`를 import하지 않고, 10칸 축좌표·직선 부분집합 이동·인라인 밀기를 직접 구현했다. 상태 정의역도 `2×C(10,3)×C(7,3)`의 조합으로 따로 구성해 공급 목록과 집합 일치를 확인했다. 제공된 그래프는 **국면 인덱스와 출력 결과 대조**를 위해서만 읽었다. 새로운 정리나 R 전략을 발견한 코드는 아니다.

- 전체 국면 8,400, 합법 고유 후속 관계 55,736, 퇴장 전이 3,000, 서로 다른 첫 퇴장 종료 국면 2,448.
- 이동 증거(group, destination, pushed, ejection)와 실제 도착 상태 불일치 **0**.
- 이동 불능 4국면과 그 강제 패스 일치.
- 단조적인 W/L 고정점에서 W 4,880 / L 1,700 / D 1,820.
- 별도의 finite-horizon 승리 강제 minimax에서 **모든 결정적 국면의 거리 일치**, 최대 12이고 정확히 24국면.
- `abh/deg;B`, `ach/deg;B`, `chj/abd;B`의 거리 12 재현.
- **Lean의 실제 `LevelTable.lean` 및 `DistanceTable.lean` 4비트 리터럴**을 자체 구현한 colex 인덱스로 해독해 8,400개 전부 비교. 두 표 모두 불일치 0. R의 실제 1비트 표에서도 살아 있는 8,400개 중 1,784개 점유 확인.

독립 계산·실제 Lean 표 리터럴의 일치는 생성 스크립트와 저장 그래프가 같은 오류를 공유할 위험을 낮춘다. 다만 공식 규칙 문장의 의미를 별도로 형식 인증하거나 Lean의 커널 재빌드를 대신하지는 않는다.

## 3. Lean 정리 진술의 수학적 범위

| 정리 | 직접 확인한 타입의 의미 | 소스 |
|---|---|---|
| `StrongSolution.strong_solution` | 모든 살아 있는 `Rules.Position`: W이면 **현재 선수**가 `FiniteWin`, L이면 **상대**가 `FiniteWin`, Z이면 두 선수가 각각 `Nonloss` | `formal/Abalone/StrongSolution.lean:164` |
| `StrongSolution.exclusive`, `counts`, `allBoards_cover`, `allBoards_nodup` | W와 L의 비중복, 정확한 8400개 목록의 포괄성·중복 부재, W 4880/L 1700/Z 1820 | 같은 파일 176, 364, 382, 420행 |
| `Distance.optimal_W`, `optimal_L` | 유한 승리 보장 전략이 n ply 안에 존재함 ↔ `dist(s)≤n`; 두 선수 관점 모두 처리 | `formal/Abalone/Distance.lean:45,55` |
| `Distance.distance_le_twelve`, `twelve_count`, `root_exact` | 전 결정적 국면 `d≤12`, `d=12`가 24개, 세 지정 뿌리에서 11 이내 승리 불가·12 이내 승리 가능 | 같은 파일 65,111,90행 |
| `RSourceCheck.admitted_eq`, `python_r_nonloss` | Lean R 출발 술어 = 리터럴 비트 표(커널), 그 비트 표의 출발에서 흑 비패. 단 **Python의 원래 R 정의 = 이 표**는 외부 재생성, **Python = 인간 산문**은 인간 검토 경계 | `formal/Abalone/RSourceMatch.lean:31,48` |

구체적인 게임 관계는 `Rules.game`의 정상 상태·강제 패스·첫 퇴장 승자에 의존한다. `RuleEquivalence.game_move_iff`는 구현 이동과 Lean 내의 선언적 이동 관계의 양방향 동치다. 선언적 명세가 **현실 게임 규칙의 유일한 해석**이라는 뜻까지 자동 증명하지는 않는다.

`StrongSolution`의 Z 증명은 인간용 R·S 기하를 그대로 형식화하지 않는다. 단계표가 모든 실제 후속에 대해 닫힘 고정점에 도달했음을 확인하고, Z에는 Z 후속이 있으며 L로 가는 수가 없다는 일반 비패 정리로 두 선수의 전략을 얻는다. 정확 거리도 인간용 DB/DL이 아니라 **모든 결정적 국면의 Bellman 상·하한 인증서**를 이용한다.

## 4. 발견 사항·제안

### F1. 이번 환경의 신규 Lean 커널 재검증 부재 — 배포 차단 버그 아님, 독립 재현 한계

패키지의 Windows 10/Lean 4.35.0 기록은 구체적이고 성공 상태이며, 시험 패키지와 최종 패키지의 코드 해시 동일성도 확인했다. 그러나 이 세션은 **Linux/Python 검산 및 로그 감사**이므로 새로운 Lean PASS로 기록해서는 안 된다. 별도 설치 환경에서 다음을 최종 릴리스와 같은 입력 해시로 다시 실행하길 권한다.

```bash
cd formal
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env leanchecker AbstractGame
lake env leanchecker Abalone
```

`formal/.lake`가 ZIP에 없는 것은 의도된 배포 선택이다. 새 환경에서 비용이 크다는 점을 README에 명시해 두는 편이 좋다.

### F2. 원규칙 → Lean 의미적 대응 — 미증명이라고 명시된 정상 신뢰 경계

보드 좌표, 이동 집단, 밀기, 첫 퇴장 종료, 수 없을 때 패스, 무한 진행 무승부에 대한 **수학적 모델 선택**은 사람의 원문 대조에 의존한다. Lean `MoveSpec`↔`Rules`의 동치는 그 모델 내부의 타당성 증명이지 외부 규칙과의 동일성을 자동 보장하지 않는다. 연구의 완결성을 부정하지 않지만 공개 시 규칙 정의를 그림·좌표표·몇 개의 금지/허용 사례와 함께 첫 페이지에서 고정하는 것이 좋다.

### F3. R 소속표 ↔ Python v1 문서 — 명시된 신뢰 경계

R 1784개에 대한 Lean의 비패 정리는 실질적인 결과다. 그러나 `RSourceCheck.admitted_eq`의 결론 중 비트 표가 Python 산문 정의의 출력이라는 부분까지 커널이 증명하는 것은 아니다. 현재 문서의 세 단계 분리는 정확하므로 유지하라. 이 경계는 전체 WDL·거리 정리의 가정에는 들어가지 않는다.

### F4. 오래된 범위 문서의 독자 혼동 — 낮음

`docs/WHAT_IS_NOT_PROVED.md`는 2026-10-18 기준 v1의 미증명 범위를 적으며 '증명 보조기 형식화는 수행하지 않았다'고 언급한다. **2026-10-22의 최신 Lean 전체 해결과 충돌하는 현재 상태 문장처럼 읽힐 수 있다.** 삭제할 필요는 없고 맨 위에 '기하학적 v1 증명 자체의 형식 인증은 여전히 미완료, 하지만 전역 WDL·DTM은 별도의 Lean 인증서로 완료'라는 최신 링크/적용시점 경고를 추가하면 좋다.

`START_HERE.ko.md` 첫 문장의 2026-10-21 갱신 표기와 본문 2026-10-22 완료 표기는 통일하면 좋다.

### F5. 검증 계산 vs 사람의 기하학적 설명 — 중요하나 결함 아님

현 제출물의 형식 완료 판정은 **8,400국면의 강한 해결 자체와 거리**에 대하여 타당한 방향이다. 다만 120가족의 단계·거리 인증서 검사로 참을 보였다는 것과, 수백 개 기하 보조정리·전술의 모든 논증을 Lean 정리로 옮겼다는 것은 다르다. 연구 소개에서 둘을 나란히 보여 주되 동일시하지 마라.

## 5. 다음 Codex/Claude 인계 우선순위

1. **새 독립 Lean 4.35.0 재빌드**: 가능하면 패키지 SHA와 도구 버전을 기록하고 `Audit.lean`의 실제 공리 의존을 저장한다. 다른 환경에서 실행하지 못한 경우 반드시 `NOT_RUN`.
2. **한 쪽짜리 최소 신뢰 기초**: 규칙 명세, terminal/pass, `allBoards`의 범위, `LevelTable`/`DistanceTable`의 커널 검사, `RSource` 경계를 한 도식으로 설명한다.
3. **과거 범위 문서 정리**: `WHAT_IS_NOT_PROVED.md`에 시점 범위 표시, `START_HERE` 날짜 최신화, 사람용 v1.1와 Lean 결과 사이의 링크 통일.
4. **선택적 고도화**: 보드 대칭의 Lean 내부 게임 동치 또는 R 소속의 직접 기하 정리 형식화를 하나씩. 이는 강한 해결 완료의 선행 조건은 아니다.
5. 최종 ZIP의 버전 고정 후 외부 수학자·Lean 경험자에게 **Lean 정리의 가정/진술**과 **자연어 규칙 ↔ 선언적 관계**의 의미적 대응을 독립적으로 읽도록 요청한다.

### 별도로 기록해야 하는 NOT_RUN

- **신규 Lean 커널 컴파일 및 `leanchecker` 실행**: 미설치.
- **`tools/reproduce.py` 전체 32 작업**: 이 환경에서 시작했으나 중첩된 v1/집중 심사 단계가 도구 실행 시간 제한을 넘어 전체 완료 기록을 얻지 못했다. 일부 경로 회귀와 이번에 따로 실행한 검증은 확인했으나 **32/32 신규 PASS라고 주장하지 않는다**.
- **인간 자연어 증명의 전체 형식 인증 및 외부 인간 동료 심사**: 수행 대상 아님.

본 검토로 새로 얻은 결론은 **제출 결과를 지지하는 구체적이고 독립적인 검사 결과**다. 현재 범위에서 수학적 반례나 입력 불일치는 나오지 않았지만, Lean 커널의 외부 환경 재실행 성공과 모든 자연어 문장의 인증을 이 결과에 포함하지 않는다.
