# Codex/Claude 인계 — 2026-10-22 교차검토

이번 검토는 `docs/CROSSCHECK_PACKAGE.ko.md`부터 시작했다. 원본 패키지와 비공개 저장소는 바꾸지 않았다. 신규 세 번째 이동 생성기·단조 WDL·유한 수순 minimax 및 실제 Lean 비트표 해독에서 전체 값·거리와 불일치가 없었다. 추가 설명은 [REVIEW](REVIEW.ko.md)에 있다.

**수정 지시(우선순위 순)**

1. 외부 Linux 또는 macOS의 정확히 Lean 4.35.0에서, 원본 패키지를 새로 풀고 `lake build` → `Audit.lean` → `leanchecker AbstractGame/Abalone`을 실행한다. 실제 exit code, 도구/패키지 SHA, 시간을 기록한다. Windows에서 수행한 59단계 기록과 신규 실행을 구분한다. 새 빌드를 못 하면 NOT_RUN으로 보고한다.
2. `docs/WHAT_IS_NOT_PROVED.md`에 이 문서는 **2026-10-18의 기하학적 v1 증명 범위**를 말한다는 안내를 첫 문단에 넣는다. 2026-10-22에는 전체 WDL·정확 DTM의 Lean 인증서 형식화가 존재한다는 링크를 표시하되, 자연어 v1.1 전체를 형식화했다고 쓰지 않는다.
3. 한 페이지 도식으로 **인간 기하 증명**과 **Lean 인증서 증명** 두 독립 경로를 그린다. R 소속의 표–Python–산문 신뢰 경계와 `Rules.game`의 실제 규칙 의미 대응을 표시한다.
4. `START_HERE.ko.md`의 문서 날짜와 최신 상태를 일치시킨다.
5. 형식화에 새 정리를 추가하려면 *표로 커널 인증된 강한 해결을 왜 다시 기하의 완전 형식화로 만들려는지* 목적을 먼저 명확히 하라. 선택적 보드 대칭·R 지오메트리 형식화는 후속 연구이며 기존 강해 증명을 완료하는 데 필수는 아니다.

**수학적 범위**

- `StrongSolution.strong_solution`: W 현재 선수 finite win / L 상대 finite win / Z 양쪽 nonloss.
- `Distance.optimal_W/optimal_L`: winner has strategy WinWithin n iff dist ≤ n. `distance_le_twelve` and `twelve_count=24`.
- `RSourceCheck.admitted_eq`: Lean R definition matches literal; Python R output matches literal via external regeneration; prose meaning human review.
- 3번째 엔진은 8,400 상태·55,736 전이·2,448종 터미널·3,000 퇴장 전이·4개 패스·모든 WDL/DTM 및 Lean WDL/거리 리터럴을 대조했다.

**보존 조건**

원래 소스·테이블·원고·증명서·실행기록을 먼저 보존한다. GitHub 공개, 투고, 파일 삭제, 대규모 재탐색은 별도 사용자 지시 전까지 하지 않는다.
