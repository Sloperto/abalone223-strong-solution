# S와 강한 해결 검사: 사람용 장의 Lean 대응 (2026-11-28)

설명은 [S와 강한 해결](../../proofs_v2/S_STRONG_SOLUTION.ko.md) 12절과 [목표 계약](../../docs/S_STRONG_SOLUTION_V2_GOAL.ko.md)에 있다. Lean 모듈은 [`formal/Abalone/SDefense.lean`](../../formal/Abalone/SDefense.lean)(1–5절)과 [`formal/Abalone/StrongHuman.lean`](../../formal/Abalone/StrongHuman.lean)(6–9절)이다. 앞 단위의 검사기는 [eb_defense](../eb_defense/README.ko.md)다. [check.py](check.py)는 다음을 차례로 돌린다.

1. **정적 확인**
   - 두 모듈의 소스(주석 제외)를 본다.
     - 금지된 지름길(`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `debug.skipKernelTC`)이 없어야 한다.
     - R 출발(`admitted`, `protectedSource`, `RSource.Source`), R의 비패(`protected_nonloss`, `RWhole`, `RStart…`, `RFoundation`), 옛 강한 해결(`StrongSolution`), 단계·거리 표, 탐색, 옛 증명(`Structural…`, `Lower…`, `BoardSymmetry`)의 이름이 없어야 한다. 실제 합법 수의 목록 `RSource.targets`는 쓴다.
     - import는 `SDefense`가 `Abalone.EBDefense` 하나, `StrongHuman`이 `Abalone.SDefense`, `AbstractGame.DrawClosure` 둘이어야 한다.
   - 커널 계산(`decide +kernel`)의 목록과 식을 본다.
     - `SDefense`는 125곳이다. 블록 120개(`k_abc` … `k_hij`, 흑 세 칸마다 `RBaseGates.rowAll sAll`)와 확인 다섯(`hl_check`, `hw_check`, `sq3_check`, `dns_rows_check`, `tables_facts`)이다.
     - `StrongHuman`은 363곳이다. 흑 세 칸마다 `RBaseGates.rowAll transCheck` 블록 하나(`t_abc` … `t_hij`, 120개), 흑 세 칸과 차례마다 `tally`의 값 블록 하나(`k_abc_first` … `k_hij_second`, 240개), 확인 셋(`triples_nodup`, `allBoards_length`, `start_check`)이다.
     - `tally` 블록마다 세 값의 합은 35(흑 세 칸 하나와 차례 하나의 살아 있는 국면 수)여야 하고, 240블록의 합은 장 9.2절 표의 합(4,880, 1,700, 1,820)이어야 한다. 장의 표는 행과 열의 합도 맞아야 한다. 블록의 값이 정의의 값이라는 것은 커널이 계산한다.
   - 그 밖의 확인:
     - 주요 정리의 진술(`SDefense` 여덟, `StrongHuman` 열여섯), 정리 목록과 정의 목록이 정해진 것과 같은지 본다.
     - 장의 진술을 싣는 정의의 본문을 본다. `SDefense`는 `sCheck`, `dnsCheck`, `sAll`, `sdGray`, `hlBoards`, `dnsPairs`, `isS`, `kindOf`, `hwBoards`, `hwMoves`, `sMove`이고, `StrongHuman`은 6.1절의 `winA` … `lossAt`(`lossE` 포함), `W`, `L`, `Wp`, `Lp`, `Zp`, `allowed`, `transCheck`, `boardsTurn`, `boardsOf`, `step`, `tally`, `allBoards`, `starts`다. `sCheck`는 2.5절 정리 S-DIRECT의 네 경우(W0, Q, H_L, 규칙의 닫힘)와 하나씩 맞는다.
     - `spRule`이 앞 장의 `RStartCentral.spRule`과 정확히 bej 줄만 다르고, 그 줄이 장 2.2절의 바꾼 줄(회색이 cfg이면 e→a, 아니면 be→eh)인지 본다. `nineShapes`가 규칙의 아홉 꼴이고, `sMove`가 받친 흑에는 첫 d-틀의 BR3, 아니면 첫 e-틀의 SP를 두는지도 본다.
   - 장의 표를 읽어 모듈의 행과 순서까지 같은지 본다. 2.5절의 H_L 셋, 3절의 SQ3, 4절의 SD1–SD6, 4.4절 H_W의 i→h, 5절의 DS1–DS10이다. 수 표기(예: fj→bf)의 출발 칸과 도착 칸이 칸 집합의 변화와 맞는지, 도착 열의 국면과 맞는지도 본다. 표기가 기하로 가능한 수인지는 보지 않는다. 합법성은 Lean이 실제 합법 수에서 확인한다.
   - 9.3절의 표(흑의 일곱 수와 회색의 답)가 [예제](fixtures.py)의 행(`START_ROWS`)과 같은지 본다.
   - 장 10절 대응표의 DS1–DS10 순서(DS02, DS05, …)가 예제 `old_names`가 옛 `dnsRows`를 읽는 순서와 같은지 본다.
   - 장 12절이 백틱으로 부르는 Lean 이름이 모두 두 모듈, 쓰는 모듈, 대조에 부르는 옛 모듈의 선언이거나, `formal/` 아래 실제 모듈 이름인지 본다.
   - 고칠 수 없는 파일이 그대로인지 본다.
     - 단위 1의 `EBDefense.lean`과 그 장, 앞 단위의 `RBaseGates.lean`, `RStartCentral.lean`, `RStartOuter.lean`, `LowerHuman.lean`과 그 장 셋, 대조와 예제가 부르는 옛 모듈(`StrongSolution`, `StructuralClasses`, `StructuralClassBridge`, `StructuralSDefense`, `StructuralChapter`, `StructuralProse`, `StructuralEDirect`, `StructuralDNB`), 라이브러리 뿌리 `formal/Abalone.lean`은 고정된 SHA-256과 같아야 한다.
     - `proofs/` 전체(파일 79개)는 경로와 내용을 묶은 해시 하나로 본다.
   - 두 모듈의 해시(`MODULE_SHA`)와 장 전체의 해시(`CHAPTER_SHA`)를 검수 반영 뒤에 고정했다.
   - `--static-only`는 여기서 끝난다.
2. **Lean 버전 확인과 엄격 빌드.** `Abalone.StrongHuman`(그래서 `Abalone.SDefense`도)과 예제·대조가 부르는 옛 모듈을 모듈 이름으로 빌드한다. 2026-11-30부터 뿌리 `formal/Abalone.lean`이 두 모듈을 import한다([v2_library](../v2_library/README.ko.md)). 이 검사기는 그대로 모듈 이름으로 빌드하고, 기록은 편입 전의 실행이다.
3. **의존성과 공리**([deps.lean](deps.lean))
   - 두 모듈의 모든 정리에 대해, 닿는 상수 전체의 모듈 목록과 공리를 낸다. 정해진 정리가 모두 보고되어야 하고, 그 밖의 보고는 Lean이 스스로 만든 선언뿐이어야 한다. 이 보조 선언도 같은 검사를 받는다.
   - 허용 모듈은 단위 1의 21개(앞 단위의 열 개, 색교환과 그것이 기대는 규칙 동치·수 명세, `EBDefense`)와 이 두 모듈이다. `AbstractGame`의 범용 모듈(`DrawClosure` 등)은 따로 세지 않는다.
   - `RSource`에서 닿는 상수는 실제 합법 수의 목록과 그 성질뿐이어야 한다: `RSource.targets`, `RSource.mem_targets_iff`와 Lean이 만든 보조 선언 셋. 보고의 마지막 칸이 이 목록이다.
   - 다음 상수에는 닿지 않아야 한다.
     - R 출발: `RSource.admitted`, `RSource.Source`, `RSource.protectedSource`.
     - R의 비패: `RColorNonloss.protected_nonloss`, `RWhole.nonloss`, `RStartOuter.nonloss`, `RStartCentral.nonloss`, `RFoundation.nonloss`.
     - 옛 강한 해결 `StrongSolution.strong_solution`, `StrongSolution.counts`, 단계 표 `LevelCheck.wlev`, `LevelCheck.llev`, 옛 구조 판정 `StructuralWin.W`, `StructuralWin.L`, `StructuralClasses.sWin`, `StructuralClasses.sLoss`.
     - 옛 S·E·B 증명: `StructuralSDefense.draw_prose`, `StructuralSDefense.current_nonloss`, `StructuralEDirect.kE`, `StructuralDNB.dn_b`.
   - 금지 모듈은 R의 옛 비패와 R 출발, 탐색, 단계·거리 표, 옛 강한 해결, `Structural…`, `BoardSymmetry`, `Lower…`다.
   - 공리는 표준 셋(`propext`, `Classical.choice`, `Quot.sound`)뿐이어야 한다.
   - 옛 증명 `StrongSolution.strong_solution`과 `StructuralSDefense.draw_prose`를 대조군으로 둔다. 같은 보고가 둘을 자기 자신과 자기 모듈이 아닌 금지 상수와 금지 모듈로 잡아야 한다.
     - `StrongSolution.strong_solution`: 상수 `LevelCheck.wlev`, `LevelCheck.llev`, `StructuralWin.W`, `StructuralWin.L`, 모듈 `LevelCheck`, `LevelTable`, `StructuralWin`.
     - `StructuralSDefense.draw_prose`: 상수 `RColorNonloss.protected_nonloss`, `RSource.protectedSource`, `RSource.Source`, `RSource.admitted`, `RFoundation.nonloss`, 모듈 `RWholeComplete`, `StructuralProse`, `UpperSearch`.
4. **[예제](fixtures.py)**: 참 예제 다섯과 거부되어야 할 예제 열넷(거짓 주장 열둘, 정리보다 센 상한 둘).
   - `chapter_tables`: 장의 표와 닫힘, 정리의 진술을 본다.
     - 3절: SQ0–SQ3이 Q이고 회색의 수가 2, 6, 6, 6이다. Q 진입 표의 다섯 수가 실제 수이고 도착이 Q이며 출발이 W다.
     - 4절: H_L 셋의 흑 수가 9, 9, 6이고, SD1–SD6의 도착(흑 차례)이 Q다. `sdRows`의 도착이 그 여섯 국면이다. SD4가 단위 1 `keGray`의 H_L 행과 같다. 이 예제는 옛 모듈을 import하지 않는다.
     - 4.4절: H_W의 i→h 도착을 색교환한 `cfj/aeh;흑`이 H_L이다.
     - 2.2절: 바꾼 줄이 `bej/cfg`에서 e→a로 `abj/cfg;회`에 가고, 그것이 닫힘이다.
     - 5절: DS1–DS10의 도착이 장의 순서대로 세 H_L이다.
     - 9.3절: 표준 시작에서 흑의 규칙 수 j→f(`eMove`)가 닫힘이다(`eGood`). 흑의 실제 수는 일곱이고, 각 수 뒤 장의 표의 회색 답(`grayAnswer`)이 회색의 닫힘에 든다. 정리 `start_draw`(직접 계산)와 함께 본다.
     - `W_win`, `L_win`, `start_draw`의 진술.
   - `old_rule`: S의 흑 차례 840국면에서 바꾼 규칙의 `sMove`와 `RStartCentral.spRule`을 쓴 `sMove`가 정확히 `bej/cfg`의 네 사본에서만 다르다. 그 넷에서 옛 줄의 도착은 닫힘이 아니고 새 줄은 닫힘이다. 이 예제만 `RStartCentral`을 import한다.
   - `old_wl`: 살아 있는 모든 국면에서 새 W, L이 옛 강한 해결의 W, L(`StructuralWin.W`, `StructuralWin.L`)과 같고, 그것이 옛 구조 판정 `StructuralClasses.sWin`, `sLoss`와 같다. 두 강한 해결(`StrongHuman.strong_solution`, `StrongSolution.strong_solution`)과 옛 다리 정리에서 나오는 증명이고, 계산하지 않는다. 새 Z(`Zp`)가 어느 쪽도 유한 승리가 없는 살아 있는 국면이라는 것(`new_Z`)도 보인다. 장 9.1절의 따름정리(세 집합이 게임 이론의 승, 패, 무)를 옛 Lean과 맞춘 것이다. 이 예제는 옛 모듈 `StrongSolution`, `StructuralClassBridge`를 import한다.
   - `old_names`: H_L이 옛 F60, F68, F69(`StructuralChapter.deepLosses`)의 흑 차례 사본, H_W가 F70(`StructuralChapter.deepWinS`)의 흑 차례 사본이다. DS1–DS10이 옛 `StructuralProse.dnsRows`의 DS02, DS05, DS04, DS03, DS06, DS01, DS08, DS07, DS09, DS10(장 10절의 순서)이고, 네 틀 사본이 옛 쌍 가운데 흑 차례인 것과 같다. 이 예제는 옛 모듈 `StructuralProse`(그 아래 `StructuralChapter`)를 import한다.
   - `negations`: 아래 거짓 주장의 계산이 실제로 `false`임을 Lean에서 증명한다.
   - 거부 예제 열넷. 거짓 주장 열둘은 `decide +kernel`이 거짓임을 증명해야(`proved that the proposition … is false`), 상한 둘은 타입 검사가 실패해야(`type mismatch`) 통과한다.
     - 2.2절: 바꾸지 않은 SP 줄 be→eh의 도착 `ehj/cfg;회`가 닫힘이라는 주장.
     - 4절: H_L이 S-DIRECT의 닫힘(`sGood`)이라는 주장, H_L 목록에서 `aeh/cfj`를 빼도 S-DIRECT가 선다는 주장, SD2를 뺀 회색 표로 H_L이 진다는 주장, H_L을 예산 2(11 ply)로. SD2(`aeh/cfj`의 e→d)는 상하로 자기 자신이다. SD3은 SD1의, SD6은 SD5의 상하 사본이라서, 그 하나를 빼도 네 틀로 펼친 표는 그대로다(처음 고른 "SD3을 뺀 표"는 실제로 참이어서 바꿨다).
     - 2.1절: BR2 봉쇄 `ade/bcf;흑`이 Q가 아니라는 주장.
     - 5절: DN-S에서 H_W를 빼도(DS1의 `bfj/aeh;흑`에서) W0나 W1이 있거나 H_L로 가는 수가 없다는 주장.
     - 6.1절: K_E에 E의 Z 국면 `aci/bdj;흑`의 궤도를 더한 L_E도 DN을 만족한다는 주장. 그 직전 `aci/bdg;회`(g→j)는 W가 아니다.
     - 9.2절: 흑 a, e, f·회색 차례 블록의 (W, L, Z) = (5, 30, 0)을 하나씩 바꾼 주장 셋.
     - 9.3절: 표준 시작 `cgj/adh;흑`이 W라는 주장.
     - 상한: W를 14 ply로, L을 13 ply로. 거짓 주장이 아니라 정리(`W_win` 15, `L_win` 14)보다 센 진술이고, 타입 검사가 실패해야 한다.
   - Boolean 거짓 주장 가운데 Python 거울(`.review/s_strong_20261128/claims.py`, 구조적 W/L은 `s3.py`)로 표현되는 열 개(바꾸지 않은 줄, H_L의 닫힘, `aeh/cfj` 없는 S-DIRECT, 봉쇄, H_W 없는 DN-S, 넓힌 L_E의 직전, 표준 시작의 일곱, 그리고 `s12_blocks.json`의 블록 개수를 바꾼 셋)는 Lean보다 먼저 거울에서 거짓임을 확인했다. SD2 없는 표와 예산 2는 거울에 없다. 모든 주장이 false라는 것은 `negations`가 Lean에서 증명한다.
5. **두 모듈의 커널 재검사** `leanchecker Abalone.SDefense`, `leanchecker Abalone.StrongHuman`. `--skip-replay`를 주면 건너뛰고, 기록의 상태는 `PASS_WITHOUT_REPLAY`가 된다. 라이브러리 전체의 재검사(`leanchecker Abalone`)는 이 검사기가 돌리지 않는다.

```bash
python -X utf8 -B verification/s_strong/check.py --lake <lake 경로> --output .review/NEW-s-strong
```

Lean은 `LEAN_NUM_THREADS=1`, 낮은 우선순위로 돈다. 단계마다 출력은 출력 폴더의 `.log` 파일로 가고, `EXECUTIONS.json`은 단계가 끝날 때마다 다시 쓴다. `StrongHuman`의 엄격 빌드는 시험 빌드에서 6,896초(약 1시간 55분), 메모리 최대 9.53 GB였다. 커널 재검사의 시간과 메모리는 기록 절에 있다. 감시 상한 14 GB 아래에서 돌린다.

## 이 검사가 말하지 않는 것

- 장의 손 증명(2.1–2.4절의 33배치 분류, 3–4절의 수 목록과 "수가 이것이 전부"의 논증, 5절의 역이동 열거, 1.2절의 밀어내기 논증)을 Lean이 따로 옮기지 않는다. Lean은 상대의 실제 합법 수를 모두 계산하고, 이기거나 지키는 쪽은 규칙이나 표의 수 하나만 둔다.
- Lean의 S-DIRECT는 도착이 닫힘(W1의 도착, 기초, 높이 3 이하의 문)이라는 데까지다. 11절의 도착 분류(기초 298, 문 94)는 측정이다.
- 9.2절 표의 부류별 개수와 손 계산은 Lean이 세지 않는다. Lean이 세는 것은 합이다.
- 11절의 측정(엔진 값, 거리, 비용)은 검사하지 않는다. 6.2절의 상한(W 15, L 14)은 Lean의 진술이지만, 엔진의 최댓값(W 11, L 12)과 정확한 12 ply 상한은 이 단위의 목표가 아니다.
- 옛 국면 이름 가운데 SQ0–SQ3(옛 구조적 W/L 2절), SI1–SI6, SS1–SS7(S-CURRENT)은 장 10절의 대응표에만 있고 예제로 확인하지 않는다. 예제가 확인하는 옛 이름은 F60, F68, F69, F70과 DS01–DS10이다.
- 앞 단위와 단위 1의 정리(W0, W1, 기초, 문, E와 B의 결과)는 해시로 고정한 모듈을 쓸 뿐, 그 커널 블록을 다시 재검사하지 않는다(`leanchecker`는 두 모듈의 선언만 본다).

## 기록

- [records/EXECUTIONS.json](records/EXECUTIONS.json): 2026-11-28 전체 검사, `PASS`. 검수를 반영하고 `MODULE_SHA`, `CHAPTER_SHA`를 고정한 뒤의 `check.py`로 돌렸다.
  - 의존성과 공리: 선언 1,130개(정리와 Lean이 만든 보조 선언)가 허용 모듈 23개와 표준 공리 셋만 쓴다. 금지 상수에는 하나도 닿지 않는다. `RSource`에서는 허용 목록의 다섯 상수에만 닿는다.
  - 대조군 둘은 자기 자신과 자기 모듈이 아닌 것으로 잡혔다.
    - `StrongSolution.strong_solution`: 상수 `LevelCheck.wlev`, `LevelCheck.llev`, `StructuralWin.W`, `StructuralWin.L`, 모듈 `LevelCheck`, `LevelTable`, `StructuralWin` 등.
    - `StructuralSDefense.draw_prose`: 상수 `RColorNonloss.protected_nonloss`, `RFoundation.nonloss`, `RSource.Source`, `RSource.admitted`, `RSource.protectedSource`, `RWhole.nonloss` 등, 모듈 `RWholeComplete`, `StructuralProse`, `UpperSearch` 등.
  - 예제 19개: 참 5, 거부 14(거짓 주장 12, 정리보다 센 상한 2). 기록의 `false_claims_rejected`는 이 거부 14개를 센 값이다.
  - `leanchecker Abalone.SDefense`: 315초. `leanchecker Abalone.StrongHuman`: 6,888초.
  - 전체 7,681초, 메모리 최대 9.30 GB였다(감시 상한 14 GB).
- 이 실행의 엄격 빌드 단계는 1초였다. 같은 소스의 모듈을 앞서 빌드해 두었기 때문이다(`SDefense` 317초, 메모리 최대 2.48 GB, `StrongHuman` 6,896초, 메모리 최대 9.53 GB). 그 뒤 두 모듈은 바뀌지 않았다.
- 그 뒤 장의 상태 줄(3행)을 정리해 장의 해시가 바뀌었다. `CHAPTER_SHA`를 다시 고정한 뒤 `--static-only`를 돌려 통과했다(2026-11-29). 전체 검사는 다시 돌리지 않았다. 그래서 `EXECUTIONS.json` 안의 해시 가운데 장과 `check.py`의 것만 지금 파일과 다르다. 두 Lean 모듈, `fixtures.py`, `deps.lean`은 기록과 바이트가 같다.
- 검수 기록: [records/DOC_REVIEW.ko.md](records/DOC_REVIEW.ko.md).
