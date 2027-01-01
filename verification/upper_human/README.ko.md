# 거리 12의 상한 검사: 사람용 장의 Lean 대응 (2026-11-29)

설명은 [거리 12의 상한](../../proofs_v2/DISTANCE_UPPER.ko.md) 12절과 [목표 계약](../../docs/DISTANCE_UPPER_V2_GOAL.ko.md)에 있다. Lean 모듈은 [`formal/Abalone/UpperHuman.lean`](../../formal/Abalone/UpperHuman.lean)이다. 앞 단위의 검사기는 [s_strong](../s_strong/README.ko.md)이다. [check.py](check.py)는 다음을 차례로 돌린다.

1. **정적 확인**
   - 모듈의 소스(주석 제외)를 본다.
     - 금지된 지름길(`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `debug.skipKernelTC`)이 없어야 한다.
     - R 출발(`admitted`, `protectedSource`, `RSource.Source`), R의 비패(`protected_nonloss`, `RWhole`, `RStart…`, `RFoundation`), 옛 강한 해결(`StrongSolution`), 단계·거리 표, 탐색, 옛 하한(`LowerDodge`, `LowerPrincipal`), 옛 최대 12(`MaximumTwelve`), 옛 증명(`Structural…`, `BoardSymmetry`)의 이름이 없어야 한다. 하한 장의 `LowerHuman`은 쓴다.
     - import는 `Abalone.StrongHuman`, `Abalone.LowerHuman` 둘이어야 한다.
   - 커널 계산(`decide +kernel`)의 목록과 식을 본다. 133곳이다.
     - 블록 120개(`k_abc` … `k_hij`, 흑 세 칸마다 `RBaseGates.rowAll upAll`)다.
     - 표 확인 13개(`small_q_check`, `qstar_check`, `bx_within_check`, `sd_q_check`, `hl_within_check`, `hw_within_check`, `qp_check`, `nx_check`, `eb_check`, `qe_check`, `bypass_qe`, `tables_facts`, `roots_L`)다. 식은 [check.py](check.py)의 `U_CHECKS`에 고정했다.
   - 그 밖의 확인:
     - 정리 목록(블록 포함 185개), 정의 목록(34개), 정리 52개의 진술이 정해진 것과 같은지 본다. 주요 정리 33개와 보조 정리 19개다. 보조 정리는 `w0_one`, 블록을 국면 하나에서 읽는 여섯(`up_at`, `slow_at`, `q8_at`, `wq_at`, `nx_at`, `eb_at`), 두 예산의 산술 여덟(`nine_le_budgetS` … `budgetN_in`), `winLow_within`, `lossLow_ten`, `lossMid_within`, `winner_unique`다. 블록 120개와 표 확인 13개는 위에서 식으로 고정했으므로, 진술이 고정되지 않은 정리는 없다(120 + 13 + 52 = 185).
     - 모듈의 뼈대를 본다.
       - 정리, 정의, `set_option maxRecDepth 100000 in`이 아닌 최상위 줄은 정해진 열한 줄(`import` 둘, `namespace`, `open` 둘, `section`, `variable`, `include`, `omit`, `end` 둘)과 순서까지 같아야 한다. `private def`, `instance`, `example`, `run_cmd`, 다른 `open`이 끼면 실패한다.
       - `set_option maxRecDepth 100000 in`은 커널 확인 133개와 `check_all` 앞에만 있어야 한다.
       - `section` 안의 정리는 정해진 열둘이고, `omit live turn in`은 `lossB_two` 앞에만 있어야 한다.
     - 모든 정의 34개의 본문을 본다. 장의 진술을 싣는 `closeIn`, `winIn`, `quietIn`, `slowIn`, `slowOk`, `q8Ok`, `wqOk`, `nxOk`, `ebOk`, `upAll`, `budgetS`, `budgetN`, 표(`smallQ`, `slowShapes`, `qStarBoards`, `bxSeven`, `sdQ`, `hwTable`, `xStarBoards`, `qpRows`, `tBoards`, `nxRows`, `ebRows`, `bypassRows`, `qeRows`)와 `AllWinsWithin`이 그 안에 있다.
     - `AllWinsWithin`의 본문이 옛 `MaximumTwelve.AllWinsWithin`의 본문과 공백을 빼고 같은지 본다.
   - 장의 표를 읽어 모듈의 행과 순서까지 같은지 본다. 수 표기(예: fj→bf)의 출발 칸과 도착 칸이 칸 집합의 변화와 맞는지도 본다. 표기가 기하로 가능한 수인지는 보지 않는다. 합법성은 Lean이 실제 합법 수에서 확인한다.
     - 1.2절: 작은 Q 일곱과 그 q가 `smallQ`와 같다. BX7이 단위 1의 `bx7Boards`다.
     - 2절: 보조정리의 세 모양이 `slowShapes`의 행과 같고, `afg`의 행에만 상대의 b, c가 붙는다. `slowIn`이 그 표를 읽는다. 네 틀 표의 열 단어가 세 모양의 네 틀 사본이다. 틀은 `RGeometry.frameCell`에서 읽고, 그것이 S 장 0절의 표기(좌우, 상하, 반바퀴)와 같은지도 본다.
     - 3절: 29배치 표가 S 장 2.3절·2.4절의 배치(BR2 봉쇄 11, N0 18)와 같다. 흑이 여럿인 행은 회색 칸을 흑마다 ` / `로 나눠 읽는다. 굵은 셋이 정확히 회색이 열 단어인 배치다. 배치 수 11, 18, 29와 국면 100, 세 배치의 두 궤도와 8국면, 나머지 26을 계산과 맞춘다. Q*(`afg/cej;회`의 색교환)가 `qStarBoards`의 행이다.
     - 4절: BX1–BX6이 단위 1의 `bxRows`와 같고, BX1·BX5의 둘째 수도 `bxRows`의 뒤 둘과 같다. 장의 상한이 9와 7뿐이고, 7인 행이 `bxSeven`이며, 9, 7, 2가 `bx_within_check`의 예산이고 `bx_nine`, `bx_seven`, `bx7_two`의 진술이다.
     - 5.1절: SD1–SD6이 앞 장의 `sdRows`, 출발이 `hlRows`, q가 `sdQ`와 같고, 회색의 상한이 q + 1이다. 사본 표기(`bej/afg`를 반바퀴로 등)를 틀로 계산해 맞춘다. 10, 8, 9가 `hl_within_check`, `hw_within_check`의 예산이고 `hl_ten`, `hl_eight`, `hw_nine`의 진술이다. H_W의 i→h가 앞 장의 `hwMoves`이고, 그 도착이 `aeh/cfj;흑`을 색교환하고 좌우로 옮긴 것이다.
     - 5.2절: X*가 `xStarBoards`, QP1·QP2가 `qpRows`다. QP1의 근거는 W0, QP2는 X*의 좌우 사본이다. 보조정리 W9의 9, 11이 `budgetS`다.
     - 6절: T1·T2가 `tBoards`, NX1–NX4가 `nxRows`다. 상하 사본과 색교환(NX1, NX2가 T1, T2)을 계산해 맞춘다. 보조정리의 11, 10, 12가 `winN_eleven`과 `budgetN`이다.
     - 7.1절: EB1–EB3이 `ebRows`, `bypassRows`다. QE1–QE3의 14수와 증거(E/C)가 `qeRows`와 같고, QE 국면이 우회의 도착이다. 보조정리의 11, 12가 `winE_eleven`, `ke_twelve`의 진술이다.
     - 8절: 부류 표의 W, L이 부류별 정리(`winA_seven`, `StrongHuman.lossA_sound`, `winB_nine`, `lossB_two`, `winS_within`, `lossS_ten`, `winN_eleven`, `lossN_within`, `winE_eleven`, `ke_twelve`)의 진술의 상한이다. 괄호의 "밖" 값은 `budgetS`, `budgetN`의 값이다. 정리 DB-G의 11, 12가 `W_win_eleven`, `L_win_twelve`의 진술이다.
     - 9절: 세 뿌리가 `LowerHuman.h01`–`h03`이고, 앞의 둘이 T1·T2, 셋째가 단위 1 `keRows`의 `ach/gij`의 사본이다.
     - 11절: 7.2절의 증명이 12를 주는 K_E의 국면 수(48)가 단위 1 `keRows`의 네 틀 사본을 두 색으로 센 수다. 측정의 24국면이 T1·T2와 `ach/gij`의 사본을 두 색으로 센 수다. 이 둘 말고 11절의 측정값은 보지 않는다.
     - 12절: import, 12.2절 커널 표의 이름과 q 목록, BX1–BX6과 H_L의 틀 사본 수와 서로 다른 국면 수(24와 20, 12와 8), 12.3절 표의 행 수가 모듈과 같다. `tables_facts`의 길이가 행 수의 네 배다.
   - 장이 표 밖에서 되풀이하는 수, 산문 표의 표기, 12.2절의 서술을 모듈과 맞춘다. 수는 한쪽은 장에서, 다른 쪽은 모듈의 진술, 정의, 커널 식에서 읽는다.
     - 밀어내기 표기(xy⇒z)는 S 장 0절의 밀어내기 표(14쌍)에 있어야 한다. 1.2절의 답, 4절의 BX1 중간 표, 5.2절의 QP1, 7.1절의 QE 증거에서 본다.
     - 0절: 결과 표의 모든 수가 모듈에서 읽은 값이다. 느린 C1의 9는 `slowOk`의 식, Q8의 8과 10은 `q8`의 진술과 `qstar_check`의 식, 나머지는 부류별 정리의 진술과 `budgetS`, `budgetN`, `maximum_twelve`의 진술이다.
     - 1.2절: SQ1의 사본이 적힌 틀(상하)의 사본이다. 표의 모든 답을 읽는다. W0는 이기는 쪽의 쌍이 표의 밀어내기이고, W1은 수 뒤 이기는 쪽이 e, f를 가지며 적힌 비용이 셋째 칸의 비용 + 2다. q는 1 + (답의 비용 가운데 가장 큰 것)이다. `bce/aij;회` 비고의 수, 도착, 셋째 칸, 비용 5, q 6이 서로 맞고 예제의 값(`BCE_Q`)과 같다.
     - 2절: `adf` 비고의 후보 수(셋)와 각 후보(수, 도착, 셋째 칸, 비용)가 맞고 모두 9보다 싸다. b = 9가 되는 상대의 칸(b, c, h)이 예제의 값(`ADF_SLOW`)과 같다.
     - 3절: 보조정리 Q8의 8, 10. H_L이 Q가 아님을 보이는 세 줄의 출발이 앞 장의 `hlRows`이고, 수가 S 장 4절 SD 표의 "남는 수"이며, 도착이 수와 맞고 예제의 행(`HL_OUT`)과 같다.
     - 4절: BX2, BX3, BX4, BX6 도착의 q가 `smallQ`의 값이고 상한이 q + 1이다. BX1 중간 표의 회색 수가 여덟이고 겹치지 않는다. 각 행의 답(W0, W1의 도착·셋째 칸·비용, Q로 가는 수와 그 q)과 상한이 맞는다. 합 1 + 1 + 7 = 9가 표의 가장 큰 상한에서 나오고 `bx_within_check`의 예산이다.
     - 5.1절: SD 표가 부르는 사본마다 틀이 붙어 있고, SQ 이름이 S 장 4절의 같은 행에 있다. 세 합(1 + max(1, 3, 7, 3) = 8, 1 + 9 = 10, H_W의 8과 9)이 표의 상한에서 나오고 `hl_within_check`, `hw_within_check`의 예산이다.
     - 5.2절·5.3절: QP1의 W0가 표의 밀어내기다. 보조정리 (S의 상한)의 9, 11, 10이 `budgetS`와 `lossS_ten`이다.
     - 7.1절·7.2절: QE1–QE3의 증거 14개를 읽는다. E는 회색의 쌍이 흑 수 뒤의 흑 구슬을 내보내는 표의 밀어내기이고, C는 회색 수 뒤 회색이 e, f를 가진다. 7.2절의 7, 11, 11과 12가 `winA_seven`, `winN_eleven`, `winE_eleven`, `ke_twelve`의 진술이다.
     - 8절·9절: 정리 DB-G의 증명 순서(A, B, S, N, E의 W, E의 L)가 모듈에 부류별 정리가 놓인 순서다. 9절의 24국면이 11절의 수와 같다.
     - 12.1절: `budgetS`, `budgetN`의 값.
     - 12.2절: 커널 표의 행이 표 확인 13개와 블록이다. 예산(9, 2, 7 / 10, 8 / 9 / 11)과 Q*의 q(10이고 9는 아님)가 커널 식과 같다. "결론" 칸의 정리 이름이 모듈에서 그 확인을 부르는 정리와 정확히 같다(부르는 정리가 없으면 정리 이름도 없어야 한다). 쓰이지 않는 확인 여덟과 다른 정리에 쓰이지 않는 정리 셋의 목록이 모듈에서 센 것과 같다. 여기서 "쓴다"는 선언의 본문에 이름이 나온다는 뜻이다. Lean의 의존성 보고(3단계)와는 다른 확인이다.
     - 12.2절(이어서): X*의 항목 수와 국면 수(넷, 둘), `tables_facts`의 길이(4 + 24, QE의 수), 증명 경로의 수(`lossA_sound` 8, BX7 2, `q8` 8, `quiet_lost` 10과 11, 도착 9 이하, `W_win_eleven` 뒤 12)가 진술과 같다. 12.3절: `afg`의 조건(상대 b, c)이 `slowShapes`의 행이다.
     - 12절이 모듈의 정의 34개, 진술을 고정한 정리 52개, 표 확인 13개를 백틱으로 부른다. 부르지 않는 것은 정해진 열넷(블록을 국면 하나에서 읽는 여섯, 예산의 산술 여덟)뿐이어야 한다.
   - 2절의 네 틀 표, 3절의 29배치와 굵은 셋, 4절의 BX 표, 5.1절의 SD 부류가 [예제](fixtures.py)의 행(`TEN_WORDS`, `Q29`, `SLOW3`, `BX_ROWS`, `SD_KINDS`)과 같은지 본다. 위의 `BCE_Q`, `ADF_SLOW`, `HL_OUT`도 같은 방식이다. 장에 적힌 값과 Lean이 예제에서 확인하는 값이 같은 값이 되게 한다.
   - 장 12절이 백틱으로 부르는 Lean 이름이 모두 모듈, 쓰는 모듈, 대조에 부르는 옛 모듈의 선언이거나, `formal/` 아래 실제 모듈 이름인지 본다. 칸 단어(`adf` 등), 정의의 인자 이름(`ms`), 측정 스크립트의 파일 이름(`u9.py`)은 Lean 이름으로 세지 않는다.
   - 고칠 수 없는 파일이 그대로인지 본다.
     - 단위 1의 `EBDefense.lean`과 그 장, 앞 단위들의 `RBaseGates.lean`, `RStartCentral.lean`, `RStartOuter.lean`, `LowerHuman.lean`, `SDefense.lean`, `StrongHuman.lean`과 그 장 넷, 대조와 예제가 부르는 옛 모듈(`StrongSolution`, `StructuralClasses`, `StructuralClassBridge`, `StructuralSDefense`, `StructuralChapter`, `StructuralProse`, `StructuralEDirect`, `StructuralDNB`, `MaximumTwelve`), 라이브러리 뿌리 `formal/Abalone.lean`은 고정된 SHA-256과 같아야 한다.
     - `proofs/` 전체(파일 79개)는 경로와 내용을 묶은 해시 하나로 본다.
   - 모듈의 해시(`MODULE_SHA`)와 장 전체의 해시(`CHAPTER_SHA`)도 고정했다. 검수를 반영한 뒤의 값이다.
   - `--static-only`는 여기서 끝난다.
2. **Lean 버전 확인과 엄격 빌드.** `Abalone.UpperHuman`과 예제·대조가 부르는 옛 모듈(`StructuralChapter`, `MaximumTwelve`, `StructuralClasses`)을 모듈 이름으로 빌드한다. 2026-11-30부터 뿌리 `formal/Abalone.lean`이 이 모듈을 import한다([v2_library](../v2_library/README.ko.md)). 이 검사기는 그대로 모듈 이름으로 빌드하고, 기록은 편입 전의 실행이다.
3. **의존성과 공리**([deps.lean](deps.lean))
   - 모듈의 모든 정리에 대해, 닿는 상수 전체의 모듈 목록과 공리를 낸다. 정해진 정리가 모두 보고되어야 하고, 그 밖의 보고는 Lean이 스스로 만든 선언뿐이어야 한다. 이 보조 선언도 같은 검사를 받는다.
   - 허용 모듈은 앞 단위의 23개, `LowerHuman`, 이 모듈이다. `AbstractGame`의 범용 모듈은 따로 세지 않는다.
   - `RSource`에서 닿는 상수는 실제 합법 수의 목록과 그 성질뿐이어야 한다: `RSource.targets`, `RSource.mem_targets_iff`와 Lean이 만든 보조 선언 셋. 보고의 마지막 칸이 이 목록이다.
   - 다음 상수에는 닿지 않아야 한다.
     - R 출발: `RSource.admitted`, `RSource.Source`, `RSource.protectedSource`.
     - R의 비패: `RColorNonloss.protected_nonloss`, `RWhole.nonloss`, `RStartOuter.nonloss`, `RStartCentral.nonloss`, `RFoundation.nonloss`.
     - 옛 강한 해결 `StrongSolution.strong_solution`, `StrongSolution.counts`, `StrongSolution.posOf`, 단계 표 `LevelCheck.wlev`, `LevelCheck.llev`, 옛 구조 판정 `StructuralWin.W`, `StructuralWin.L`, `StructuralClasses.sWin`, `StructuralClasses.sLoss`, `StructuralClasses.dbg_win`, `StructuralClasses.dbg_loss`.
     - 옛 S·E·B 증명: `StructuralSDefense.draw_prose`, `StructuralSDefense.current_nonloss`, `StructuralEDirect.kE`, `StructuralDNB.dn_b`.
     - 옛 DB-G: `StructuralChapter.Won`, `qLe`, `slowShape`, `qStar`, `xStar`, `longLosses`, `qpRows`, `nxRows`, `ebRows`, `bypassRows`, `sixQ`.
     - 탐색 `UpperSearch.twelve`, `UpperSearch.masks`, `UpperSearch.loss_of_mask`, 옛 하한 `LowerDodge.h01_no_eleven`, `LowerDodge.dodge`, `LowerPrincipal.h01_no_eleven`, 옛 최대 12 `MaximumTwelve.AllWinsWithin`, `all_wins_within_twelve`, `twelve_needed`, `maximum_twelve`.
   - 금지 모듈은 R의 옛 비패와 R 출발, 탐색, 단계·거리 표, 옛 강한 해결, `Structural…`, `BoardSymmetry`, `LowerDodge`, `LowerPrincipal`, `MaximumTwelve`다.
   - 공리는 표준 셋(`propext`, `Classical.choice`, `Quot.sound`)뿐이어야 한다.
   - 옛 증명 `MaximumTwelve.maximum_twelve`, `StructuralClasses.dbg_win`, `StructuralClasses.dbg_loss`를 대조군으로 둔다. 같은 보고가 셋을 자기 자신과 자기 모듈이 아닌 금지 상수와 금지 모듈로 잡아야 한다.
     - `MaximumTwelve.maximum_twelve`: 상수 `UpperSearch.twelve`, `UpperSearch.masks`, `UpperSearch.loss_of_mask`, `LowerDodge.h01_no_eleven`, `LowerDodge.dodge`, 모듈 `UpperSearch`, `LowerDodge`, `StructuralWin`.
     - `StructuralClasses.dbg_win`: 상수 `StructuralClasses.sWin`, `StructuralChapter.Won`, `StructuralChapter.qLe`, `StructuralChapter.slowShape`, `StructuralChapter.qStar`, `StrongSolution.posOf`, 모듈 `StructuralChapter`, `StructuralWin`, `StrongSolution`.
     - `StructuralClasses.dbg_loss`: 같은 것에서 `sWin` 대신 `StructuralClasses.sLoss`.
4. **[예제](fixtures.py)**: 참 예제 넷과 거부되어야 할 예제 열아홉(거짓 주장 열일곱, 정리보다 센 상한 둘).
   - `chapter_tables`: 장의 표와 비용, 정리의 진술을 본다.
     - 1.2절: SQ0의 회색 수가 둘이고 각 수 뒤 흑의 b가 5(3은 아님)다. SQ1, 그 상하 사본, BX7은 수가 여섯이고 모든 수 뒤 상대에게 W0가 있다. SQ1의 상하 사본이 `ehi/fgj;회`다. `bce/aij;회`는 `quietIn 6`이 서고 `quietIn 5`는 서지 않는다(표의 8은 상한이다).
     - 2절: 네 틀 표의 열 단어가 `slowShapes`의 네 틀 사본이다. `adf`, `deg`의 사본에서는 `slowIn`이 서고, `afg`의 사본에서는 회색이 b, c의 사본에 있을 때만 선다(b, c 가운데 하나만 있으면 서지 않는다). 흑이 a, d, f인 살아 있는 흑 차례 국면에서 b가 9(`closeIn 9`이고 `closeIn 7`은 아님)이면 회색이 b, c, h다.
     - 3절: H_L의 세 국면(네 틀 사본)은 Q가 아니다. 장의 세 수(h→d, a→d, h→i)가 실제 수이고, 그 뒤 회색에게 W0도 W1도 없다. 29배치(네 틀 100국면)가 S의 흑 차례이고 Q다. 세 배치는 8국면이고, `cej/afg`, `cej/fgh`의 사본은 Q*, `bej/afg`의 사본은 Q*가 아니며 q ≤ 8이다. 나머지 26배치의 사본도 Q*가 아니고 q ≤ 8이다.
     - 4절: BX1–BX6의 흑 수가 실제 수이고 장의 도착으로 간다. BX2, BX3, BX4, BX6의 도착이 작은 Q다. BX1·BX5의 중간 국면에서 회색의 수가 여덟이다.
     - 5.1절: SD1–SD6 도착의 부류가 장의 열(S, N, S, S, S, S)과 같고, SD4–SD6의 도착이 Q*가 아니다. SD5, SD6의 도착이 `bej/afg;흑`의 반바퀴, 좌우 사본이다. `aeh/cfj;흑`의 흑 수가 아홉이고 그 가운데 여섯 뒤 회색에게 W0가 있다. H_W의 표 수가 i→h다.
     - 5.2절, 6절: QP2가 X*의 좌우 사본이고, NX3, NX4가 NX1, NX2의 상하 사본이다.
     - 9절: 세 뿌리가 `abh/deg;흑`, `ach/deg;흑`, `chj/abd;흑`이고, 셋째가 `ach/gij;흑`의 사본이다.
     - `W_win_eleven`, `L_win_twelve`, `maximum_twelve`, `root_exact`, `slow_c1`, `q8`, `bx_seven`의 진술.
   - `old_tables`: 새 표가 옛 DB-G의 표와 같다. `qpRows`, `nxRows`, `ebRows`, `bypassRows`가 `StructuralChapter`의 같은 이름과 같고, QE1–QE3의 국면과 수의 개수가 `StructuralChapter.sixQ`의 뒤 셋이다. `qStarBoards`, `xStarBoards`, `tBoards`가 옛 `qStar`(색교환), `xStar`, `longLosses`를 담는다. 이 예제만 `StructuralChapter`를 import한다.
   - `old_maximum`: `UpperHuman.AllWinsWithin n`과 `MaximumTwelve.AllWinsWithin n`이 `Iff.rfl`로 같고, 두 `maximum_twelve`의 명제가 `rfl`로 같다. 이 예제만 `MaximumTwelve`를 import한다.
   - `negations`: 아래 거짓 주장의 계산이 실제로 `false`임을 Lean에서 증명한다. 하나를 뺀 변형 확인(`q8With`, `wqWithout`, `nxWithout`, `ebWithout`, `slowOkWith`)이 아무것도 빼지 않으면 모듈의 확인과 같다는 것도 `rfl`로 보인다.
   - 거부 예제 열아홉. 거짓 주장 열일곱은 `decide +kernel`이 거짓임을 증명해야(`proved that the proposition … is false`), 상한 둘은 타입 검사가 실패해야(`type mismatch`) 통과한다.
     - 3절: Q*를 뺀 Q8 확인이 Q* `cej/afg;흑`에서 선다는 주장.
     - 5.2절: QP1을 뺀 W9 확인이 QP1 `bfg/cej;흑`에서, QP2를 뺀 확인이 QP2 `dfg/cej;흑`에서 선다는 주장.
     - 6절: T1을 뺀 확인이 T1에서, T2를 뺀 확인이 T2에서 선다는 주장.
     - 7.1절: EB1을 뺀 확인이 EB1(흑 차례로 읽은 `dgi/abh;흑`)에서 선다는 주장.
     - 2절: `slowShapes`에서 한 행(`adf`, `afg`, `deg`)을 뺀 확인이 그 모양의 b = 9 국면(`adf/bch;흑`, `afg/bcj;흑`, `deg/bch;흑`)에서 선다는 주장 셋.
     - 예산: BX1을 8, BX2를 6, H_W를 8, `ace/fgj`를 9, `aeh/cfj`를 7 예산으로, Q*의 q ≤ 9, 우회를 8 예산으로. 우회의 10 예산은 참이라 쓰지 않는다.
     - 7.1절: QE1의 첫 수(h→d)의 증거를 E에서 C로 바꾼 행이 `qeOk`를 통과한다는 주장.
     - 상한: W를 10 ply로, L을 11 ply로. 거짓 주장이 아니라 정리(`W_win_eleven` 11, `L_win_twelve` 12)보다 센 진술이고, 타입 검사가 실패해야 한다.
   - 거짓 주장은 Lean보다 먼저 Python 거울에서 거짓임을 확인했다. 전체 국면에 대한 꼴(Q*·QP·T·EB·느린 모양을 뺀 확인, BX1 8, BX2 6, H_W 8, `ace/fgj` 9, `aeh/cfj` 7, Q*의 q 9)은 `.review/distance_upper_20261129/u9.out`에 있다. 국면 하나에 대한 꼴, 우회 8, 증거를 바꾼 QE 행은 같은 폴더의 `fixtures_try/mirror_claims.py`로 확인했다. 모든 주장이 false라는 것은 `negations`가 Lean에서 증명한다.
5. **모듈의 커널 재검사** `leanchecker Abalone.UpperHuman`. `--skip-replay`를 주면 건너뛰고, 기록의 상태는 `PASS_WITHOUT_REPLAY`가 된다. 라이브러리 전체의 재검사(`leanchecker Abalone`)는 이 검사기가 돌리지 않는다.

```bash
python -X utf8 -B verification/upper_human/check.py --lake <lake 경로> --output .review/NEW-upper-human
```

Lean은 `LEAN_NUM_THREADS=1`, 낮은 우선순위로 돈다. 단계마다 출력은 출력 폴더의 `.log` 파일로 가고, `EXECUTIONS.json`은 단계가 끝날 때마다 다시 쓴다. 검사기는 메모리를 감시하지 않는다. 기록한 실행은 검사기 전체를 바깥의 감시 스크립트(상한 14 GB, git이 무시하는 `.review/`에 있어 저장소에는 없다) 아래에서 돌린 것이다. 지금 소스의 엄격 빌드는 단독으로 618초, 메모리 최대 2.55 GB였다(목표 계약 12절). 전체 검사의 시간과 메모리는 아래 "기록"에 있다.

## 이 검사가 말하지 않는 것

- 장의 손 증명(2절 느린 C1의 역이동 열거, 3절 Q8의 29배치에서 세 배치로 거르는 논증, 5.2절·6절·7.1절의 역이동 열거, 4절·5.1절의 수 목록)을 Lean이 따로 옮기지 않는다. Lean은 모든 살아 있는 국면에서 `upAll`을 계산하고, 장의 표는 그 국면에서 확인한다. 이기는 쪽은 표의 수 하나만 두고, 상대의 실제 합법 수는 모두 본다.
- 3절의 29배치는 예제 `chapter_tables`에서 S의 Q이고 Q*가 아니면 q ≤ 8임을 확인할 뿐, S의 흑 차례 Q가 이 29배치뿐이라는 것(정리 S-DIRECT의 네 갈래)은 Lean이 따로 보이지 않는다. Lean의 Q8은 `q8Ok`로 S의 모든 흑 차례 Q에서 계산한다.
- 1.1절의 b와 q는 Lean에서 값이 아니라 부등식(`closeIn p k`, `quietIn k`)이다. 장의 표에 적은 비용은 상한으로만 확인한다. q가 정확히 그 값이라는 것은 Q*(`qstar_check`, 10이고 9는 아님) 말고는 확인하지 않는다.
- 11절의 측정(엔진 거리, 국면 수, b와 q의 분포)은 검사하지 않는다.
- 9절·11절의 24국면(측정 스크립트의 상한이 12인 L) 모두의 정확한 거리가 12라는 것은 이 단위의 목표가 아니다. Lean이 보이는 것은 세 뿌리(`root_exact`)와 `maximum_twelve`다.
- 앞 단위와 단위 1의 정리(W0, W1, BX, K_E, S와 강한 해결, 하한의 세 뿌리)는 해시로 고정한 모듈을 쓸 뿐, 그 커널 블록을 다시 재검사하지 않는다(`leanchecker`는 이 모듈의 선언만 본다).
- 장의 b는 W0, 두 중앙, W1의 순서로 처음 맞는 것의 비용이고, `closeIn`은 셋 가운데 가장 싼 것을 본다(12.2절). 둘이 같지 않은 국면이 있다는 것, 그 수가 얼마인지는 검사하지 않는다. 상한의 증명에는 `closeIn_sound`만 쓰인다.
- 12.2절의 "거울로 재면 BX6은 예산 7에서도 서고 `afh/deg`는 10이 가장 작다"는 측정이고 검사하지 않는다.
- 12.1절 표에서 정의와 정리가 어느 행(장의 어느 대목)에 놓였는지는 검사하지 않는다. 이름이 12절 어딘가에 있는지와 12.2절 "결론" 칸만 본다.
- 장의 산문 가운데 표, 수, 표기가 아닌 문장(논증의 말, "뿐이다" 같은 한정)은 읽지 않는다. 장 전체의 해시가 바뀌면 실패할 뿐이고, 해시는 그 문장이 옳다는 것을 말하지 않는다. 손 증명의 검토 기록은 [records/DOC_REVIEW.ko.md](records/DOC_REVIEW.ko.md)에 있다.
- 정적 확인의 "쓴다"는 이름의 등장이다. 12.2절의 "쓰이지 않는 확인 여덟"은 이 뜻이고, 정리의 증명이 실제로 닿는 상수는 3단계의 보고가 말한다.

## 기록

- [records/EXECUTIONS.json](records/EXECUTIONS.json): 2026-11-29 전체 검사, `PASS`. 세 검수를 반영하고 `MODULE_SHA`, `CHAPTER_SHA`를 고정한 뒤의 `check.py`로 돌렸다. 기록 안의 해시는 지금의 장, 모듈, `check.py`, `fixtures.py`, `deps.lean`과 같다.
  - 의존성과 공리: 선언 339개(정리 185개와 Lean이 만든 보조 선언)가 허용 모듈 25개와 표준 공리 셋만 쓴다. 금지 상수에는 하나도 닿지 않는다. `RSource`에서는 허용 목록의 다섯 상수에만 닿는다.
  - 대조군 셋은 자기 자신과 자기 모듈이 아닌 것으로 잡혔다.
    - `MaximumTwelve.maximum_twelve`: 상수 `UpperSearch.twelve`, `UpperSearch.masks`, `UpperSearch.loss_of_mask`, `LowerDodge.h01_no_eleven`, `LowerDodge.dodge`, 모듈 `UpperSearch`, `LowerDodge`, `StructuralWin`, `StructuralNamed`.
    - `StructuralClasses.dbg_win`: 상수 `StructuralChapter.Won`, `qLe`, `slowShape`, `qStar`, `xStar`, `longLosses`, `StrongSolution.posOf`, 모듈 `StructuralChapter`, `StructuralChapterCheck`, `StructuralArgument`, `StructuralWin`, `StrongSolution`.
    - `StructuralClasses.dbg_loss`: 위와 같다.
  - 예제 23개: 참 4, 거부 19. 거짓 주장 17은 `proved that the proposition … is false`로, 상한 2는 `Type mismatch`로 거부됐고, 거부 로그마다 오류는 하나다. 기록의 `false_claims_rejected`는 이 거부 19개를 센 값이다.
  - `leanchecker Abalone.UpperHuman`: 576초.
  - 전체 839초, 메모리 최대 5.27 GB였다(바깥 감시 스크립트, 상한 14 GB). 최대는 예제 `chapter_tables`(96초)에서 나왔다. `leanchecker`는 30초마다 잰 값으로 1.32 GB를 넘지 않았다.
- 이 실행의 엄격 빌드 단계는 1초가 안 걸렸다. 같은 소스의 모듈을 앞서 빌드해 두었기 때문이다(618초, 메모리 최대 2.55 GB). 그 뒤 모듈은 바뀌지 않았다.
- 검수 기록: [records/DOC_REVIEW.ko.md](records/DOC_REVIEW.ko.md). 서브에이전트 세 번의 지적 26건과 조치가 있다. 마지막 검수 뒤의 변경은 서브에이전트가 다시 보지 않았다는 것도 거기 적었다.
- 변이 시험: 정적 비교마다 한 곳을 바꾼 입력이 실패하는지 메모리에서 시험했다. 179건(앞의 97, 마지막 검수 뒤에 넣은 비교의 82)이 모두 잡혔다. 스크립트는 `.review/`에 있어 저장소에는 없다.
- 위 실행 때 `formal/Abalone.lean`은 이 모듈을 import하지 않았고, 라이브러리 전체의 빌드와 재검사에 이 모듈이 없었다. 2026-11-30에 뿌리에 넣었고, 라이브러리 전체의 재검사가 이 모듈까지 다시 검사해 통과했다([v2_library](../v2_library/README.ko.md)).
