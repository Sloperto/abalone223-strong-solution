# 빈 중앙과 한 중앙의 방어 검사: 사람용 장의 Lean 대응 (2026-11-28)

설명은 [빈 중앙과 한 중앙의 방어](../../proofs_v2/EB_DEFENSE.ko.md) 7절과 [목표 계약](../../docs/EB_DEFENSE_V2_GOAL.ko.md)에 있다. Lean 모듈은 [`formal/Abalone/EBDefense.lean`](../../formal/Abalone/EBDefense.lean)이다. 앞 단위의 검사기는 [lower_human](../lower_human/README.ko.md)과 [r_brace_gates](../r_brace_gates/README.ko.md)다. [check.py](check.py)는 다음을 차례로 돌린다.

1. **정적 확인**
   - 모듈 소스(주석 제외)를 본다.
     - 금지된 지름길(`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `debug.skipKernelTC`)이 없어야 한다.
     - R 출발(`admitted`, `protectedSource`, `RSource.Source`), R의 비패(`protected_nonloss`, `RWhole`, `RStart…`), 강한 해결, 단계·거리 표, 탐색, 옛 증명(`Structural…`, `Lower…`, `BoardSymmetry`)의 이름이 없어야 한다. 실제 합법 수의 목록 `RSource.targets`는 쓴다.
     - import는 `Abalone.RBaseGates`, `AbstractGame.WinTail`, `AbstractGame.Composition` 셋뿐이어야 한다.
   - 커널 계산(`decide +kernel`)은 128곳뿐이어야 한다. 블록 120개(`k_abc` … `k_hij`, 흑 세 칸마다 `RBaseGates.rowAll allCheck`)와 확인 여덟(`q_check`, `ke_check`, `hl_check`, `bx_check`, `nine_check`, `candidates_exact`, `candidates_split`, `tables_facts`)이다. 각 식과 예산도 정해진 그대로여야 한다.
   - 그 밖의 확인:
     - 주요 정리 열셋의 진술, 정리 목록과 정의 목록이 정해진 것과 같은지 본다.
     - `allCheck`가 네 확인을 묶고, 표(`keMoves`, `bxMoves`, `nineMoves`, `nineGray`, `candidates`, `keBoards`)가 장의 행을 네 틀로 옮긴 것인지 본다.
     - `lineRule`의 두 예외(`abh/dij` h→e, `abj/ghi` j→f)와 기본 ab→ef를 본다.
     - `eeRule`이 앞 장의 `RStartOuter.eeRule`과 정확히 cdj, adh 두 줄만 다르고, 그 두 줄이 장 2.3절의 규칙인지 본다.
   - 장의 표를 읽어 모듈의 행과 순서까지 같은지 본다. 1절 Q 열셋(차례 포함), 2.4절 K_E 표와 H_L의 a→d·fj→bf, 3.1절 열여섯 꼴, 3.2절 BX 표, 3.3절 흑 아홉 줄과 회색 열세 줄이다. 수 표기(예: ae→ei)의 출발 칸과 도착 칸이 칸 집합의 변화와 맞는지도 본다. 표기가 기하로 가능한 수인지는 보지 않는다. 합법성은 Lean이 실제 합법 수에서 확인한다.
   - 장 7절이 백틱으로 부르는 Lean 이름이 모두 이 모듈, 쓰는 모듈(`RBaseGates`, `RSource`, `RMemory`, `Rules`, `CenterWin`, `ColorSwap`, `RColorNonloss`, `ImmediateWin`, `AbstractGame`), 대조에 부르는 옛 모듈의 선언이거나, `formal/` 아래 실제 모듈 이름인지 본다.
   - 고칠 수 없는 파일이 그대로인지 본다.
     - 앞 단위의 `RBaseGates.lean`, `RStartCentral.lean`, `RStartOuter.lean`, `LowerHuman.lean`과 그 장 셋, 옛 증명 `StructuralEDirect.lean`, `StructuralDNB.lean`, 라이브러리 뿌리 `formal/Abalone.lean`은 고정된 SHA-256과 같아야 한다.
     - `proofs/` 전체(파일 79개)는 경로와 내용을 묶은 해시 하나로 본다.
   - 모듈의 해시(`MODULE_SHA`)와 장 전체의 해시(`CHAPTER_SHA`)는 검수 반영 뒤에 고정한다.
   - `--static-only`는 여기서 끝난다.
2. **Lean 버전 확인과 엄격 빌드.** `Abalone.EBDefense`와 예제가 부르는 `Abalone.StructuralEDirect`, `Abalone.RStartOuter`를 모듈 이름으로 빌드한다. 2026-11-30부터 뿌리 `formal/Abalone.lean`이 이 모듈을 import한다([v2_library](../v2_library/README.ko.md)). 이 검사기는 그대로 모듈 이름으로 빌드하고, 기록은 편입 전의 실행이다.
3. **의존성과 공리**([deps.lean](deps.lean))
   - 모듈의 모든 정리에 대해, 닿는 상수 전체의 모듈 목록과 공리를 낸다. 정해진 정리가 모두 보고되어야 하고, 그 밖의 보고는 Lean이 스스로 만든 선언뿐이어야 한다. 이 보조 선언도 같은 검사를 받는다.
   - 허용 모듈은 다음과 이 모듈이다.
     - 앞 단위의 열 개: `RGeometry`, `Rules`, `RMemory`, `RSource`, `XBaseGeometry`, `ImmediateCertificate`, `ImmediateWin`, `CenterCertificate`, `CenterWin`, `RBaseGates`.
     - 색교환: `ColorSwap`, `RColorNonloss`.
     - 색교환이 기대는 규칙 동치와 수 명세: `RuleEquivalence`, `MoveSpec`, `MoveSpecAction`, `MoveSpecGeometry`, `MoveSpecOperations`, `RawGeometry`, `RawPreservation`, `RawValidity`. W0의 승리(`ImmediateWin.immediate_winWithin_one`)가 이것을 거쳐 닿는다. 앞 단위의 `LowerHuman`은 이 정리를 쓰지 않아 닿지 않았다.
   - `RSource`에서 닿는 상수는 실제 합법 수의 목록과 그 성질뿐이어야 한다: `RSource.targets`, `RSource.mem_targets_iff`와 Lean이 만든 보조 선언 셋(`targets._proof_1`, `mem_targets_iff._simp_1_2`, `_simp_1_3`). 보고의 마지막 칸이 이 목록이다.
   - 다음 상수에는 닿지 않아야 한다.
     - R 출발: `RSource.admitted`, `RSource.Source`, `RSource.protectedSource`.
     - R의 비패: `RColorNonloss.protected_nonloss`, `RWhole.nonloss`, `RStartOuter.nonloss`, `RStartCentral.nonloss`, `RFoundation.nonloss`.
     - 강한 해결 `StrongSolution.strong_solution`, 단계 표 `LevelCheck.wlev`, `LevelCheck.llev`, 옛 구조 판정 `StructuralWin.W`, `StructuralWin.L`.
     - 옛 E·B 증명: `StructuralEDirect.kE`, `StructuralEDirect.e_exit`, `StructuralDNB.drawsB`, `StructuralDNB.dn_b`, `StructuralDNB.candidatesB`.
   - 금지 모듈은 R의 옛 비패와 R 출발, 탐색, 단계·거리 표, 강한 해결, `Structural…`, `BoardSymmetry`, `Lower…`다.
   - 공리는 표준 셋(`propext`, `Classical.choice`, `Quot.sound`)뿐이어야 한다.
   - 옛 증명 `StructuralDNB.dn_b`와 `StructuralEDirect.e_exit`을 대조군으로 둔다. 같은 보고가 둘을 자기 자신과 자기 모듈이 아닌 금지 상수와 금지 모듈로 잡아야 한다.
     - 상수: `RColorNonloss.protected_nonloss`, `RSource.protectedSource`, `RSource.Source`, `RSource.admitted`, `RWhole.nonloss`, `StructuralWin.W`, `StructuralWin.L`.
     - 모듈: `RBaseNonloss`, `RGame`, `RWholeComplete`, `RWholeHandoff`, `StrongSolution`, `StructuralArgument`, `StructuralChapter`, `StructuralClasses`, `StructuralWin`.
4. **[예제](fixtures.py)**: 참 예제 넷과 거짓 주장 열아홉.
   - `chapter_tables`: 장의 표와 닫힘, 정리의 진술, 어떤 표에도 성립하는 건전성(`winWith_sound`)을 본다.
     - 2.2절의 예외 둘이 문 `abe/dij;회`(높이 2)와 `abf/ghi;회`(높이 1)에 들고, 그 밖의 줄 쌍은 W1이다.
     - 2.3절의 새 배치 여섯이 받침 기초에 든다.
     - 2.4절의 EL4–EL6이 `cdh/{abi,abj,abg}`의 상하 사본이고, EL3의 응수가 H_L에 간다.
     - 3.2절 BX1의 두 수, BX7이 Q다.
     - 3.3절 `aej/bcg`의 a→d, `dei/bch`의 bc→fg가 K1의 색교환으로 간다.
   - `old_rule`: 새 EE 규칙이 앞 장의 `RStartOuter.eeRule`과 여섯 배치(I, L 틀의 `adh/bc*`, `cdj/ab*`)에서만 다르다. EE 꼴(`frameOf eeShapes`가 있는 것)의 모든 E 흑 차례에서 `eMove`와 `RStartOuter.outerMove`를 비교한다. 이 예제만 `RStartOuter`를 import한다.
   - `old_names`: 장의 국면이 옛 증명의 국면과 같은지 본다. K_E, 아홉 후보, 후보, BX7, BX1–BX6이 옛 `StructuralChapter.orbits`의 흑 차례 부분(`StructuralEDirect.kE`, `StructuralDNB.drawsB`, `StructuralDNB.candidatesB`, `StructuralClasses.bx7`, `StructuralClasses.shallowStarts`와 `StructuralChapter.deepWinsB`)과 같다. BX5–BX7의 옛 이름이 상하 사본인지도 본다. 이 예제만 옛 모듈을 import한다.
   - `negations`: 아래 거짓 주장의 계산이 실제로 `false`임을 Lean에서 증명한다.
   - 거짓 주장 열아홉. `decide +kernel`이 거짓임을 증명하거나(`proved that the proposition … is false`), 타입 검사가 실패해야(`type mismatch`) 통과한다.
     - `nine_table_ae_ei`는 커널이 직접 계산해 거부한다. 진단은 `(kernel) application type mismatch`다(`Eq.refl true`가 false로 계산된 식에 맞지 않음). 이 주장이 false라는 것은 `negations`가 따로 증명한다.
     - 옛 증거와 옛 규칙: `aej/bcg`의 ae→ei가 닫힘이라는 주장, 아홉 후보의 흑 표를 그 수로 바꾼 표, 옛 EE의 adh 줄과 cdj 줄, 예외 없는 줄 쌍 규칙.
     - 표의 행 제거와 예산: K_E 표에서 EL5의 응수를 뺀 표, H_L의 fj→bf를 뺀 표, K_E를 예산 4로, BX1–BX6을 예산 3으로, H_L을 11 ply로.
     - 2.4절: H_L에서 회색이 e→d 뒤 조용하다는 주장, H_L이 Q라는 주장.
     - 3.3절: `dei/bch`에서 회색이 b→f로 지킨다는 주장.
     - BX7 밖의 Q: BX1과 아홉 후보 하나가 Q라는 주장.
     - 정리 11의 후보 제거: BX7(`aei/bcd`)을 뺀 목록, 아홉 후보의 `aeg/bch`를 뺀 목록.
     - 보조정리 EF를 W0 없이 쓰는 주장(`abh/cij;흑`), 후보가 BX1–BX7뿐이라는 주장.
   - `t11_without_aeg_bch`, `split_without_nine`을 뺀 거짓 주장은 Python 거울(`.review/eb_defense_20261127/mirror.py`, `claims.py`)로 먼저 거짓임을 확인했다. 그 둘은 거울에 없고, 모든 주장이 false라는 것은 `negations`가 Lean에서 증명한다.
5. **이 모듈의 커널 재검사** `leanchecker Abalone.EBDefense`. `--skip-replay`를 주면 건너뛰고, 기록의 상태는 `PASS_WITHOUT_REPLAY`가 된다. 라이브러리 전체의 재검사(`leanchecker Abalone`)는 이 검사기가 돌리지 않는다.

```bash
python -X utf8 -B verification/eb_defense/check.py --lake <lake 경로> --output .review/NEW-eb-defense
```

Lean은 `LEAN_NUM_THREADS=1`, 낮은 우선순위로 돈다. 단계마다 출력은 출력 폴더의 `.log` 파일로 가고, `EXECUTIONS.json`은 단계가 끝날 때마다 다시 쓴다.

## 이 검사가 말하지 않는 것

- 장의 손 증명(1절의 74수 표, 2.3절의 다른 틀로 읽기, 3.1절의 밀어내기 표와 두 중앙 수 목록, 3.3절의 회색 쪽 구슬별 확인)을 Lean이 따로 옮기지 않는다. Lean은 상대의 실제 합법 수를 모두 계산하고, 이기거나 지키는 쪽은 표나 규칙의 수 하나만 둔다.
- Lean의 E-DIRECT는 도착이 닫힘(W1의 도착, 기초, 높이 3 이하의 문)이라는 데까지다. 장의 더 좁은 진술(받침 기초, 높이 2 이하의 문)과 2.3절의 "어느 틀로 읽어도 닫힘"은 장의 손 확인과 6절 측정의 몫이다.
- `efCheck`는 보조정리 EF의 기하 진술이 아니라 그 결론(W0가 없으면 색교환한 K_E로 가는 수가 없음)을 직접 계산한다.
- 6절의 측정(엔진 값, 피신 수, 최단 승리)은 검사하지 않는다.
- 다음 단위가 쓸 S의 승패와 E의 중앙 진입 수의 DN은 이 모듈에 없다.
- 앞 단위의 정리(W0, W1, 기초, 문의 비패)는 해시로 고정한 `RBaseGates`를 쓸 뿐, 앞 단위의 커널 블록을 다시 재검사하지 않는다(`leanchecker Abalone.EBDefense`는 이 모듈의 선언만 본다).

## 기록

- [records/EXECUTIONS.json](records/EXECUTIONS.json): 2026-11-28 전체 검사, `PASS`. 검수를 반영하고 `MODULE_SHA`, `CHAPTER_SHA`를 고정한 뒤의 `check.py`로 돌렸다.
  - 의존성과 공리: 선언 325개(정리와 Lean이 만든 보조 선언)가 허용 모듈 21개와 표준 공리 셋만 쓴다. 금지 상수에는 하나도 닿지 않는다. `RSource`에서는 허용 목록의 다섯 상수에만 닿는다.
  - 대조군 둘(`StructuralDNB.dn_b`, `StructuralEDirect.e_exit`)은 `RColorNonloss.protected_nonloss`, `RSource.protectedSource`, `RSource.admitted`, `RWhole.nonloss`, `StructuralWin.W` 등과 금지 모듈 `RWholeComplete`, `StrongSolution`, `StructuralWin` 등으로 잡혔다.
  - 예제 23개: 참 4, 거짓 주장 거부 19.
  - `leanchecker Abalone.EBDefense`: 352초.
  - 전체 665초, 메모리 최대 4.16 GB였다.
- 이 실행의 엄격 빌드 단계는 1초였다. 같은 소스의 모듈을 바로 앞에서 같은 `lake build Abalone.EBDefense`로 빌드해 두었기 때문이다(348초, 메모리 최대 3.08 GB). 그 뒤 모듈은 바뀌지 않았다. 검수 반영 전의 첫 전체 빌드는 380초, 메모리 최대 3.06 GB였다.
- 검수 기록: [records/DOC_REVIEW.ko.md](records/DOC_REVIEW.ko.md).
