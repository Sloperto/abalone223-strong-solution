# 거리 12 하한 검사: 사람용 장의 Lean 대응 (2026-11-27)

설명은 [거리 12의 하한](../../proofs_v2/DISTANCE_LOWER.ko.md) 9절과 [목표 계약](../../docs/DISTANCE_LOWER_V2_GOAL.ko.md)에 있다. Lean 모듈은 [`formal/Abalone/LowerHuman.lean`](../../formal/Abalone/LowerHuman.lean)이다. 앞 단위의 검사기는 [r_brace_gates](../r_brace_gates/README.ko.md)다. [check.py](check.py)는 다음을 차례로 돌린다.

1. **정적 확인**
   - 모듈 소스(주석 제외)를 본다.
     - 금지된 지름길(`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `debug.skipKernelTC`)이 없어야 한다.
     - R 출발, R의 비패, 강한 해결, 단계·거리 표, 탐색, 옛 하한 증명(`DistanceLower…`, `LowerDodge`, `LowerPrincipal`, `CenterLower…`, `StructuralNamed`, `BoardSymmetry`)의 이름이 없어야 한다.
     - import는 `Abalone.RBaseGates`, `AbstractGame.WinTail`, `AbstractGame.Composition` 셋뿐이어야 한다.
   - 커널 계산(`decide +kernel`)은 다섯 확인(`v3_check`, `v5_check`, `h05_check`, `h04_check`, `roots_check`)과 표의 사실 넷(`rows_length`, `moves_length`, `moves_function`, `moves_no_push`)뿐이어야 한다. 다섯 확인의 식과 예산도 정해진 그대로여야 한다.
   - 그 밖의 확인:
     - `holdB`, `holdG`가 장의 표 `moves`를 쓰고, `moves`가 `rows`를 네 틀로 옮긴 것인지 본다.
     - 일곱 정리의 진술과 일곱 국면의 흑·회색·차례를 본다.
     - 정리 목록과 정의 목록이 정해진 것과 같은지 본다.
   - 장 9.3절의 표 50행이 모듈의 `rows`와 순서까지 같은지 본다. 수 표기(예: ab→bc)가 바뀌는 칸과 맞는지도 본다.
   - 장 9절이 백틱으로 부르는 Lean 이름(점이 든 이름 포함)이 모두 이 모듈, `RBaseGates`, `RSource`, `RMemory`, `Rules`의 선언이거나 `formal/` 아래 실제 모듈 이름인지 본다.
   - 고칠 수 없는 파일이 그대로인지 본다.
     - 앞 단위의 `RBaseGates.lean`과 그 장, 옛 하한의 `LowerDodge.lean`, `LowerPrincipal.lean`, `DistanceLowerMap.lean`, 라이브러리 뿌리 `formal/Abalone.lean`은 고정된 SHA-256과 같아야 한다.
     - `proofs/` 전체(파일 79개)는 경로와 내용을 묶은 해시 하나로 본다.
   - 모듈의 해시(`MODULE_SHA`)와 장 전체의 해시(`CHAPTER_SHA`)는 검수 반영 뒤에 고정한다.
   - `--static-only`는 여기서 끝난다.
2. **Lean 버전 확인과 엄격 빌드.** `Abalone.LowerHuman`과 대조군의 `Abalone.LowerPrincipal`을 모듈 이름으로 빌드한다. 2026-11-30부터 뿌리 `formal/Abalone.lean`이 이 모듈을 import한다([v2_library](../v2_library/README.ko.md)). 이 검사기는 그대로 모듈 이름으로 빌드하고, 기록은 편입 전의 실행이다.
3. **의존성과 공리**([deps.lean](deps.lean))
   - 모듈의 모든 정리에 대해, 닿는 상수 전체의 모듈 목록과 공리를 낸다. 정해진 정리가 모두 보고되어야 하고, 그 밖의 보고는 Lean이 스스로 만든 선언뿐이어야 한다. 이 보조 선언도 같은 검사를 받는다.
   - 허용 모듈은 앞 단위의 열 개(`RGeometry`, `Rules`, `RMemory`, `RSource`, `XBaseGeometry`, `ImmediateCertificate`, `ImmediateWin`, `CenterCertificate`, `CenterWin`, `RBaseGates`)와 이 모듈이다.
   - `RSource` 모듈은 앞 단위의 닿는 범위에 있지만, R 출발의 상수(`RSource.admitted`, `RSource.Source`, `RSource.protectedSource`)에는 닿지 않아야 한다.
   - 다음 상수에도 닿지 않아야 한다.
     - 강한 해결과 단계 표의 상수, R의 옛 비패.
     - `LowerDodge`의 회피 규칙(`dodge`, `dodge_iff`, `all_rows`)과 4,200국면 계산.
     - `CenterLowerLines.noExit_iff`, `DistanceLowerMap.NoWin`, 옛 증명의 표 `LowerPrincipal.replies`.
   - 금지 모듈은 R의 옛 비패, R 출발, 탐색, 단계·거리 표, 강한 해결, `StructuralNamed`, `StructuralWin`, `BoardSymmetry`, `DistanceLower…`, `CenterLower…`, `LowerDodge`, `LowerPrincipal`이다.
   - 공리는 표준 셋(`propext`, `Classical.choice`, `Quot.sound`)뿐이어야 한다.
   - 옛 증명의 `LowerPrincipal.h01_no_eleven`을 대조군으로 둔다. 같은 보고가 그것이 R 출발(`RSource.protectedSource`), 회피 규칙(`LowerDodge.dodge_iff`), 옛 표(`LowerPrincipal.replies`)와 모듈 `LowerDodge`에 닿는다고 내야 한다. 자기 자신과 자기 모듈은 대조의 근거로 치지 않는다.
4. **[예제](fixtures.py)**: 참 예제 셋과 거짓 주장 열여섯.
   - `chapter_table`: 장의 표와 닫힘을 본다.
     - 뿌리 `abh/deg;흑`의 b→f가 `afh/deg;회`에 간다.
     - 행 30 `afh/cde;흑` f→b와 그 좌우 사본, 행 45 `bgh/dej;흑` b→f를 본다.
     - 진입 셋(W1 `efj/acd;회`, 기초 `fgi/bde;회`, 높이 2의 문 `aej/dfg;회`)과 V3의 바닥 `aci/bde;흑`의 [3]을 본다.
     - 정리의 진술과, 어떤 표에도 성립하는 건전성(`holdWith_sound`)을 본다.
   - `old_statements`: 옛 증명과 같은 진술인지 본다.
     - 세 뿌리가 옛 `StructuralNamed.pos`의 국면과 같은 값이고, 정리 L이 옛 진술을 그대로 준다.
     - V3, V5, M1, M2는 옛 국면 `befPos`, `efgPos`, `LowerDodge.h05`, `LowerDodge.h04`의 색 교환이다. 새 진술과 옛 진술(`DistanceLowerMap.NoWin .first`)이 `NoWin.swap`으로 동치이고, 새 정리에서 옛 정리를 얻는다.
   - `negations`: 아래 거짓 주장의 계산이 실제로 `false`임을 Lean에서 증명한다. 바꾼 표가 가리키는 행 번호도 본다.
   - 거짓 주장 열여섯. `decide +kernel`이 거짓임을 증명하거나(`proved that the proposition … is false`), 타입 검사가 실패해야 통과한다.
     - 예산 +1: V3 4, V5 6, M1·M2 10, 뿌리 12. 계산 다섯과 정리 둘이다.
     - 행 제거: 행 30(4절), 행 18(3절), 행 45(5절).
     - 행 45의 옛 수 g→c.
     - 비대칭 표: 사본 없이 행만 쓴 표, 좌우 틀을 뺀 표.
     - 잘못된 진입: 앞 장 2.5절의 직전 배치 `cde/afg;회`, V3 바닥의 도착 `acf/bde;회`.
     - 뿌리가 W0라는 주장.
   - 거짓 주장마다 Python 거울(`.review/lower_v2_20261127/negs.py`, `negs2.py`, `negs3.py`)로 먼저 거짓임을 확인했다.
5. **이 모듈의 커널 재검사** `leanchecker Abalone.LowerHuman`. `--skip-replay`를 주면 건너뛰고, 기록의 상태는 `PASS_WITHOUT_REPLAY`가 된다. 라이브러리 전체의 재검사(`leanchecker Abalone`)는 이 검사기가 돌리지 않는다.

```bash
python -X utf8 -B verification/lower_human/check.py --lake <lake 경로> --output .review/NEW-lower-human
```

Lean은 `LEAN_NUM_THREADS=1`, 낮은 우선순위로 돈다.

## 이 검사가 말하지 않는 것

- 장의 손 증명(1.2절의 밀어내기 표, 1.3절의 면역 모양, 1.5절의 회색 수 목록, 2–5절의 회색 수 표)을 Lean이 따로 옮기지 않는다. Lean은 회색의 실제 합법 수를 모두 계산하고, 흑은 표의 수 하나만 둔다.
- 9.3절 밖의 장의 표(2–5절의 회색 수와 응수)와 엔진의 대조는 `.review/lower_v2_20261127/chkch.py`가 했다. 이 검사기에 들어 있지 않다. 그것은 측정이다.
- 8절의 측정(최단 승리, 외길 수, 면역 줄 수)은 검사하지 않는다.
- 앞 단위의 정리(W0, W1, 기초, 문의 비패)는 해시로 고정한 `RBaseGates`를 쓸 뿐, 앞 단위의 커널 블록을 다시 재검사하지 않는다(`leanchecker Abalone.LowerHuman`은 이 모듈의 선언만 본다).

## 기록

- [records/EXECUTIONS.json](records/EXECUTIONS.json): 2026-11-27 전체 검사, `PASS`. 검수를 반영하고 `MODULE_SHA`, `CHAPTER_SHA`를 고정한 뒤의 `check.py`로 돌렸다.
  - 의존성과 공리: 선언 57개가 허용 모듈 11개와 표준 공리 셋만 쓴다. 대조군 `LowerPrincipal.h01_no_eleven`은 `RSource.protectedSource`, `LowerDodge.dodge_iff`, `LowerPrincipal.replies` 등과 금지 모듈 13개로 잡혔다.
  - 예제 19개: 참 3, 거짓 주장 거부 16.
  - `leanchecker Abalone.LowerHuman`: 67초.
  - 전체 274초, 메모리 최대 3.61 GB였다.
- 이 실행의 엄격 빌드 단계는 0초였다. 같은 소스의 모듈을 바로 앞에서 같은 `lake build Abalone.LowerHuman Abalone.LowerPrincipal`로 빌드해 두었기 때문이다(68초, 메모리 최대 3.69 GB). 그 뒤 모듈은 바뀌지 않았다.
- 그 뒤 장의 상태 줄(3행)을 정리해 장의 해시만 바뀌었다. `CHAPTER_SHA`를 다시 고정한 뒤 `--static-only`를 돌려 통과했다(2026-11-27). Lean 모듈, 예제, `deps.lean`의 해시는 `EXECUTIONS.json`과 같다. 전체 검사는 다시 돌리지 않았다. 그래서 `EXECUTIONS.json` 안의 장과 `check.py`의 해시는 지금 파일과 다르다.
- 검수 기록: [records/DOC_REVIEW.ko.md](records/DOC_REVIEW.ko.md).
