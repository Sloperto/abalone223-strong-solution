# R의 기초와 일곱 문 검사 (2026-11-24)

설명은 [R의 기초와 일곱 문](../../proofs_v2/R_BRACE_AND_GATES.ko.md)과 [목표 계약](../../docs/R_BRACE_GATES_GOAL.ko.md)에 있다. Lean 모듈은 [`formal/Abalone/RBaseGates.lean`](../../formal/Abalone/RBaseGates.lean)이다. [check.py](check.py)는 다음을 차례로 돌린다.

1. **정적 확인**
   - 모듈 소스에 금지된 지름길(`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `debug.skipKernelTC`)이 없는지 본다.
   - R의 기존 비패 모듈, 탐색, 표의 이름이 모듈 소스에 없는지 본다.
   - import가 네 개(`Abalone.RSource`, `Abalone.CenterWin`, `Abalone.ImmediateWin`, `AbstractGame.Rank`)뿐인지 본다.
   - 커널 블록이 흑 삼중항 120개와 차례대로 하나씩 맞는지, `check_all`이 그 모두를 부르는지 본다.
   - 정리 목록과 정의 목록이 정해진 것과 같은지, 사람용 문서 8절이 부르는 Lean 이름이 모두 모듈에 있는지 본다.
   - 사람용 문서와 모듈의 해시가 고정되어 있다(`MODULE_SHA`, `CHAPTER_SHA`, 2026-11-26 검토 뒤). 둘 가운데 하나가 바뀌면 검토를 다시 하고 값을 고친다.
   - `--static-only`는 여기서 끝난다.
2. **Lean 버전 확인과 엄격 빌드.** `Abalone.RBaseGates`와 대조군의 `Abalone.RBaseNonloss`를 모듈 이름으로 빌드한다. 2026-11-30부터 뿌리 `formal/Abalone.lean`이 이 모듈을 import한다([v2_library](../v2_library/README.ko.md)). 이 검사기는 그대로 모듈 이름으로 빌드하고, 기록은 편입 전의 실행이다.
3. **의존성과 공리**([deps.lean](deps.lean))
   - 모듈의 모든 정리에 대해, 닿는 상수 전체의 모듈 목록과 공리를 낸다. 정해진 정리가 모두 보고되어야 하고, 그 밖의 보고는 Lean이 스스로 만든 선언(증명 항 `_proof_…`, 등식 보조정리 `.eq_…`, 구조체 보조정리 `.mk.inj…` 등)뿐이어야 한다. 이 보조 선언도 아래의 같은 검사를 받는다.
   - 허용 모듈은 규칙(`Rules`), 기하(`RGeometry`), 열네 쌍(`RMemory`), 수 목록(`RSource`), 삼중항 목록(`XBaseGeometry`), 기존 즉시 승리와 중앙 승리(`ImmediateCertificate`, `ImmediateWin`, `CenterCertificate`, `CenterWin`), 그리고 이 모듈이다.
   - R의 기존 비패 모듈(`RWhole…`, `RColorNonloss`, 옛 `RBase…`, `RGate…`, `RGame`), 탐색, 단계 표·거리 표, 장의 표, 강한 해에는 닿지 않아야 한다.
   - 공리는 표준 셋(`propext`, `Classical.choice`, `Quot.sound`)뿐이어야 한다.
   - 옛 R 기초의 `RFoundation.nonloss`를 대조군으로 두어, 같은 보고가 그것을 잡아내는지 본다.
4. **[예제](fixtures.py)**: 참 예제 하나와 거짓 주장 여덟.
   - 참 예제는 장의 보기를 본다. abf/deg의 높이 1과 ab→bc의 도착(A1의 좌우), aej 높이 2, aeh·bei 높이 3, 강제 패스 국면 `bei/adh;회`가 문 국면임, X가 문⟨aeh⟩ 안임, bde의 W1 열 de→ef(f를 g로), K1에서 fg→ij로 K0, 일곱 높이, 두 정리의 진술이다.
   - 거짓 주장은 직전 배치가 기초라는 것, ace/bgj와 bei/cgj가 문이라는 것, 회색의 중앙 밀기가 안전한 국면(ace/bfg)이 문이라는 것, abf/deg와 aej의 옛 높이(2, 3), bde/cfj에서 흑이 b→a를 둔다는 것, 옛 N의 수 b→c의 도착이 기초라는 것이다. `decide`가 거짓임을 증명해야 통과한다.
5. **이 모듈의 커널 재검사** `leanchecker Abalone.RBaseGates`. `--skip-replay`를 주면 건너뛰고, 기록의 상태는 `PASS_WITHOUT_REPLAY`가 된다. 라이브러리 전체의 재검사(`leanchecker Abalone`, 약 6시간)는 이 검사기가 돌리지 않는다.

```bash
python -X utf8 -B verification/r_brace_gates/check.py --lake <lake 경로> --output .review/NEW-r-brace-gates
```

Lean은 `LEAN_NUM_THREADS=1`, 낮은 우선순위로 돈다.

## 기록

- [records/EXECUTIONS.json](records/EXECUTIONS.json): 2026-11-26 전체 검사, `PASS`. 엄격 빌드, 의존성과 공리(선언 310개), 예제 9개(참 1, 거짓 주장 거부 8), `leanchecker Abalone.RBaseGates`(673초)를 포함한다. 이 실행의 메모리 최대치는 3.5 GB였다(모듈을 다시 빌드한 앞선 실행은 3.7 GB).
- 이 기록은 **해시 고정 전**의 `check.py`로 돌렸다. 그래서 기록 안의 `check.py` 해시(`f7c7ff75…`)는 지금 파일과 다르다. 다른 곳은 `MODULE_SHA`, `CHAPTER_SHA` 두 줄뿐이다. 모듈, 장, 예제, `deps.lean`의 해시는 지금 파일과 같다.
- 해시를 고정한 뒤에는 `--static-only`만 다시 돌려 통과했다(2026-11-26). 이 실행은 기록 파일을 남기지 않는다. 빌드, 의존성, 예제, 커널 재검사는 고정 뒤 다시 돌리지 않았다.
- 검수 기록: [records/DOC_REVIEW.ko.md](records/DOC_REVIEW.ko.md).
