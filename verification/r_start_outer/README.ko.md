# R 출발의 첫 수 검사: 단위 B, 바깥 출발과 R 전체 (2026-11-26)

설명은 [R 출발의 첫 수](../../proofs_v2/R_START_ENTRIES.ko.md) 5절과 8.2절, [목표 계약](../../docs/R_START_ENTRIES_GOAL.ko.md)에 있다. Lean 모듈은 [`formal/Abalone/RStartOuter.lean`](../../formal/Abalone/RStartOuter.lean)이다. 단위 A의 검사기는 [r_start_entries](../r_start_entries/README.ko.md)다. [check.py](check.py)는 단위 A의 검사기와 같은 순서로 다음을 돌린다.

1. **정적 확인**
   - 모듈 소스에 금지된 지름길(`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `debug.skipKernelTC`)이 없는지 본다.
   - R의 기존 비패 모듈, R 출발의 표, 탐색, 단계 표·거리 표의 이름이 모듈 소스에 없는지 본다.
   - import가 `Abalone.RStartCentral` 하나뿐인지 본다.
   - 앞 단위들의 `RBaseGates.lean`, 그 장, `RStartCentral.lean`이 고정된 SHA-256 그대로인지 본다.
   - 커널 블록이 흑 삼중항 120개와 차례대로 하나씩 맞는지, `outerCheck_all`이 그 모두를 부르는지 본다.
   - 정리 목록과 정의 목록이 정해진 것과 같은지, 사람용 문서 8절이 부르는 Lean 이름이 모두 이 모듈이나 `RStartCentral`, `RBaseGates`, `RSource`에 있는지 본다.
   - 모듈의 해시(`MODULE_SHA`)와 사람용 문서 전체의 해시(`CHAPTER_SHA`)가 고정되어 있다(2026-11-26 검수 반영 뒤). 둘 가운데 하나가 바뀌면 검토를 다시 하고 값을 고친다. 장 전체를 고정하므로 단위 A 검사기가 고정하지 않는 0절과 8.1절도 여기서 고정된다.
   - `--static-only`는 여기서 끝난다.
2. **Lean 버전 확인과 엄격 빌드.** `Abalone.RStartOuter`와 대조군의 `Abalone.RWholeComplete`를 모듈 이름으로 빌드한다. 2026-11-30부터 뿌리 `formal/Abalone.lean`이 이 모듈을 import한다([v2_library](../v2_library/README.ko.md)). 이 검사기는 그대로 모듈 이름으로 빌드하고, 기록은 편입 전의 실행이다.
3. **의존성과 공리**([deps.lean](deps.lean))
   - 모듈의 모든 정리에 대해, 닿는 상수 전체의 모듈 목록과 공리를 낸다. 정해진 정리가 모두 보고되어야 하고, 그 밖의 보고는 Lean이 스스로 만든 선언뿐이어야 한다. 이 보조 선언도 같은 검사를 받는다.
   - 허용 모듈은 단위 A의 열한 개(`Rules`, `RGeometry`, `RMemory`, `RSource`, `XBaseGeometry`, `ImmediateCertificate`, `ImmediateWin`, `CenterCertificate`, `CenterWin`, `RBaseGates`, `RStartCentral`)와 이 모듈이다.
   - R의 기존 비패 모듈(`RWhole…`, `RColorNonloss`, 옛 `RBase…`, `REntry…`, `RGate…`, `RGame`), R 출발의 표(`RSourceTable`, `RSourceCheck` 등), 탐색, 단계 표·거리 표, 장의 표, 강한 해에는 닿지 않아야 한다.
   - 공리는 표준 셋(`propext`, `Classical.choice`, `Quot.sound`)뿐이어야 한다.
   - 기존 R 전체의 `RWhole.nonloss`를 대조군으로 두어, 같은 보고가 그것을 잡아내는지 본다.
4. **[예제](fixtures.py)**: 참 예제 하나와 거짓 주장 아홉.
   - 참 예제는 장의 표 행을 본다. OE 열두 행(L 틀의 보드 하나, 예외 일곱 가운데 여섯, 높이 0–3), EE 여덟 행(문⟨ace⟩의 금지 배치와 직전 배치를 피하는 수, 피해 구슬이 있는 출발)이다. 행마다 규칙의 수가 그 도착인지, 도착이 어느 높이인지 본다.
   - R 출발인지 아닌지를 정의대로 계산한 것도 참 예제에 있다. C3, 피해 구슬이 있는 EE 출발, 높이 3으로 가는 출발이 R 출발이고, X, OE의 남는 응수 하나인 배치, f의 이웃이 하나뿐인 흑, 피해 구슬 a, EE의 실패 배치 둘이 R 출발이 아니다. C3이 중앙 출발이 아니라는 것도 있다.
   - 중앙 출발에서 `firstTarget`이 단위 A의 `startTarget`이라는 것, 그리고 정리 S, 전략의 첫 수, 비패, 7 ply의 진술(모두 R 출발 전체)도 참 예제에 있다.
   - 거짓 주장은 EE의 실패 배치, OE의 남는 응수 하나인 배치, X, f의 이웃이 하나뿐인 흑이 R 출발이라는 것, C3과 `cdh/bgi`에서 규칙이 다른 수를 둔다는 것, 직전 배치 `afg/cde`가 기초라는 것, 금지 배치 `ace/gij`가 문⟨ace⟩라는 것, 바깥 출발이 중앙 출발이라는 것이다. `decide`가 거짓임을 증명해야 통과한다.
   - 참 예제의 보드와 도착은 규칙 원형이 찍은 것을 옮겼다(`.review/start_entries_20261126/qB.py`).
5. **이 모듈의 커널 재검사** `leanchecker Abalone.RStartOuter`. `--skip-replay`를 주면 건너뛰고, 기록의 상태는 `PASS_WITHOUT_REPLAY`가 된다. 라이브러리 전체의 재검사(`leanchecker Abalone`)는 이 검사기가 돌리지 않는다.

```bash
python -X utf8 -B verification/r_start_outer/check.py --lake <lake 경로> --output .review/NEW-r-start-outer
```

Lean은 `LEAN_NUM_THREADS=1`, 낮은 우선순위로 돈다.

## 이 검사가 말하지 않는 것

- 장 5.1.2, 5.2.2의 보조정리(O1–O5, E1–E3)와 5.1.4, 5.2.4의 "R 밖" 손 증명을 Lean이 따로 옮기지 않는다. Lean은 바깥 출발마다 규칙의 수가 좋은지 확인하고, 규칙이 통하지 않는 바깥 국면에서는 R의 정의를 계산해 R 출발이 아님을 확인한다.
- 중앙 출발은 단위 A의 확인(`RStartCentral.startCheck_all`)이 맡는다. 이 검사기는 단위 A의 모듈을 해시로 고정하고 그 정리를 쓸 뿐, 단위 A의 블록을 다시 재검사하지 않는다(`leanchecker Abalone.RStartOuter`는 이 모듈의 선언만 본다).
- 손 증명 문장과 엔진의 대조(5절의 표와 R 밖 항목, 보조정리)는 `.review/start_entries_20261126/chk5.py`, `L.py`가 했고, 이 검사기에 들어 있지 않다. 그것은 측정이다.

## 기록

- [records/EXECUTIONS.json](records/EXECUTIONS.json): 2026-11-26 전체 검사, `PASS`. 해시를 고정한 뒤의 `check.py`로 돌렸다. 기록 안의 입력 해시 가운데 모듈, 예제, `deps.lean`, `formal/`의 모든 `.lean`은 지금 파일과 같다. 장과 `check.py`(그 안의 `CHAPTER_SHA` 한 줄)는 아래의 (NV) 통합으로 바뀌었다.
  - 의존성과 공리: 선언 269개가 허용 모듈 12개와 표준 공리 셋만 쓴다. 대조군 `RWhole.nonloss`는 금지 모듈로 잡혔다.
  - 예제 10개: 참 1, 거짓 주장 거부 9.
  - `leanchecker Abalone.RStartOuter`: 762초.
  - 전체 871초, 메모리 최대 1.99 GB였다.
- 이 실행의 엄격 빌드 단계는 0초였다. 같은 소스의 모듈을 바로 앞에서 같은 `lake build Abalone.RStartOuter`로 빌드해 두었기 때문이다(762초, 메모리 최대 2.15 GB). 그 뒤 모듈은 바뀌지 않았다.
- 1.1절 (NV) 통합으로 장 해시만 바뀌어 `CHAPTER_SHA`를 다시 고정한 뒤 `--static-only`를 돌려 통과했다(2026-11-27). Lean 모듈, 예제, `deps.lean`의 해시는 `EXECUTIONS.json`과 같다. 전체 검사는 다시 돌리지 않았다.
- 검수 기록: [records/DOC_REVIEW.ko.md](records/DOC_REVIEW.ko.md).
