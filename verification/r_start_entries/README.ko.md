# R 출발의 첫 수 검사: 단위 A, 중앙 출발 (2026-11-26)

설명은 [R 출발의 첫 수](../../proofs_v2/R_START_ENTRIES.ko.md) 1–4절과 [목표 계약](../../docs/R_START_ENTRIES_GOAL.ko.md)에 있다. Lean 모듈은 [`formal/Abalone/RStartCentral.lean`](../../formal/Abalone/RStartCentral.lean)이다. [check.py](check.py)는 다음을 차례로 돌린다.

1. **정적 확인**
   - 모듈 소스에 금지된 지름길(`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `debug.skipKernelTC`)이 없는지 본다.
   - R의 기존 비패 모듈, R 출발의 표, 탐색, 단계 표·거리 표의 이름이 모듈 소스에 없는지 본다.
   - import가 둘(`Abalone.RBaseGates`, `Abalone.RSource`)뿐인지 본다.
   - 앞 단위의 모듈 `RBaseGates.lean`과 그 장이 앞 단위 검사기에 고정된 SHA-256 그대로인지 본다.
   - 커널 블록이 흑 삼중항 120개와 차례대로 하나씩 맞는지, `startCheck_all`이 그 모두를 부르는지 본다.
   - 정리 목록과 정의 목록이 정해진 것과 같은지, 사람용 문서 8.1절이 부르는 Lean 이름이 모두 이 모듈이나 `RBaseGates`, `RSource`에 있는지 본다. 8.2절은 단위 B의 몫이고 그 검사기가 본다.
   - 모듈의 해시(`MODULE_SHA`)와 사람용 문서 1–4절의 해시(`CHAPTER_SHA`)가 고정되어 있다(2026-11-26 검토 뒤). 둘 가운데 하나가 바뀌면 검토를 다시 하고 값을 고친다.
   - `CHAPTER_SHA`는 처음에 장 전체의 해시(`43f7d97b…`, 커밋 `b4dece8`)였다. 단위 B가 5절을 더하고 0절, 6–8절을 고쳤으므로, 이 단위가 증명하는 1–4절(`## 1.`부터 `## 5.` 앞까지)의 해시로 바꿨다. 그때 1–4절은 `b4dece8`의 것과 바이트까지 같았다(`80b1a2e2…`). 2026-11-27에 1.1절의 "R 밖" 근거에 넷째 (NV)를 합쳐(5절이 쓰는 근거) 1–4절의 해시를 다시 고정했다(`32743e7a…`). 1–4절에서 바뀐 것은 그 두 줄(“셋뿐”→“넷뿐”, (NV) 항목)뿐이다.
   - `--static-only`는 여기서 끝난다.
2. **Lean 버전 확인과 엄격 빌드.** `Abalone.RStartCentral`과 대조군의 `Abalone.RWholeComplete`를 모듈 이름으로 빌드한다. 2026-11-30부터 뿌리 `formal/Abalone.lean`이 이 모듈을 import한다([v2_library](../v2_library/README.ko.md)). 이 검사기는 그대로 모듈 이름으로 빌드하고, 기록은 편입 전의 실행이다.
3. **의존성과 공리**([deps.lean](deps.lean))
   - 모듈의 모든 정리에 대해, 닿는 상수 전체의 모듈 목록과 공리를 낸다. 정해진 정리가 모두 보고되어야 하고, 그 밖의 보고는 Lean이 스스로 만든 선언뿐이어야 한다. 이 보조 선언도 같은 검사를 받는다.
   - 허용 모듈은 앞 단위의 열 개(`Rules`, `RGeometry`, `RMemory`, `RSource`, `XBaseGeometry`, `ImmediateCertificate`, `ImmediateWin`, `CenterCertificate`, `CenterWin`, `RBaseGates`)와 이 모듈이다.
   - R의 기존 비패 모듈(`RWhole…`, `RColorNonloss`, 옛 `RBase…`, `REntry…`, `RGate…`, `RGame`), R 출발의 표(`RSourceTable`, `RSourceCheck` 등), 탐색, 단계 표·거리 표, 장의 표, 강한 해에는 닿지 않아야 한다.
   - 공리는 표준 셋(`propext`, `Classical.choice`, `Quot.sound`)뿐이어야 한다.
   - 기존 R 전체의 `RWhole.nonloss`를 대조군으로 두어, 같은 보고가 그것을 잡아내는지 본다.
4. **[예제](fixtures.py)**: 참 예제 하나와 거짓 주장 아홉.
   - 참 예제는 장의 표 행을 본다. SE 세 행, SP 아홉 꼴의 행(연결 C1·C2 포함), 2.2절 W1 목록의 세 경우, 받침 출발 둘(BR3의 W1 열, 그리고 W1이 있지만 표가 기초로 가는 출발)이다. 행마다 규칙의 수가 그 도착인지, 도착이 W1의 도착인지 또는 어느 높이인지 본다. 높이 0, 1, 2, 3의 도착이 모두 들어 있다.
   - R 출발인지 아닌지를 정의대로 계산한 것도 참 예제에 있다. 3.1절과 3.2절의 R 밖 배치 여섯, 연결 C1, 그리고 C3이 R 출발이지만 중앙 출발은 아니라는 것이다.
   - 정리 S, 전략의 첫 수, 비패, 7 ply의 진술도 참 예제에 있다.
   - 거짓 주장은 `aei/bcd`, `ace/fgj`, X, 봉쇄 `ade/bcf`가 R 출발이라는 것, C3이 중앙 출발이라는 것, `aeh/cgj`에서 규칙이 h→d를 둔다는 것, 직전 배치 `dej/cfg`와 문 국면 `aeh/cfj`가 기초라는 것, 회색 bc 앞에서 aei의 i→f가 W1이라는 것이다. `decide`가 거짓임을 증명해야 통과한다.
   - 참 예제의 보드와 도착은 규칙 원형이 찍은 것을 옮겼다(`.review/start_entries_20261126/q4.py`).
5. **이 모듈의 커널 재검사** `leanchecker Abalone.RStartCentral`. `--skip-replay`를 주면 건너뛰고, 기록의 상태는 `PASS_WITHOUT_REPLAY`가 된다. 라이브러리 전체의 재검사(`leanchecker Abalone`)는 이 검사기가 돌리지 않는다.

```bash
python -X utf8 -B verification/r_start_entries/check.py --lake <lake 경로> --output .review/NEW-r-start-entries
```

Lean은 `LEAN_NUM_THREADS=1`, 낮은 우선순위로 돈다.

## 이 검사가 말하지 않는 것

- 바깥 출발(흑이 중앙을 갖지 않고 W1도 없는 R 출발 612개)은 이 단위에 없다. R 전체의 정리는 다음 단위다.
- 장 3.1절, 3.2절의 "R 밖" 손 증명과 2.2절의 W1 보조정리를 Lean이 따로 옮기지 않는다. Lean은 중앙 출발마다 규칙의 수가 좋은지 확인하고, 규칙이 통하지 않는 중앙 국면에서는 R의 정의를 계산해 R 출발이 아님을 확인한다.
- 손 증명 문장과 엔진의 대조(표 69행, R 밖 하위 주장 41개)는 `.review/start_entries_20261126/chk_chapter.py`가 했고, 이 검사기에 들어 있지 않다. 그것은 측정이다.

## 기록

- [records/EXECUTIONS.json](records/EXECUTIONS.json): 2026-11-26 전체 검사, `PASS`. 엄격 빌드(667초), 의존성과 공리(선언 270개가 허용 모듈 11개와 표준 공리 셋만 씀, 대조군 `RWhole.nonloss`는 금지 모듈로 잡힘), 예제 10개(참 1, 거짓 주장 거부 9), `leanchecker Abalone.RStartCentral`(714초)를 포함한다. 전체 1,452초, 메모리 최대 1.59 GB였다.
- 이 기록은 검수 반영 뒤의 모듈과 장으로, **해시 고정 전**의 `check.py`로 돌렸다. 그래서 기록 안의 `check.py` 해시(`8e193073…`)는 지금 파일과 다르다. 고정 때 바뀐 것은 `MODULE_SHA`, `CHAPTER_SHA` 두 줄이고, 단위 B에서 장의 고정 범위(1–4절 조각)와 이름 확인 범위(8.1절)를 바꿨다. 모듈, 예제, `deps.lean`의 해시는 지금 파일과 같다. 장은 단위 B와 1.1절의 (NV) 통합에서 바뀌었다. 기록 안의 장 해시(`43f7d97b…`)는 그 전 장 전체의 것이다.
- 해시를 고정한 뒤에는 `--static-only`만 다시 돌려 통과했다(2026-11-26). 이 실행은 기록 파일을 남기지 않는다. 빌드, 의존성, 예제, 커널 재검사는 고정 뒤 다시 돌리지 않았다.
- 단위 B에서 `CHAPTER_SHA`를 1–4절의 해시로 바꾸고 이름 확인을 8.1절로 좁혔다. 그 뒤에도 `--static-only`만 다시 돌려 통과했다. 모듈과 예제는 바뀌지 않았다.
- 1.1절 (NV) 통합으로 장 해시만 바뀌어 `CHAPTER_SHA`를 다시 고정한 뒤 `--static-only`를 돌려 통과했다(2026-11-27). Lean 모듈, 예제, `deps.lean`의 해시는 `EXECUTIONS.json`과 같다. 전체 검사는 다시 돌리지 않았다.
- 장의 0절(정리 S와 따름정리 R의 진술)과 8.1절은 이 검사기가 고정하지 않는다. 단위 B의 검사기가 장 전체를 고정한다([r_start_outer](../r_start_outer/README.ko.md)).
- 검수 전 판으로 돌린 실행 둘은 기록으로 쓰지 않는다. 모듈만 빌드한 것(701초, 최대 1.57 GB)과, 커널 재검사를 뺀 시험 실행(`PASS_WITHOUT_REPLAY`)이다.
- 검수 기록: [records/DOC_REVIEW.ko.md](records/DOC_REVIEW.ko.md).
