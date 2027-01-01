# proofs_v2 여덟 모듈의 라이브러리 편입 검사 (2026-11-30)

> **상태.** 완료(2026-11-30). 라이브러리 전체의 커널 재검사까지 `PASS`다. 실행 수치는 아래 "기록"에 있다.

`proofs_v2/`의 여덟 Lean 모듈을 라이브러리 뿌리 [`formal/Abalone.lean`](../../formal/Abalone.lean)에 넣은 단위의 검사기다. 장과 모듈의 안내는 [proofs_v2 입구](../../proofs_v2/README.ko.md)에 있다.

## 범위

- 여덟 모듈은 `RBaseGates`, `RStartCentral`, `RStartOuter`, `LowerHuman`, `EBDefense`, `SDefense`, `StrongHuman`, `UpperHuman`이다. 각 모듈의 수학은 그 단위의 검사기가 따로 확인했다: [r_brace_gates](../r_brace_gates/README.ko.md), [r_start_entries](../r_start_entries/README.ko.md), [r_start_outer](../r_start_outer/README.ko.md), [lower_human](../lower_human/README.ko.md), [eb_defense](../eb_defense/README.ko.md), [s_strong](../s_strong/README.ko.md), [upper_human](../upper_human/README.ko.md).
- 이 단위는 새 정리도 새 증명도 더하지 않는다. 바뀐 파일은 뿌리의 import 여덟 줄, 감사 파일 [`formal/Audit.lean`](../../formal/Audit.lean)의 뒤에 붙인 줄, 네 검사기(`lower_human`, `eb_defense`, `s_strong`, `upper_human`)가 고정해 둔 뿌리의 해시다. 문서로는 일곱 검사기의 머리 주석과 README의 한 문장, 그리고 안내 문서를 고쳤다.
- 여덟 모듈, 여섯 장, 앞선 모듈, `proofs/`, `lakefile.toml`, `lean-toolchain`은 그대로다.

## 확인하는 것

[check.py](check.py)는 다음을 차례로 돌린다. Lean 명령은 스레드 하나(`LEAN_NUM_THREADS=1`), 낮은 우선순위로 돈다. 단계마다 출력 폴더에 `.log`를 남기고 `EXECUTIONS.json`을 다시 쓴다.

1. **정적 확인**
   - 뿌리는 앞선 70개 import 다음에 여덟 모듈을 import하고, 다른 줄이 없다. 앞 70줄은 편입 전 파일의 바이트 그대로다(해시). 여덟 모듈은 자기가 import하는 모듈보다 뒤에 온다.
   - 여덟 모듈과 여섯 장의 SHA-256이 고정값과 같다. `proofs/` 79개 파일, `lakefile.toml`, `lean-toolchain`도 그대로다.
   - 여덟 모듈의 소스(주석 제외)에 `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `debug.skipKernelTC`가 없다.
   - 감사 파일의 앞부분은 편입 전 파일의 바이트 그대로다(선언 2,650개). 뒷부분은 주석 한 줄, `#check @` 줄, 그리고 여덟 모듈의 정리 1,382개 모두의 `#print axioms` 줄이다. 정리는 모듈마다 소스의 순서대로 하나씩 있고, 앞부분과 겹치지 않는다.
     - 모듈별 정리 수는 153, 139, 137, 31, 164, 144, 429, 185다. 소스의 `theorem`은 모두 첫 칸에서 시작하고 `private`이 없다.
   - 예제는 모두 뿌리 `Abalone`만 import한다.
2. **판과 엄격 빌드**
   - `lake env lean --version`이 4.35.0이다.
   - `lake build`로 두 라이브러리 전체를 빌드한다(`autoImplicit=false`, 경고는 오류).
   - 빌드된 모듈의 목록을 본다. 두 뿌리가 import하는 모듈이 모두 빌드되어 있고, 빌드된 모듈마다 소스가 있다. 뿌리가 닿지 않는데 빌드된 모듈은 기록에 적는다(5단계 참조).
3. **공리 감사**
   - `lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean`의 보고가 감사 파일에 적힌 4,032개(앞선 2,650과 새 1,382)와 정확히 같고, 모두 표준 공리 셋(`propext`, `Classical.choice`, `Quot.sound`) 안에 있다.
4. **뿌리만으로 부르는 예제** ([fixtures.py](fixtures.py))
   - 참 예제 하나: `import Abalone` 하나로 `RBaseGates`, `RStartOuter`, `LowerHuman`, `EBDefense`, `SDefense`, `StrongHuman`, `UpperHuman`의 정리를 부른다. 강한 해결과 상한을 묶은 진술(둘 차례인 쪽의 11 ply 안 승리, 상대의 12 ply 안 승리, 두 쪽 비패 가운데 하나)과, 새 최대 12가 옛 `MaximumTwelve`의 명제라는 것도 여기서 통과한다. 거부 예제의 두 주장이 거짓이라는 것, 네 표준 시작 가운데 W가 없다는 것도 증명한다.
   - 거부 예제 둘: "표준 시작 `cgj/adh`(흑 차례)가 W다"는 커널이 거짓임을 증명해야 한다(판정 "proved that the proposition … is false"). "모든 유한 승리가 11 ply 안이다"는 타입 검사가 실패해야 한다.
5. **두 라이브러리의 커널 재검사** (`--skip-replay`이면 건너뛰고 상태는 `PASS_WITHOUT_REPLAY`, `kernel_replay`는 `NOT_RUN`)
   - `lake env leanchecker AbstractGame`, `lake env leanchecker Abalone`.
   - `leanchecker <이름>`은 그 이름 아래에 빌드된 모듈을 모두 다시 검사한다. 뿌리가 import하는 것만 보는 것이 아니다. 그래서 2단계가 빌드된 모듈의 목록을 확인하고 기록한다.
     - 이것은 도구의 동작이고, 이 검사기가 증명하는 것은 아니다. 근거는 관찰이다. 선언이 하나도 없는 뿌리 `Abalone`의 재검사가 여러 시간 걸리고, 없는 이름을 주면 "Could not find any oleans for"로 실패한다.
     - 검사기가 보는 것은 목록이다. 빌드된 모듈이 두 뿌리가 닿는 모듈을 모두 담고, 소스 없는 모듈이 없어야 한다.

끝에서 검사한 입력(`formal/`의 모든 `.lean`, 여섯 장, Lake 파일, 이 검사기, `io_utils.py`)의 바이트와 빌드된 모듈의 목록이 실행 전과 같은지, `proofs/`의 다이제스트가 고정값 그대로인지 본다.

## 실행

```text
python -X utf8 -B verification/v2_library/check.py --lake <lake.exe> --output .review/<새 폴더>
python -X utf8 -B verification/v2_library/check.py --lake <lake.exe> --output .review/<새 폴더> --skip-replay
python -X utf8 -B verification/v2_library/check.py --static-only --output .review/<만들지 않는 폴더>
```

- 전체 실행은 `Abalone`의 재검사 때문에 여러 시간이 걸리고 메모리를 20 GB 넘게 쓴다(2026-11-30에 8시간 31분, Lean 프로세스의 작업 집합 합이 최대 21.86 GB였다). 다른 Lean 실행과 함께 돌리지 않는다.
- 출력 폴더는 `.review/` 아래의 새 폴더여야 한다.

## 신뢰 경계

- 믿어야 하는 것은 Lean 4의 커널과 `leanchecker`, 표준 공리 셋, 그리고 진술이 뜻하는 바다([proofs_v2 입구](../../proofs_v2/README.ko.md) 5.2절).
- 이 검사기(Python)는 증명이 아니다. 뿌리의 줄, 해시, 감사 파일의 목록, Lean의 출력을 본다. 변조를 막는 장치가 아니라 실수를 잡는 장치다.
- 편입 뒤에는 `leanchecker Abalone` 한 번이 여덟 모듈의 선언까지 다시 검사한다. 편입 전에는 모듈마다 단독 재검사(`leanchecker Abalone.X`)의 기록에 기댔다.
- 재검사는 빌드해 둔 `.olean`을 읽는다. 처음부터 다시 빌드한 재현(`replay_fresh`)은 아니다.

## 이 검사가 말하지 않는 것

- 여덟 모듈의 정리가 장의 진술과 같은지, 금지 모듈과 금지 상수에 닿지 않는지는 보지 않는다. 그것은 각 단위의 검사기가 본다.
- 장의 손 증명을 읽지 않는다.
- 감사 파일의 앞선 2,650개가 앞선 모듈의 공개 정리 전부인지는 보지 않는다. 앞부분이 편입 전 파일과 같다는 것만 본다.
- 일곱 단위의 기록(`records/EXECUTIONS.json`)은 편입 전의 실행이다. 이 단위는 그 실행을 다시 하지 않는다. 네 검사기에서 바꾼 것은 뿌리의 고정 해시 한 줄씩이다. 그 밖에 일곱 검사기의 머리 주석과 README에서 "뿌리가 모듈을 import하지 않는다"는 문장을 고쳤다. 검사의 논리는 그대로다.
- 세 장(`EB_DEFENSE` 7절, `S_STRONG_SOLUTION` 12절, `DISTANCE_UPPER` 12절)에는 `formal/Abalone.lean`이 그 모듈을 import하지 않는다는 문장이 남아 있다. 편입 전의 서술이다. 장은 기록의 입력이라 고치지 않았다.

## 기록

- **2026-11-30 전체 실행: `PASS`.** 기록은 [records/EXECUTIONS.json](records/EXECUTIONS.json)이다.
  - 명령은 `check.py --lake D:\TOOLS\elan\bin\lake.exe --output .review/v2_library_full_1`이다. 스레드 하나, 낮은 우선순위로 돌았다.
  - 전체 30,686초(약 8시간 31분)다. 단계별로는 판 2.8초, 엄격 빌드 3.3초, 공리 감사 42.3초, 참 예제 52.9초, 거부 예제 28.2초와 1.6초, `leanchecker AbstractGame` 27.6초, `leanchecker Abalone` 30,527.1초다.
    - 엄격 빌드가 짧은 것은 앞서 빌드해 두었기 때문이다. 뿌리의 재빌드는 2026-11-29의 시험 실행에서 22초였다(130 jobs).
  - 공리 감사의 선언은 4,032개(앞선 2,650, 새 1,382)이고 모두 표준 공리 셋 이하다. 공리를 쓰지 않는 것이 203개, 셋을 모두 쓰는 것이 3,548개다.
  - 빌드된 모듈은 128개다(`Abalone` 아래 109, `AbstractGame` 아래 19). 두 뿌리가 닿는 것이 127개이고, 닿지 않는데 빌드된 것은 `Abalone.RTIProbe` 하나다. `leanchecker`의 동작대로면 재검사는 128개를 모두 본다("확인하는 것" 5단계).
  - 예제는 참 1, 거부 2다.
  - 입력 143개(`formal/`의 `.lean` 131개, 여섯 장, Lake 파일 셋, 이 검사기의 두 파일, `io_utils.py`)의 해시가 실행 전후에 같았다(`input_bytes_unchanged`).
  - 메모리는 실행을 시작한 래퍼가 5초마다 잰 것이고 기록 파일에는 없다. Lean 프로세스의 작업 집합 합은 최대 21.86 GB, 커밋은 최대 22.37 GB였다. 단일 프로세스로는 작업 집합 21.81 GB, 커밋 22.35 GB다. 페이지파일 사용은 최대 1.0 GB, 시스템의 여유 메모리는 최소 0.2 GB였다. 메모리 상한은 두지 않았다. 래퍼가 잰 전체 시간은 30,691초다.
    - 래퍼와 그 요약(`SUMMARY.txt`, `memory.log`)은 추적하지 않는 `.review/`에 있다.
- **2026-11-29 재검사 없는 실행: `PASS_WITHOUT_REPLAY`.** 113초, 메모리 최대 5.32 GB. 기록은 추적하지 않는 `.review/v2_library_dry_1`에 있다.
- 편입 전의 마지막 전체 재검사는 2026-11-24였다([structural_classes의 기록](../structural_classes/records/EXECUTIONS.json)). `leanchecker Abalone`이 20,831초, `leanchecker` 프로세스의 작업 집합이 최대 21.3 GB였다([STRUCTURAL_ROUND](../../docs/STRUCTURAL_ROUND.ko.md)의 기록). 이번은 그보다 9,696초 길고, 같은 종류의 값(단일 프로세스)은 21.81 GB다.
- 문서 검수(2026-11-30): 읽기 전용 서브에이전트 한 번. 지적 9건을 근거와 대조해 모두 반영했다. 틀린 수치는 없었고, 근거보다 넓은 표현을 좁혔다. 검수 기록은 추적하지 않는 `.review/`에 있다.
