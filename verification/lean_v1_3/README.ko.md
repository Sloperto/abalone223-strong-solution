# v1.3 라이브러리 검사기

v1.2 뒤에 `formal/`의 모듈 33개의 증명을 가볍게 고쳤다(2026-12-25~27). 진술과 정의는 그대로다. 이 검사기는 그 말을 확인하고, v1.2 검사기들이 보던 것을 지금 파일 위에서 다시 본다.

```text
python -X utf8 -B verification/lean_v1_3/check.py --output .review/lean-v13-NEW
```

`--static-only`는 1단계만, `--replay core|full`은 커널 재생까지 한다. `--jobs`는 동시에 돌릴 Lean 프로세스 수다(기본 2). 재생을 하지 않은 기록은 `PASS_WITHOUT_REPLAY`로 끝난다. 재생을 `formal/run_leanchecker.py --target full --json 파일`로 따로 했으면 `--replay-record 파일`로 넘긴다. 모듈 127개(뿌리 두 개의 import 폐포, `lake build`가 만드는 것과 같다)가 한 번씩 재생되었는지, 기록의 `.lean`과 `.olean` 해시가 지금 파일과 같은지 다시 확인한 뒤에만 받아들인다.

## 왜 새 검사기인가

v1.2의 검사기 12개는 v1.2 파일의 SHA-256, 정리 목록, 증명의 모양(`by decide +kernel`)을 고정한다. 그래서 지금 파일에서는 실패한다. 해시만 고쳐서는 통과하지 않고, 고치면 v1.2 기록과의 연결도 끊어진다. 그대로 두고 여기서 이어 붙인다.

- `verification/v2_library`
- `proofs_v2` 단위 일곱: `r_brace_gates`, `r_start_entries`, `r_start_outer`, `lower_human`, `eb_defense`, `s_strong`, `upper_human`
- `structural_argument`, `structural_chapter`, `structural_classes`
- `maximum_twelve`

## 보는 것

1. **정적.**
   - 지금 파일이 `pins.json`의 해시와 같다. 바뀌지 않은 파일은 2026-11-30 v1.2 커널 재생 기록의 해시와 같다.
   - `v1_2_sources.zip`의 v1.2 원본과 견준다. v1.2의 선언이 모두 있고, import와 종류와 진술이 같다. 정의는 본문까지 같다. 사라진 것은 private 보조정리 `count_formula` 하나다.
   - 늘어난 것은 정리·정의·구조체뿐이고 속성이 없다. 늘어난 이름이 옛 진술 안에서 다르게 읽힐 수 없다.
   - v1.2 검사기 11개의 정적 단계가 v1.2 원본 위에서 고치지 않은 채 통과한다. 장의 표와 정의의 대조가 여기 있다. 정의가 v1.2와 같으므로 그 결과가 지금 파일로 이어진다.
   - 변조한 소스 10가지를 거부한다. 그중 하나는 `agreeB`를 늘 참인 함수로 바꾼 것이다. 이 실수가 작업 중에 실제로 있었고 2026-12-27 감사에서 잡혔다.
2. **Lean.**
   - 엄격 빌드, 공리 감사 4,032개(여섯 공리 조합의 개수까지), v1.2 기록과 같은 `#check` 출력.
   - v1.2 단위의 의존성 보고를 그 단위의 판정 함수로 본다. 새로 생긴 정리는 따로 모아 같은 금지 목록으로 본다. 예외는 `RStartCentral`과 `RStartOuter`에서 Lean이 만든 등식 하나씩(`match_1.eq_5`)이다. 금지 모듈에 닿지만 다른 정리가 쓰지 않는다.
   - `agreement_deps.lean`: `agreeB`와 그 120줄이 `Rules.successors`에 닿고, 120줄은 `agree`에서 나오며, `agree`와 결과 정리는 그 줄에 기대지 않는다.
   - v1.2 단위의 예제 모두. 참 예제는 통과하고 거짓 예제는 정해진 이유로 거부되어야 한다.
3. **표.** `verify_appD.py`와 `verify_ledgers.py`를 `-W error -OO`로 돌린다.
4. **재생(선택).** `run_leanchecker.py`를 부르고, 재생한 소스가 고정한 소스인지 해시로 맞춘다.

## 정리의 수

| 모듈 | 공개 | private | 이 중 새 공개 정리 |
|---|---:|---:|---:|
| RBaseGates | 166 | 16 | 13 |
| RStartCentral | 139 | 37 | 0 |
| RStartOuter | 137 | 36 | 0 |
| LowerHuman | 31 | 13 | 0 |
| EBDefense | 181 | 24 | 17 |
| SDefense | 150 | 13 | 6 |
| StrongHuman | 429 | 72 | 0 |
| UpperHuman | 185 | 37 | 0 |
| 합계 | 1,418 | 248 | 36 |

`Audit.lean`은 v1.2와 같은 1,382개를 적는다. 새 공개 정리 36개는 다른 모듈이 쓰는 보조정리라 공개로 두었고, 이름을 `pins.json`에 적었다. 그 공리는 단위 의존성 보고에서 본다.

## 믿는 것과 하지 않는 것

- 선언의 비교는 텍스트 비교다. 진술이 같은 뜻으로 읽힌다는 근거는 import, 정의, `open`, 새 이름의 검사다. 두 판의 컴파일된 타입을 직접 견주지는 않는다.
- `v1_2_sources.zip`이 v1.2라는 것은 v1.2 기록의 해시로 확인한다. `pins.json`은 검토한 뒤 손으로 부르는 갱신이다. 새 해시는 증명이 아니다.
- 이 검사기는 수학을 더하지 않는다.

## 배포본에 넣을 때

v1.2 배포본에는 이 검사기가 읽는 옛 단위 몇 개가 없었다. v1.3 배포본에는 다음이 함께 들어 있다(기록 폴더 `records/`는 `v2_library`의 것만 있으면 된다).

- `verification/structural_argument`, `structural_chapter`, `structural_classes`, `maximum_twelve`의 `.py`와 `.lean`
- `structural_chapter`가 import하는 파일: `structural_distance/geometry.py`, `structural_wl/geometry.py`, `proof_map/profile.py`, 그리고 `defender_shape_classification`, `defender_shapes`, `distance_bound`, `lemma_r_invariant`, `split_tactics_compression`, `threat_boundary`의 `check.py`

2026-12-27에 v1.2 배포본에 이 파일들과 지금 `formal/`을 더한 사본에서 `--static-only`가 통과했다.
