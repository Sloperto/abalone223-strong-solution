# 외부 크로스체크 세 건과 대응 (2026-10-22–23)

대상: 크로스체크 패키지 `abalone223_crosscheck_20261022.zip`(SHA-256 `2b4f6a32d658154ab1c9a9d5fce1eaf54f0cd15c2734a3e937757a21f13e5177`, [패키지 안내](../../docs/CROSSCHECK_PACKAGE.ko.md)).
그 뒤 10-24판에 대한 네 번째 검토는 [10-24 기록](../external_crosscheck_20261024/README.ko.md)에 있다.
사용자가 별도 세션 셋에 맡겨 받은 결과를 그대로 [records/](records/)에 보존하고, 이 문서에 요약과 대응을 적는다. 세 검토 모두 AI의 검토이며 외부 인간 심사가 아니다.
받은 자료는 자료로만 다루었다. 실행한 외부 코드는 Opus 세션의 스크립트 넷뿐이며, 그 실행은 아래 2번에 적었다.

## 세 검토

| | 1. GPT-6 세션 | 2. Opus 5.5 클라우드 세션 | 3. Claude Code 로컬 세션 |
|---|---|---|---|
| 받은 ZIP의 SHA-256(전체는 [RECEIVED.sha256](records/RECEIVED.sha256)) | `f081e5c0…89ac` | `7fa63d40…ed956` | `7649db73…3819` |
| 환경 | Linux, Python 3.13.5, Lean 없음 | 클라우드 컨테이너. 사용자 전언으로 Lean 빌드는 메모리 부족으로 중단 | Windows 10, Python 3.11.4, 공식 릴리스에서 새로 받은 Lean 4.35.0 |
| 기록 | [gpt/REVIEW.ko.md](records/gpt/REVIEW.ko.md) | [opus/README.md](records/opus/README.md), [사용자 전언](records/opus/USER_RELAY.ko.md), 이쪽의 [실행 기록](records/opus/RUN_LOG.ko.md) | [local/REPORT.ko.md](records/local/REPORT.ko.md) |

### 1. GPT-6: 계산 재실행과 세 번째 엔진

- 매니페스트와 패키지 색인이 모두 맞고, Lean·Python 소스가 재현을 마친 시험 패키지와 같은 바이트다.
- `verify.py`, `independent.py`, `verify_written_proof.py`(일반·`-OO`)와 다섯 `python_crosscheck.py`, 문서 검사 둘이 PASS다. 퇴장 증거 한 줄을 일부러 바꾼 임시 사본은 거부되었다.
- 새로 쓴 세 번째 엔진(`third_engine.py`)으로 W/D/L 4,880 / 1,820 / 1,700, 모든 거리, 최대 12의 24국면을 다시 얻었다.
  이 엔진은 Lean의 `LevelTable.lean`·`DistanceTable.lean` 리터럴을 직접 해독해 8,400국면을 대조했고, 불일치는 0이다.
- Lean 커널은 실행하지 못했다(NOT_RUN). `tools/reproduce.py` 32명령도 실행 시간 제한으로 끝나지 않아 32/32 PASS를 주장하지 않았다. 반례는 없었다.

### 2. Opus 5.5: R 정의의 독립 재구현

- 받은 것은 코드와 README뿐이었다. 아래 두 줄은 Opus 세션의 원문이 아니라 사용자가 대화로 전한 말이다([사용자 전언](records/opus/USER_RELAY.ko.md)).
  - 같은 개수를 Lean 밖에서 독립 계산으로 확인했다: W 4,880 / L 1,700 / Z 1,820, 목록 중복 없음, 24, 1,784.
  - 그 넷을 세는 `decide +kernel` 증명서가 메모리 부족으로 끝나지 않아 `lake build`, `Audit.lean`, `leanchecker Abalone`을 끝내지 못했다.
- 받은 스크립트 넷은 이쪽에서 다시 실행했다([실행 기록](records/opus/RUN_LOG.ko.md)).
  - 실행 방식: 원본은 [opus/](records/opus/)에 그대로 두고, 작업 폴더의 사본에서 컨테이너 경로 두 줄만 고쳐 `python -I -B`로 돌렸다(`structural.py`는 파일을 UTF-8로 읽도록 `-X utf8`을 더함).
  - `solver.py`: 독립 해법기. W/D/L과 최대 12의 24국면이 같다.
  - `claims.py`: 영역 분포 B·S·N·E가 v1 본문의 표와 같다. 거리 12의 24국면은 세 뿌리의 대칭 궤도이고, 값이 보드 대칭에 대해 일관된다.
  - `rdef.py`: v1의 R₀∪C를 [LEMMA_R_INVARIANT](../../proofs/LEMMA_R_INVARIANT.md) 1–2절과 v1.1 7절의 산문에서 다시 구현했다(파일 첫 줄; 저장소 코드를 보지 않았다는 것은 그 세션의 진술). R₀ 1,772개(IV 404, V 1,104, III 44, II 220)와 C 12개, 합 1,784개가 `RSourceTable.lean`의 비트와 **국면마다 같다.**
  - `structural.py`: v1의 S·N·E 구조 정의가 실제 W/L과 맞는다.

### 3. Claude Code 로컬: 독립 Lean 재빌드와 독립 커널

- 패키지를 세션 임시 폴더에 새로 풀어 그 안에서만 실행했다.
- **캐시 없는 `lake build`:** 86개 작업 모두 성공, 경고 0, 95분.
- **`Audit.lean`:** 949개 선언 중 848개가 표준 공리 셋(`propext`, `Classical.choice`, `Quot.sound`)만 쓰고, 101개는 공리를 쓰지 않는다.
- **`leanchecker AbstractGame`, `leanchecker Abalone`:** 둘 다 통과, 두 라이브러리 합계 52분.
- **독립 커널 검사기:** 주요 정리 14개를 표준 라이브러리 의존까지 `leanexport`로 내보내(4,316개 선언) Lean과 별개인 검사기 둘에 넣었다.
  - `con-ron --verified`: 수용.
  - `con-leche --verified`: 수용.
  - 세 번째 nanoda는 스택 넘침으로 판정을 내지 못했다. 거부가 아니다.
- **Lean 이동 생성기의 전수 대조:** Lean의 `Rules.successors`를 8,400국면 전부에서 실행해, 독립 이동 생성기와 비교했다. 전이 55,740개(강제 패스 4개 포함)에서 불일치 0, 중복 0이다.
  - GPT 엔진의 55,736은 강제 패스를 뺀 수다.
  - Opus `solver.py`의 55,272는 세는 방식이 다르다. 퇴장 전이 3,000개를, 퇴장 수가 있는 2,532국면마다 하나로 센다(비퇴장 52,740 + 2,532).
- `tools/reproduce.py` 32명령과 다섯 Python 대조가 PASS, 독립 해법기와 `results/tablebase.tsv`의 불일치는 0이다.

## 지적과 대응

| 지적 | 출처 | 대응 |
|---|---|---|
| 새 환경에서 Lean 커널을 다시 돌린 기록이 없다 | GPT F1 | 3번이 채웠다. 독립 재빌드·재검사에 독립 커널 둘까지 더했다(내보내기 도구 `leanexport`는 믿는다) |
| 규칙의 수학적 모델은 사람의 원문 대조에 기댄다. 규칙 정의를 첫 쪽에 고정하라 | GPT F2, 로컬 남은 경계 1 | README 첫머리에 규칙 요약과 정의 위치를 두었다. [END_TO_END](../../formal/END_TO_END.ko.md)의 신뢰 경계 1번에 이동 생성기 전수 대조를 적었다. 해석 자체는 여전히 사람의 판단이다 |
| R 소속 표 = Python 출력, Python = v1 산문은 증명 밖이다 | GPT F3, 로컬 남은 경계 3 | 세 단계 경계는 그대로 둔다. "Python = 산문" 고리는 2번의 독립 재구현(LEMMA_R_INVARIANT·v1.1 산문에서)이 1,784칸 모두 같음을 보였다. 증명은 아니므로 그렇게 적었다 |
| 2026-10-18 범위 문서가 현재 상태처럼 읽힌다. START_HERE의 날짜가 섞였다 | GPT F4 | [WHAT_IS_NOT_PROVED](../../docs/WHAT_IS_NOT_PROVED.md) 맨 위에 적용 시점 안내를 넣었다(본문은 그대로). START_HERE 머리말 날짜를 고쳤다 |
| 증명서 검사로 참을 보인 것과 기하 논증을 옮긴 것을 동일시하지 마라 | GPT F5 | [END_TO_END](../../formal/END_TO_END.ko.md)에 두 경로의 그림을 넣었다 |
| 표준 시작 국면의 무승부를 다루는 Lean 정리가 없다 | 로컬 남은 경계 2 | [StartPosition.lean](../../formal/Abalone/StartPosition.lean)을 더했다(`start_draw`, [검사](../start_position/README.ko.md)). 논문 그림 5의 "Board C0"와 같다는 것은 2026-10-23 저장소 소유자가 눈으로 확인했다([규칙 출처 대조](../../docs/RULE_SOURCE_CHECK.md) 끝 절). 정리는 색 교환 사본 `adh/cgj`까지 다룬다 |
| 개수 증명서 넷이 메모리를 많이 쓴다 | 2번의 중단(사용자 전언) | [패키지 안내](../../docs/CROSSCHECK_PACKAGE.ko.md)에 메모리 사례를 적었다. 작성자 PC(31.9GB, [전언 기록](records/opus/USER_RELAY.ko.md)의 참고)에서는 두 세션 모두 통과했고, 그보다 작은 컨테이너에서는 중단된 사례가 있다. 최대 사용량은 재지 않았다 |
| 독립 커널이 표준 라이브러리 olean 신뢰를 메운다 | 3번(보고의 표현) | END_TO_END 신뢰 경계 4번에 "주요 정리 14개는 독립 커널 둘이 표준 라이브러리 의존까지 다시 확인했다, 내보내기 도구는 믿는다"고 적었다 |

## 기록

- [records/gpt/](records/gpt/): 검토문, 인계문, 세 번째 엔진, 실행 로그와 그 매니페스트.
- [records/opus/](records/opus/): 받은 스크립트 다섯과 README(원본 그대로), 사용자 전언, 이쪽의 실행 기록.
- [records/RECEIVED.sha256](records/RECEIVED.sha256): 받은 ZIP 셋의 SHA-256.
- [records/local/](records/local/): 보고, 직접 쓴 스크립트, 빌드·감사·커널 로그, 대조 데이터. 63MB 내보내기 파일 `main.ndjson`은 받지 않았고 해시만 있다(`kernel/main.ndjson.sha256`). 파일 해시는 `SHA256SUMS`에 있다.
