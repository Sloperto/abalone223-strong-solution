# abalone223 크로스체크 리뷰 패키지 (2026-10-23)

대상: `abalone223_crosscheck_20261022.zip` (SHA-256 `2b4f6a32d658154ab1c9a9d5fce1eaf54f0cd15c2734a3e937757a21f13e5177`).
결론과 검사 표는 [REPORT.ko.md](REPORT.ko.md)에 있다. 이 패키지는 그 보고의 근거(직접 쓴 스크립트, 실행 기록, 대조 데이터)다.
원본 패키지와 Lean 도구 모음, 63MB 내보내기 파일(`main.ndjson`)은 넣지 않았다. 내보내기 파일은 해시만 남겼다.

## 들어 있는 것

| 경로 | 내용 |
|---|---|
| `REPORT.ko.md` | 검증 보고(결론, 검사 16개, 남은 신뢰 경계) |
| `scripts/solve_indep.py` | 패키지 코드를 보지 않고 새로 쓴 이동 생성기와 역행 해법기 |
| `scripts/cmp_tb.py` | 독립 해법기 결과와 `results/tablebase.tsv`의 국면별 대조 |
| `scripts/DumpMoves.lean` | Lean `Rules.successors`를 8,400국면 전부에 실행해 출력 |
| `scripts/cmp_moves.py` | Lean 출력과 독립 이동 생성기의 전이 대조 |
| `scripts/check_index.py` | `PACKAGE_INDEX.json`의 해시·크기·누락 파일 검사 |
| `scripts/names.py` | 내보내기 파일에 선언된 공리 이름 확인 |
| `data/indep.json` | 독립 해법기의 요약과 8,400국면 값·거리 |
| `data/lean_moves.tsv` | Lean 이동 생성기 출력(앞 세 줄은 컴파일 경고) |
| `logs/build.log` | 캐시 없는 `lake build` (86/86, 95분) |
| `logs/audit.out` | `Audit.lean` 출력(949개 선언의 공리) |
| `logs/leanchecker.log` | `leanchecker AbstractGame`, `leanchecker Abalone` |
| `logs/reproduce.log` | `tools/reproduce.py` 32명령 |
| `logs/pyx_*.log` | 패키지의 `python_crosscheck.py` 다섯 개 |
| `kernel/` | `leanexport`, con-ron, con-leche, nanoda 실행 기록과 nanoda 설정 |
| `SHA256SUMS` | 이 패키지 파일들의 해시 |

## 다시 실행하는 법

Lean 4.35.0 공식 릴리스(`lean-4.35.0-windows.zip`, SHA-256 `5fc033e93e1a7bc59c5ebf311103d2c9cd18d4b3eddda4ffa3414e8adb0ef79e`)의 `bin`을 PATH에 둔다.
대상 패키지를 빈 폴더에 풀고 `abalone223_strong_solution/`을 `<PKG>`라 하자.

```bash
python -I scripts/check_index.py <PKG>
python -I scripts/solve_indep.py indep.json
python -I scripts/cmp_tb.py indep.json <PKG>/results/tablebase.tsv
```

`<PKG>/formal`에서:

```bash
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env leanchecker AbstractGame
lake env leanchecker Abalone
lake env lean --run <이 패키지>/scripts/DumpMoves.lean > lean_moves.tsv
lake env leanexport Abalone -- Abalone.StrongSolution.strong_solution Abalone.StrongSolution.exclusive Abalone.StrongSolution.counts Abalone.StrongSolution.allBoards_cover Abalone.StrongSolution.allBoards_nodup Abalone.Distance.optimal_W Abalone.Distance.optimal_L Abalone.Distance.distance_le_twelve Abalone.Distance.win_within_twelve Abalone.Distance.twelve_count Abalone.Distance.root_exact Abalone.RuleEquivalence.game_move_iff AbstractGame.FiniteWin.not_nonloss_other AbstractGame.Nonloss.not_finiteWin_other > main.ndjson
```

그다음:

```bash
python -I scripts/cmp_moves.py lean_moves.tsv
python -I scripts/names.py main.ndjson
con-ron --verified --jobs=8 main.ndjson
con-leche --verified --jobs=8 main.ndjson
```

`cmp_moves.py`는 같은 폴더의 `solve_indep.py`를 불러 쓴다. 로그에 찍힌 절대 경로는 실행한 PC의 세션 임시 폴더다.

작성: Claude (claude-opus-5-5). AI의 검토이며 외부 인간 심사가 아니다.
