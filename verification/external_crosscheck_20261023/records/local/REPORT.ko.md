# abalone223_crosscheck_20261022.zip 검증 보고

2026-10-23, Claude (claude-opus-5-5), Claude Code 데스크톱. 패키지를 세션 임시 폴더에 새로 풀어 그 안에서만 실행했다.
환경: Windows 10, Python 3.11.4, Lean 4.35.0(GitHub 공식 릴리스를 새로 내려받음, 작성자 사본과 SHA-256 동일 `5fc033e9…f79e`).

## 결론

강한 해결(W 4,880 / D 1,820 / L 1,700), 정확 종료 거리, 최대 12(24국면)에 대한 Lean 정리가 캐시 없는 빌드와 네 가지 커널 검사를 통과했다. 독립 구현과의 대조에서도 불일치가 없었다.

## 실행한 검사

| # | 검사 | 결과 |
|---|---|---|
| 1 | ZIP SHA-256 대조 | `2b4f6a32…5177`, 작성자 `.sha256` 파일과 일치 |
| 2 | `PACKAGE_INDEX.json`(1,218개 항목) 해시·크기 | 전부 일치, 목록 밖 파일 없음 |
| 3 | `tools/check_manifests.py` | PASS(5개 매니페스트) |
| 4 | Lean 소스 검색: `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`extern`/`unsafe`/`opaque`/메타프로그래밍 | 없음. 외부 import는 `Std` 하나 |
| 5 | **독립 해법기**(직접 새로 작성, 패키지 Python 미참조) | W 4,880 / D 1,820 / L 1,700, 최대 거리 12, 24국면, 강제 패스 국면 4개, 표준 시작 cgj/adh는 양쪽 차례 모두 D |
| 6 | 동봉 `results/tablebase.tsv` vs 독립 해법기 | 8,400국면 값·거리 불일치 0 |
| 7 | **Lean `Rules.successors` vs 독립 이동 생성기**(Lean 실행 결과를 덤프) | 8,400국면, 55,740개 전이, 불일치 0, 중복 0 |
| 8 | `tools/reproduce.py` | 32명령 PASS |
| 9 | `verification/{strong_solution,distance,r_source,center_win,structural_win}/python_crosscheck.py` | 5개 PASS, 표 바이트 동일 재생성 |
| 10 | **캐시 없는 `lake build`** | 86/86 성공, 경고 0, 95분 |
| 11 | `Audit.lean`(`-DwarningAsError=true`) | 949개 선언: 표준 3공리 이하만 사용 848개, 공리 없음 101개 |
| 12 | `leanchecker AbstractGame`, `leanchecker Abalone` | 둘 다 통과(52분) |
| 13 | 주요 정리 14개의 전이 의존 전체를 `leanexport`로 내보낸 뒤 **con-ron --verified** | 4,316개 선언 수용(10.7분) |
| 14 | 같은 내보내기를 **con-leche --verified**로 검사 | 4,316개 선언 수용(17분) |
| 15 | 같은 내보내기를 nanoda_bin으로 검사 | 38분 뒤 스택 넘침으로 중단. **판정 없음**(거부가 아님) |
| 16 | 내보낸 파일의 공리 선언 | `propext`, `Classical.choice`, `Quot.sound` 셋뿐 |

13·14번의 내보내기에는 표준 라이브러리 의존까지 포함된다. 따라서 `leanchecker`가 표준 라이브러리 olean을 믿는다는 신뢰 경계(END_TO_END의 4번)는 주요 정리에 대해서는 독립 검사기로 메워졌다.

## 읽고 확인한 것

- `AbstractGame/Core.lean`의 정의(기억 전략, `Nonloss`, `WinWithin`, `FiniteWin`, 무한 진행은 무승부)는 표준적이며 허점을 찾지 못했다.
- `Rules.lean`: 1–3개 직선 무리, 6방향, 엄격한 수적 우위로만 밀기, 자기 구슬 퇴장 금지, 단일 구슬은 밀기 불가, 첫 퇴장 승리, 합법 수가 없으면 강제 패스. 표준 Abalone 이동 규칙에 프로젝트의 보완 규약을 더한 해석과 일치한다(7번에서 전수 대조).
- `W`/`L`은 실제 게임 위의 재귀(`wle`/`lle`)로 정의된다. 단계 표·거리 표는 커널이 확인하는 증명서일 뿐이고, 정리의 진술은 표를 믿지 않는다. `dist`는 표 값이지만 `optimal_W`/`optimal_L`이 그 의미를 "그 ply 안에 강제 승리 가능 ⇔ dist ≤ n"으로 고정한다.
- 세 분류의 의미상 배타성은 `FiniteWin.not_nonloss_other`로 따른다.
- 출처 논문(arXiv:2308.03208v1, 패키지가 인용한 해시와 같은 PDF) §3도 2×2×3 시작 국면을 D로 보고한다.

## 남은 신뢰 경계와 이번에 확인하지 않은 것

1. **규칙 해석.** 첫 퇴장 승리, 강제 패스, 반복 무시는 프로젝트가 정한 보완 규약이다. 이 해석이 "원하는 게임"인지는 사람이 정할 문제다.
2. **표준 시작 국면 = 논문 C0.** 패키지는 cgj/adh를 쓴다. 논문 그림 5와의 대응은 그림을 보지 않아 확인하지 않았다. Lean에는 시작 국면을 이름으로 다루는 정리가 없다(값 D는 독립 해법기로만 확인했다).
3. **R 소속.** "Lean R = 비트 표"는 커널, "비트 표 = Python 출력"은 9번 재생성으로 확인했다. "Python = v1 산문 정의"는 확인하지 않았다. 강한 해결과 거리 정리는 R을 쓰지 않는다.
4. **사람이 읽는 증명(v1/v1.1, 증명 문서 77장)의 논증**은 이번 범위에서 정독하지 않았다.
5. nanoda_bin은 판정을 내지 못했다(15번).

모든 산출물은 세션 임시 폴더(`…\scratchpad\`)에 있고, 원본 ZIP과 `D:\CODEX`는 읽기만 했다.
