# 3단계: 정확한 종료 거리와 최대 12

2026-10-22. [3단계 완료 계약](DISTANCE_GOAL.ko.md)의 Lean 단위다([작업 순서](../docs/ROADMAP.ko.md)). 검증은 [distance 기록](../verification/distance/README.ko.md)을 따른다.
기존 증명 모듈은 바꾸지 않았다(라이브러리 목록과 Audit.lean에 줄만 추가).

## 결론

[2단계](STRONG_SOLUTION.ko.md)의 W·L 국면마다 거리 d(s)가 있다. 이긴 쪽(W이면 두는 쪽, L이면 상대)에 대해 모든 n에서 다음이 성립한다.

```text
(이긴 쪽에게 n ply 안에 반드시 이기는 전략이 있다)  ↔  d(s) ≤ n
```

`Distance.optimal_W`와 `optimal_L`이 이 정리다. 따라서 d(s)는 "승자가 서두르고 패자가 버틸 때"의 정확한 종료 거리, [v1.1](../proofs/GEOMETRIC_SOLUTION_V1_1.md) 1절의 d다.

| 정리 | 내용 |
|---|---|
| `distance_le_twelve`, `win_within_twelve` | 모든 W·L 국면에서 d ≤ 12. 이긴 쪽은 늘 12 ply 안에 이긴다 |
| `twelve_count` | d = 12인 국면은 8,400개 중 정확히 24개(2단계의 `allBoards_cover`·`allBoards_nodup`과 함께 읽는다: 목록이 살아 있는 국면 전부이고 중복이 없다) |
| `root_exact` | v1.1 12.2절의 세 뿌리 `abh/deg;B`, `ach/deg;B`, `chj/abd;B`: 회색은 12 ply 안에 이기지만 11 ply 안에는 이길 수 없다 |

그러므로 **최대 정확 거리는 12**이고, 그 값을 갖는 국면은 정확히 24개이며 세 뿌리가 그 안에 있다. v1.1 12.2절이 "원래 거리 증명서는 확인하지만 이번 상한만으로는 추론하지 않는다"고 적은 개수 주장(24개뿐)이 이번에 Lean에서 확인되었다.
그 24개가 세 뿌리의 대칭 사본이라는 것은 Lean에 보드 대칭 정리가 없어 확인하지 않았다(4단계 뒤의 실험 과제). **보충(2026-10-25):** [보드 대칭 정리](BOARD_SYMMETRY.ko.md)에서 증명했다(`SymmetryInvariance.twelve_iff_orbit_pos`). 그 뒤 거리 표 증명서를 대칭 대표만 확인하게 바꿨다([DISTANCE_SYMMETRY](DISTANCE_SYMMETRY.ko.md), 모듈 빌드 911초 → 320초).

## 증명의 길

1. **거리 표 증명서** ([DistanceTable.lean](Abalone/DistanceTable.lean), 생성 파일). 국면마다 d를 4비트로 적었다. [생성 스크립트](../verification/distance/generate_table.py)는 Lean과 별개인 Python 엔진의 해에서 만든다.
2. **커널 확인** ([DistanceCheck.lean](Abalone/DistanceCheck.lean), 당시 `DistanceFamilies.lean`). 살아 있는 국면마다 실제 후속을 한 번 계산한다. 흑 세 칸 120가족, 약 17분.
   **보충(2026-10-26):** 이 전수 증명서는 대칭 대표만 확인하는 증명서로 바뀌었고 빌드에서 빠졌다. 2026-10-27부터는 색 교환까지 쓴 [DistanceColorRep](Abalone/DistanceColorRep.lean)이다([DISTANCE_SYMMETRY](DISTANCE_SYMMETRY.ko.md)). 원래 파일은 커밋 `a6a51d9`에 있다.
   - W 국면: 끝나는 수가 있으면 d = 1이고, L 후속 가운데 가장 짧은 거리 + 1이 d와 같다. 다른 어떤 수도 d − 1보다 짧은 L 후속으로 가지 않는다.
   - L 국면: 모든 후속이 W이고 거리가 d − 1 이하이며, 하나는 정확히 d − 1이다.
   - 모든 W·L 칸이 1–12 안에 있다.
3. **상한** ([DistanceProof.lean](Abalone/DistanceProof.lean)의 `upper`). d에 대한 귀납과 [1단계](STRUCTURAL_WIN.ko.md)의 한 수 합성 정리.
4. **하한** (`lower`). 일반 정리 "n+1 안에 이기는 전략은 한 수 뒤에도 실제로 도달한 기억으로 n 안에 이긴다"([WinTail.lean](AbstractGame/WinTail.lean))와 n에 대한 귀납.
   이긴 쪽이 둔 수의 도착은 이긴 쪽에게 여전히 이기는 곳이어야 한다. 2단계의 분류에서 그곳이 W이면 상대의 유한 승리, Z이면 상대의 비패가 있어 모순이므로 L이다.
   상대가 둔 수는 표가 가리키는 가장 긴 후속을 고르면 된다.

v1.1 5절이 말한 "유한 시간 하한(순환을 허용하는 r에 대한 귀납)"이 4번의 전략 꼬리 귀납에 해당한다. 순환은 문제가 되지 않는다. 귀납은 국면이 아니라 남은 예산 n에 대해 하기 때문이다.

## 사람의 증명과 다른 점

v1.1 12절은 상한을 느린 양보와 우회(구조적 거리 상한), 하한을 중앙 하한 62행과 거리 하한 15행으로 설명한다. **Lean은 그 구조를 따르지 않는다.**
거리 표의 모든 칸을 실제 후속으로 확인해 "d가 정확한 거리"를 인증한다. 이 증명서 방식은 [2단계](STRONG_SOLUTION.ko.md)와 같고, 작업 순서 문서의 원칙에 적은 예외의 연장이다.
예제로 v1.1 12.2절의 두 중앙 하한 국면 `bef/aci;B`(d ≥ 5), `efg/abj;B`(d ≥ 7)가 정확히 5, 7임을 확인했다([고정 예제](../verification/distance/fixtures.py)).

## 정직하게 적어 둘 것

- 거리 표는 증명서다. 틀린 칸이 있으면 커널 확인이 실패한다. 다만 사람의 기하를 따라가지 않는다.
- 남은 신뢰 경계는 2단계와 같다: 형식 규칙의 자연어 대응, Lean 커널과 4.35.0 도구(GMP 가속 큰 수 연산과 대량 `decide +kernel` 포함), 표준 라이브러리 olean(`--fresh` 아님). 생성 스크립트와 Python 대조는 증명 밖이다.
- 전략은 존재로만 주어진다. 실행 가능한 전략을 내놓지는 않는다.
