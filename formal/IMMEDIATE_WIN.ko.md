# 즉시 퇴장의 1-ply 승리

2026-10-21. [다음 방향](../docs/NEXT_STEPS.ko.md)의 1번이다. 검증은 [immediate_win 기록](../verification/immediate_win/README.ko.md)을 따른다.
기존 Lean 모듈, v1, 증명표는 바꾸지 않았다. 새 모듈 세 개를 더하고 라이브러리 목록과 [Audit.lean](Audit.lean)에만 줄을 더했다.

## 결론

실제 게임 `Rules.game`의 살아 있는 모든 국면 s와 두 선수 p 각각에 대해 다음이 성립한다.

```text
(∃ σ : Strategy Rules.game p, WinWithin σ s 1)
  ↔ s의 차례가 p이고, 14개 퇴장 형태 중 하나가 성립한다(RMemory.immediate)
```

`ImmediateWin.winWithin_one_iff_player`가 이 정리다. 사람이 읽는 말로 하면 이렇다.

- **차례인 선수는 14개 형태 중 하나가 있으면 1 ply 안에 이긴다.** 어떤 응수도 필요 없이 그 퇴장을 둔다.
- **14개 형태가 없으면 1 ply 승리는 없다.** 형태 목록이 실제 수 생성기가 찾는 모든 승리 퇴장을 빠짐없이 담는다는 뜻이다.
- **차례가 아닌 선수는 1 ply 안에 결코 이기지 못한다.** 상대는 늘 합법 수가 있고, 그 수가 게임을 끝내면 퇴장시킨 쪽, 곧 상대가 이긴다.

색은 흑·회색 모두를 직접 다룬다. 따로 색 교환으로 옮길 필요가 없었다.
`immediate_swap`(색과 차례를 함께 바꿔도 형태 판정이 같다)은 정의만으로도 바로 나오는 사실이다. 형태 판정이 "두는 쪽"과 "상대"로 적혀 있기 때문이다.
여기서는 그것을 실제 규칙의 색 대칭과 위 동치를 거쳐 다시 얻어, 두 정리가 서로 맞물리는지 보는 확인으로만 둔다. 새 수학적 내용은 아니다.

## 세 층

1. **일반 게임** ([OneMoveWin.lean](AbstractGame/OneMoveWin.lean)). 어떤 `Game`에서든, 차례인 선수가 자기 승리 종료로 가는 합법 수를 가지면
   그 수를 두는 기억 없는 전략이 `WinWithin 1`이다(`oneMove_winWithin`). 거꾸로 차례인 선수의 `WinWithin 1`은 그런 수를 준다(`winWithin_one_winning_move`).
   전략의 첫 선택이 살아 있는 국면이면 길이 1의 살아 있는 수순이 생겨 상한에 어긋나고, 안전성이 상대 승리 종료를 막기 때문이다.
   차례 교대나 유한 분기는 가정하지 않는다.
2. **유한 인증서** ([ImmediateCertificate.lean](Abalone/ImmediateCertificate.lean)). `winsInOne`은 `Rules.successors`의 실제 후속 목록에서
   "두는 쪽이 승자인 종료"를 찾는다. `RMemory.immediate`는 14개 (쌍, 피해 칸) 점유 형태이며 수를 탐색하지 않는다.
   흑 세 칸 120가족마다 회색 120배치·두 차례를 커널이 `decide +kernel`로 대조한다(겹치는 배치는 살아 있지 않아 건너뜀). 기존 R 기초 인증서와 같은 방식이다.
   승무패 표, 거리 표, R의 결과는 가져오지 않는다.
3. **실제 게임의 정리** ([ImmediateWin.lean](Abalone/ImmediateWin.lean)). 두 층을 합쳐 위 결론과
   `immediate_winWithin_one`, `immediate_finiteWin`, `other_not_winWithin_one`, `immediate_swap`을 얻는다.

## 이것이 아닌 것

- 경계 거리 표의 W1(한 수로 안전하게 중앙 확보)이나 다른 W 국면의 유한 승리가 아니다. 그것은 [다음 방향](../docs/NEXT_STEPS.ko.md)의 2번이다.
- 14개 형태는 [v1.1](../proofs/GEOMETRIC_SOLUTION_V1_1.md) 2절의 `ab⇒c, bc⇒a, …, ef⇒g`(보조정리 1)이다. Lean의 `RMemory.ejectionPairs`가 그 목록과 같은 순서로 같은 14쌍인지는 검사기가 **글자로** 대조한다.
  이 단위가 Lean으로 증명한 것은 "그 목록 = 실제 규칙(`Rules.game`)의 1수 승리"다. 형식 규칙이 자연어 규칙과 같다는 것은 기존 [규칙 명세](RULE_SPEC.ko.md)의 신뢰 경계를 그대로 따른다.
- 커널 인증서는 흑 세 칸 가족마다 유한 대조를 하며, 약 14분이 걸린다(이 PC). 이는 증명 검사 시간이지 새 가정이 아니다.
- `oneMoveStrategy`는 `noncomputable`이다. 실행 전략 추출은 별도다.
