# 2단계: Lean판 강한 해결

2026-10-21. [2단계 완료 계약](STRONG_SOLUTION_GOAL.ko.md)의 Lean 단위다([작업 순서](../docs/ROADMAP.ko.md)). 검증은 [strong_solution 기록](../verification/strong_solution/README.ko.md)을 따른다.
기존 증명 모듈은 바꾸지 않았다(라이브러리 목록과 Audit.lean에 줄만 추가).

## 결론

실제 게임 `Rules.game`의 모든 살아 있는 국면 s에 대해(`StrongSolution.strong_solution`):

- s가 W이면 두는 쪽이 유한 시간 안에 이긴다(13 ply 안).
- s가 L이면 상대가 유한 시간 안에 이긴다(14 ply 안).
- 그 밖(Z)이면 **같은 국면에서 흑과 회색 각각에게 지지 않는 전략이 있다**(`draw`).

세 경우는 겹치지 않는다(`exclusive`, Z는 정의상 W·L 밖). 커널이 살아 있는 국면 목록 `allBoards`를 세어
W 4,880 / L 1,700 / Z 1,820, 합계 8,400임을 확인한다(`counts`). 그 목록은 살아 있는 국면을 빠짐없이(`allBoards_cover`), 중복 없이(`allBoards_nodup`) 담는다.
W와 L은 [1단계](STRUCTURAL_WIN.ko.md)의 경계 거리 단계 W^≤5, L^≤6 그대로다. 이것이 계산 결과와 같은 W 4,880 / D 1,820 / L 1,700의 강한 해결이다.

## 증명의 길

1. **단계 표 증명서** ([LevelTable.lean](Abalone/LevelTable.lean), 생성 파일). 국면마다 W k / L k / 없음을 4비트로 적은 표(약 14KB)다.
   [생성 스크립트](../verification/strong_solution/generate_table.py)가 1단계와 같은 정의로 만든다.
2. **커널 확인** ([LevelCheck.lean](Abalone/LevelCheck.lean), 2026-10-27부터 [LevelRepFamilies.lean](Abalone/LevelRepFamilies.lean)·[LevelRep.lean](Abalone/LevelRep.lean)). 살아 있는 국면마다 실제 후속을 **한 번** 계산한다.
   후속들의 표 값에서 "가장 낮은 L 단계"와 "모든 후속이 W일 때 가장 높은 W 단계"를 모은다. 표의 값이 그것으로 정해지는 값(경계면 0, 아니면 하나 더)과 같은지 확인한다. 흑 세 칸 120가족, 약 16분.
   **보충(2026-10-27).** 지금은 8원소 대칭 대표 1,080국면에서만 후속을 계산하고, 표가 대칭에 불변이라는 것과 방정식의 대칭으로 모든 국면에 옮긴다(모듈 빌드 993초 → 359초). 처음의 전수 확인 `LevelFamilies.lean`은 빌드에서 뺐다. 설명은 [LEVEL_SYMMETRY](LEVEL_SYMMETRY.ko.md)다.
3. **대응** ([LevelCorr.lean](Abalone/LevelCorr.lean)). 그 확인에서 k에 대한 귀납으로 "표 = 1단계의 `wle k`·`lle k`"를 모든 k에서 증명한다(`corr`).
4. **닫힘과 무승부** ([StrongSolution.lean](Abalone/StrongSolution.lean)). 표의 단계는 W 5, L 6을 넘지 않으므로 한 단계 더 가도 새 국면이 없다.
   - `dn`: L로 가는 수가 있으면 W(패배 직전 정리의 구체판).
   - `l_closure`: 모든 수가 W로 가면 L.
   - `keep`: 그러므로 Z에는 Z로 가는 수가 있다. 그런 수가 없으면 모든 수가 W나 L로 가는데, L로 가는 수가 있으면 DN으로 W이고, 없으면 모두 W라 L이다.
     끝나는 수는 두는 쪽의 즉시 퇴장이라 W이므로 이 경우도 제외된다.
   - 경계 조건 `boundary`(살아 있는 도착의 차례 교대, 즉시 자기 승리 포함, DN)와 W의 비패로 일반 정리 `DrawClosure.both_nonloss`가 Z의 양쪽 비패를 준다.

## 사람의 증명과 다른 점

v1·v1.1은 무승부를 R(위협받는 쪽이 이미 아는 방어로 넘기는 전략)과 S 방어의 기하로 설명한다. **Lean의 무승부 증명은 그 기하를 따라가지 않는다.**
단계 집합이 닫혀 있다는 것을 국면마다 확인하고, "Z에 머무는 수가 늘 있고 Z를 벗어나는 상대의 수는 우리의 승리가 된다"는 일반 논리로 결론을 낸다.
그래서 Lean판은 "강한 해결이 참이다"를 인증하고, v1·v1.1은 "왜 그런가"를 설명한다. 두 증명은 서로를 전제로 쓰지 않는다. 기존 Lean의 R 비패 정리도 그대로 있다.

## 정직하게 적어 둘 것

- 단계 표는 **증명서**다. 커널이 표의 모든 칸을 규칙에서 다시 확인하므로 표가 틀리면 증명이 실패한다(2026-10-27부터는 대표 칸을 직접 확인하고, 나머지 칸은 증명된 대칭으로 옮긴다). 그러나 표 자체는 역추적으로 얻은 값이다.
  이것은 [작업 순서](../docs/ROADMAP.ko.md)의 원칙("커널 안에서 전체 역추적을 돌려 승무패를 얻지 않는다")과 다르다. 이번에는 역추적 결과를 증명서로 넣고, 커널은 국소 확인만 한다.
  이 차이와 이유는 [완료 계약](STRONG_SOLUTION_GOAL.ko.md)에 적었고, 작업 순서 문서의 원칙에도 예외로 적었다.
  2026-11-20에 작업 순서의 원칙을 세 경로(증명서·탐색·구조)로 바꿨다. 이 단위는 증명서 경로다.
- 작업 순서 문서의 6번(R이나 v1.1 10절의 예외로 Z의 비패 공급)은 하지 않았다. 닫힘이 Z에 머무는 수를 직접 주므로 필요 없었다.
- 승리 예산은 13·14 ply이고 정확 거리 12는 3단계에서 다룬다.
- 전략은 `noncomputable`이다.
- **남은 신뢰 경계.** ① 형식 규칙 `Rules.game`이 자연어 규칙(강제 패스, 첫 퇴장 승리)을 옮긴 것이라는 대응은 사람이 검토한 경계다([규칙 명세](RULE_SPEC.ko.md)).
  ② Lean 커널과 4.35.0 도구를 믿는다. 약 11만 비트의 표 리터럴에 대한 GMP 가속 `>>>`·`%`와 대량 `decide +kernel` 계산이 여기에 포함된다.
  ③ 표준 라이브러리 olean을 믿는다(`leanchecker --fresh`가 아니다). ④ 생성 스크립트와 Python 대조는 증명 밖이다(틀려도 커널 확인이 실패할 뿐이다).
