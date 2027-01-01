# 독립 합법 수 명세와 생성기의 양방향 동치

2026-10-18. [MoveSpec.lean](Abalone/MoveSpec.lean)은 현재 자연어 규칙에 대응하는
독립 관계 명세다. [RuleEquivalence.lean](Abalone/RuleEquivalence.lean)은 기존 생성기의
건전성과 완전성을 증명한다. [실제 검증·재현 기록](../verification/rule_spec/README.ko.md)을 별도로 둔다.

범위는 기존과 같은 **열 칸·각자 세 구슬·첫 퇴장 종료·이동 불능 강제 패스**다.
자연어 기준은 [기본 증명 1절](../proofs/PROOFS.md#1-규칙과-기호)과
[공통 근거의 보조정리38](../proofs/PROOF_FOUNDATIONS.md#보조정리-38-합법-수를-빠짐없이-나열하는-유한-틀)을 읽어 대조했다.
외부 논문·규칙서의 재열람은 이번 실행에 포함하지 않았다. 기존 출처 확인은 [앞선 기록](../docs/RULE_SOURCE_CHECK.md)이다.

## 무엇으로부터 독립적인가

명세 모듈은 `Abalone.RGeometry`만 import한다. 공유하는 것은 열 칸의 좌표,
점유 집합·보드와 선수 타입이다. 생성기의 `neighbor`, `segments`, `scan`, `replace`,
`applySegment`, `rawTargets`, 필터와 저장된 해를 명세 정의에서 호출하지 않는다.
명세는 좌표 등식·전체 칸의 점유 동치·유한 관계의 증거로 표현한다.

[직접 예제](Abalone/MoveSpecExamples.lean)는 명세만 import하여 평행 이동·실제 퇴장·
보드 안 밀기의 증거를 구성하고 삼각형 집단이 직선 집단일 수 없음을 증명한다.
검사기는 **생성기·동치 증명·전체 해가 없는 별도 프로젝트**에서도 이 파일들을 빌드하고 커널로 재생한다.
이는 이동 생성기로 판정한 참/거짓을 명세 정의에 다시 넣는 방식이 아니다.

## 자연어 조항과 명세의 대응

| 자연어 조건 | 독립 명세 |
|---|---|
| 겹치지 않는 각3구슬에서만 대국을 계속한다 | `Live`: 모든 칸의 비겹침과 두 점유 집합의 크기3 |
| 자기 단독 또는 직선 연속 두세 구슬 | `Formation`: 단독·인접 쌍·같은 축의 연속 삼중항 |
| 여섯 방향 중 하나로 한 칸씩 함께 이동한다 | `Unit`, 좌표 등식 `Step`, 모든 자기 구슬을 대응시키는 `Translate` |
| 자기 구슬은 보드 밖으로 나갈 수 없다 | `Translate`의 모든 목적지는 실제 `Cell10`이어야 함 |
| 원래 집단 밖의 자기 구슬에 막히지 않아야 한다 | `Vacant`를 새로 차지하는 칸 `entries`에 적용 |
| 밀지 않을 때 새 목적지는 비어 있고 상대는 그대로다 | `Action`의 slide 분기 |
| 옆 이동으로 상대를 밀 수 없다 | `Push`의 `Inline`과 한 칸짜리 앞 경계 |
| 접촉한 연속 상대 줄을 엄격히 더 많은 자기 구슬로 민다 | 비어 있지 않은 `Run`과 `pushed.length < selected.length` |
| 빈칸을 건너뛰지 않으며 뒤가 막힌 줄은 밀 수 없다 | `Run`은 첫 빈칸/보드 밖에서 끝남; `EndpointFree`는 끝점의 자기 구슬도 배제 |
| 상대 구슬은 같은 방향으로 이동하고 보드 밖의 구슬만 사라진다 | `Transport`의 안/밖 생성자와 점유 동치 `Rearrange` |
| 이동 뒤 상대 차례다 | `LegalMove`의 차례 등식 |
| 첫 퇴장 뒤에는 움직이지 않는다 | 모든 구슬 이동과 패스의 출발에 `Live`가 필요 |
| 구슬 이동이 없을 때만 강제 패스 | `Pass`: 명세의 합법 구슬 이동 부재·점유 유지·차례 교대 |

세 양의 축은 직선 집단을 기록하는 방향의 정규화다. 같은 구슬 집단을 반대 순서로
적을 필요가 없게 하는 표현 선택이며, **실제 이동은 양·음의 여섯 방향을 모두 허용**한다.
`entries`는 목적지에서 원래 집단을 뺀 유한 칸 목록이다. 인라인 이동에서 원래 자기 집단의
칸으로 들어가는 겹침은 허용하지만 다른 자기 구슬을 덮어쓰지는 않는다.

`Rearrange`는 각 칸에 대해 “남아 있던 구슬 또는 새로 들어온 구슬”이라는 점유 동치를 요구한다.
목적지를 순서대로 갱신해 구슬을 지우거나 생성하는 중간 계산을 명세로 삼지 않는다.

## 공개 정리

```lean
theorem raw_iff_spec (source target : Board) :
    target ∈ Rules.rawTargets source ↔ MoveSpec.LegalMove source target
```

이 정리는 임의 보드와 두 색 모두를 다룬다. 비정상/종료 출발에서는 양쪽이 모두 거짓이다.
명세에 `Rules.validBoard target`를 가정으로 넣어 도착 보존을 공허하게 만들지 않았다.
별도 [원시 보존 정리](RAW_PRESERVATION.ko.md)와 연결한 `legal_preserves_valid`가 정상 도착을 결론낸다.

```lean
theorem physical_iff_spec (source target : Rules.Position) :
    target ∈ Rules.physicalTargets source ↔ MoveSpec.LegalMove source.val target.val

theorem game_move_iff (source target : Rules.Position) :
    Rules.game.Move source target ↔ MoveSpec.Turn source.val target.val
```

`Turn`은 독립 명세의 구슬 이동 또는 강제 패스다. 즉시 패배/즉시 무승부 이동 불능 규약은 포함하지 않는다.
이번 동치는 **이동 관계**의 동치다. 명세가 생성 순서나 같은 도착의 중복 횟수를 정한다는 주장은 아니다.
필터의 순서·중복 보존은 앞선 `physical_values`가 별도로 보장한다.

## 증명의 연결 순서

1. [기하 연결](Abalone/MoveSpecGeometry.lean): 좌표로 정의한 인접/보드 밖과 이웃 검색이 동치다.
   직선 집단 관계와 집단 열거의 동치는 생성 규칙을 따라 증명하며37행 표를 새 명세로 복사하지 않는다.
2. `Translate`와 `mapM`, `Transport`와 `filterMap`의 동치를 리스트 귀납으로 증명한다.
3. [연산 연결](Abalone/MoveSpecOperations.lean): 연속 상대 줄과 스캔의 관계를 임의 연료에 대해 증명한다.
   정확한 조건은 `scan … fuel … = some (pushed,last)`와
   `Run … pushed last ∧ pushed.length < fuel`의 동치다.
4. 합법 밀기는 상대 수가 자기 집단 수보다 작고 자기 집단 수≤3이다. 따라서 상대 줄≤2이고 연료10은 충분하다.
   명세에는 인위적인 스캔 연료가 없으며, 연료 부족으로 합법 밀기를 버리지 않음을 증명에서 얻는다.
5. [행동 연결](Abalone/MoveSpecAction.lean): 선택·평행 이동·막힘·밀기·동시 점유 변경의 각 조건으로
   `action_sound`와 `action_complete`를 증명한다. 단순 이동과 밀기 양쪽을 다룬다.
6. 색 교환과 차례 교대를 연결하고 전체 목록의 소속 동치 `raw_iff_spec`를 얻는다.
   필터 무손실과 구슬 이동 부재를 통해 실제 강제 패스 Game까지 연결한다.

어느 단계도 WDL/DTM이나8,400개3대3 배치의 전수 비교를 증명 전제로 사용하지 않는다.
이전 생성기·필터·Game·R 제어기와 원래 증명서는 그대로다.

## 남은 의미 검토의 범위

Lean은 이 형식 명세와 구현의 양방향 동치를 검사한다. 위 한국어 조항을 정확히 옮겼는지는
대응표와 관계 정의를 사람이 검토해야 한다. 자연어 자체를 자동 해석하거나 공식 규칙서의
모든 판본·그림까지 형식 인증했다는 주장은 하지 않는다.
전체 R의 문/기초 전략·전체 WDL·정확12와 기하학적 자연어 증명 전체의 Lean 형식화도 별도다.
이번 결과는 그 이전의 중요한 경계인 **독립 규칙 명세와 실제 합법 수 생성기의 일치**를 닫는다.
