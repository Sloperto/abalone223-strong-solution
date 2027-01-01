# 실제 R 문의 초기 기억·갱신과 Lean 적합성

2026-10-18. [추상 적합성](MEMORY_EXTENSION.ko.md)에 실제 R의 좌표·문·응답 기억을 연결했다.
[실제 실행 기록](../verification/r_memory/README.ko.md), [기존 R 전략의 정의](../proofs/R_OUTER_HANDOFF.md#7-문과-대칭틀을-기억하는-전략).
기존 v1·경우표·증명서·Python 정책은 수정하지 않았다.

## 구현한 실제 자료

[RGeometry.lean](Abalone/RGeometry.lean)은 a..j의 10칸, 비트 번호, 축 좌표와
I/L/H/R의 실제 치환을 정의한다. 각 틀의 역변환·합성, 색교환과 보호 선수 정규화,
비트마스크 왕복을 Lean으로 증명했다. R 제어기는 보호 선수를 흑(`Player.first`)으로 고정한다.
색교환 정규화 정리가 있다고 해서 회색 보호 전략 전체를 자동으로 증명한 것은 아니다.

[RMemory.lean](Abalone/RMemory.lean)은 추상 콜백 대신 다음을 구체적인 점유 함수로 작성한다.

- 즉시 퇴장의 14패턴, CP1의 중앙 확보 가능성, PF3/PK4의 robust 모양, ST 도착 조건.
- 기초·anchor·SP의 T/F/N/W/I/J/X·바깥 CA/CH/CJ의 판정과 실제 I/L/H/R 탐색 순서.
- 보관한 틀에서 읽는 각 문의 응답과 실제 좌표로 돌린 이동 집단.

문 높이는 문 종류에서 0/1/2/3으로 정해진다. 종류와 별도로 잘못된 높이를 저장할 수 없다.
문 참조는 종류·실제 대칭틀·그 틀에서 본 진입 보드의 스냅샷을 가진다.

## 초기 기억과 갱신

`initialMemory(s)`는 흑 출발에서 원래 `select`의 우선순위를 따른다.
원래 W0 사유(즉시 퇴장 또는 이미 두 중앙 보유), 중앙 확보 W1, ROBUST 기초 순으로 이양하고,
그 밖에는 최초 흑 수를 기다리는 `pending`이다. 회색 출발은 이 진입 API의 범위 밖이므로 `invalid`다.

`update(m,s,t)`는 실제 관측한 한 수 s→t만 받는다.

| 기억·실제 수 | 새 기억 |
|---|---|
| 이미 이양한 사유·진입 보드 | 그대로 고정; 나중 보드로 덮어쓰지 않음 |
| 최초 흑 수 또는 문의 흑 대응 수 | **실제 도착 t**에서 다음 문을 새 판정; 기초면 사유·진입 보드를 고정 |
| 문에서 회색 수, 다음 흑의 즉시 퇴장 없음 | 기존 문·틀·진입 스냅샷을 모두 유지 |
| 회색 수가 흑의 즉시 퇴장을 허용 | 도착한 흑 차례에서 W0로 즉시 이양하고 그 보드를 고정 |

마지막 행은 원래 `respond(y,ref)`가 **흑 수를 두기 전에** 반환하는 W0다.
실제 회색 수의 관찰 직후 같은 지점에서 기록하므로 기억 처리를 위한 추가 ply는 없다.
문의 일반 보존 정리에는 이 W0 예외 조건이 명시되어 있다.
`invalid`나 진입 전의 범위 밖 입력을 비패 기초로 간주하지 않는다.

## 실제 틀과 정규화된 중간 틀을 구별한다

기존 정책의 `construction.target_gate`는 이전 틀 안에서 구한 중간 참조일 수 있다.
따라서 다음 실제 기억으로 그대로 복사하지 않는다. 구현은 실제 도착 보드에서 `gate`를 호출한다.
[RMemoryExamples.lean](Abalone/RMemoryExamples.lean)은 공개된 7-ply 예제에서 다음 기억을 증명한다.

```text
abj/dfg;B → aej/dfg;G → aej/fgh;B → eij/fgh;G
         → eij/dfg;B → ehj/dfg;G → ehj/afg;B → dej/afg;G

pending → CJ/I → CJ/I → N/R → N/R → T/H → T/H → BASE/I
```

eij/dfg의 N/R 대응 뒤 중간 참조는 T/L이지만 **실제 다음 참조는 T/H**다.
잘못 L을 저장하면 다음 실제 보드에서 존재하지 않는 a 구슬의 이동을 요구한다는 반례를 Lean으로 증명했다.
반대로 회색 수 뒤 문을 새 판정하면 참조를 잃는 별도의 사례도 포함한다.
이는 기억 계산·점유·지정 이동에 관한 정리이며, 예제의 전체 합법 Move 판정을 Lean으로 만들었다는 뜻은 아니다.

## 추상 커널과의 연결

`extension G`는 위 구체 `update`를 그대로 `MemoryExtension`에 넣는다.
[RMemoryAdequacy.lean](Abalone/RMemoryAdequacy.lean)의 `boardStrategy G σ start`는
초기 보조 기억을 **`initialMemory start`로 고정**하고, 확장 전략의 내부 기억과 함께 저장한다.

`initialized_reach_iff`, `initialized_infinite_iff`는 유한·무한 실제 수순과 같은 ply를 보존한다.
`initialized_winWithin_iff`, `initialized_winFrom_iff`는 상한과 질적 승리의 전략별 동치다.
확장 상태의 NL·FR 증명서를 공급하면 원래 보드로 비패·유한 승리·순위+b 상한을 전달한다.
`TurnAgrees G` 아래에서는 실제 상대 수마다 유지된 문 또는 W0 이양으로 가는 확장 합법 수를 직접 증명한다.

위 일반 `RMemoryAdequacy`에서는 **G와 확장 영역의 기하 전제·선행 기초 전략이 입력**이다.
후속 [Rules.game과 RGame](RULES_GAME.ko.md)은 합법 수·승자 입력을 실제 첫 퇴장·강제 패스 게임으로 고정한다.
R의 모든 기하 가정과 기초 전략까지 형식화한 단계는 아니다.
최초 `select`의 선택 수 전체와 기초 이후 플레이 전략도 이번에 포팅하지 않았다.

## 실행 검산과 형식 증명의 구분

새 실행 검산은 Lean 함수와 보존된 Python 정책을 14,922건 대조한다.
8,400국면 관측, 4,096개 비트마스크·틀 조합, 실제 R 진입과 모든 상대 응수/후속 응답을 포함한다.
정상/O/OO 출력은 동일하다. 이는 구체 함수의 포팅 대조이며 자연어 기하 증명을 Lean 정리로 대체하지 않는다.
전체 R의 7-ply 이양을 기존 정책으로 재현한 계산과, 위 특정 경로의 기억을 증명한 Lean 정리도 구별한다.

재현 명령과 새 폴더 빌드는 [검증 안내](../verification/r_memory/README.ko.md)를 따른다.
GitHub·커밋·원고·전달ZIP은 이번 작업에서 다루지 않았다.
