# R의 33 출발 형태: 검토 의무 지도

2026-10-17. 이 지도는 [RS](R_SOURCE_CENTRAL.md)·[RE](R_SOURCE_EMPTY.md)의 산문에서
가정·선택·도착 조건을 추출한 **독해용 색인**이다. 본문의 기하 증명을 대체하는 새로운 정답표가 아니다.
33은 흑의 위치 형태 수이며 회색 점유의 하위 경우가 남아 있다.
[전체 의존과 연결 증명](R_INTEGRATION.md)을 함께 읽는다.
[공통 원리 CP·CE](R_COMMON_PRINCIPLES.md)는 각 행에서 반복되는 중앙 봉쇄와 안전한 응수의 존재를 묶는다.
CE는 RE의 안전한 중앙 응수 존재를 출발 형태별로 나누지 않는다. 아래의 도착 제외 조건과 복귀 의무는 계속 남는다.

## 1. 모든 행에 공통인 조건

s∈R₀∪C, 흑 차례, W0와 W1 밖이다. 표의 점유는 모두 **출발 차례의 회색 집합 w**를 뜻한다.
`bc 있음`은 b,c가 함께 회색이라는 뜻이고 `f 없음`은 f가 회색이 아니라는 뜻이다.
단, 그 칸이 흑이 아닌 것은 각 흑 형태로 확인한다. `나머지`는 앞선 분기를 제외한 경우다.
I/L/H/R로 흑·회색을 정규화하며 원문에서 같은 흑 형태를 고정하는 H를 추가로 쓰는 경우도 명시한다.
구성한 수 열은 그 행에서 나타나는 수의 목록이다. **분기 조건은 옆 열과 원문을 따르며 임의로 고르지 않는다.**

W1이면 이 지도에 들어오기 전에 정의의 안전한 중앙 확보 수를 둔다(740국면).
남은 지도 범위는 RS 432 + RE 612 = 1,044국면·273대표이며, 그 진입 존재의 증명은 산문의 기하 논증이다.
자동 대조의 수치가 그 산문을 대신하지 않는다.

## 2. 도착 조건을 읽는 사전

이 조건은 **흑의 수를 둔 뒤 허용된 회색 차례**에 적용한다.
즉 회색에게 즉시 퇴장·중앙 소유·안전한 중앙 탈취가 없어야 한다.
도착을 아래 흑 형태로 대칭 변환하고 **회색도 함께 변환한 뒤** 조건을 확인한다.
`except`는 나열한 회색 배치들을 제외, `only`는 나열한 배치만 허용한다.

| 복귀 ID | 허용 회색 배치 |
|---|---|
| RG-aeg | any |
| RG-bde | any |
| RG-bdf | any |
| RG-deg | any |
| RG-ace | except: bgj, gij |
| RG-ade | except: bfg, bfi, bgj, cfj |
| RC-abe | except: cgj, gij |
| RC-abf | except: dhi |
| RC-aeh | except: bfj, cfi, cgj |
| RC-aej | except: bgi |
| RC-afg | except: bdh, bdi, beh, bhi, cde, deh |
| RC-abj | only: cfg, cfi |
| RC-afi | only: beg, bej, ceg, cej, egj |

출발 `aeh/cfj;B`는 X지만 같은 배치의 **회색 차례**는 위 RC-aeh에 허용된다.
출발과 도착의 차례를 혼동하지 않는다.

## 3. RS: 중앙 한 칸 16형태

| ID | W1 배제·회색 점유에 따른 분기 | 구성한 수 | 도착 ID | 원문 |
|---|---|---|---|---|
| RS-abe | w⊂dfgj; fgj는 n=0이므로 d 있음 | b→c | RG-ace | [RS 3절](R_SOURCE_CENTRAL.md#abe) |
| RS-abf | e 있음; deh/dei는 n=0, ehi는 Ⅰ; g 있음. 셋째 d/h면 b→c, i면 a→d | b→c, a→d | RG-ace, RG-bdf | [RS 3절](R_SOURCE_CENTRAL.md#abf) |
| RS-ace | f 있음. 기본 RG3 선택, 다만 bfj에서는 c→g; fgj는 복합 외길이라 R 밖 | c→g, a→b, a→d | RG-aeg, RC-abf, RC-afg | [RS 4절](R_SOURCE_CENTRAL.md#ace) |
| RS-ade | RG4 순서: bc와 f 부재, 다음 b/fj 봉쇄를 확인; cfj 경계는 d→h | a→b, ae→ei, d→h | RG-bde, RC-aeh | [RS 4절](R_SOURCE_CENTRAL.md#ade) |
| RS-adf | e 있음; b 또는 h 봉쇄는 n=0이므로 b 비고 eh 없음 | a→b | RG-bdf | [RS 5절](R_SOURCE_CENTRAL.md#adf--b와-h를-막으면-a가-사라진다) |
| RS-aeg | RG2 순서. W1 분기는 제외; f 없음이면 bc 있음, f 있음이면 c와 d 점유로 분기 | ae→ei, g→c, a→d, a→b | RG-bdf, RG-ace, RG-deg | [RS 2절](R_SOURCE_CENTRAL.md#2-걸침받침의-네-형태-aeg-bdf-bde-deg) |
| RS-aeh | cfj는 X. d 있고 fj 없으면 eh→be; dfj면 ae→ei; d 없으면 h→d | eh→be, ae→ei, h→d | RC-abe, RG-ade | [RS 3절](R_SOURCE_CENTRAL.md#aeh) |
| RS-aei | f 없으면 bc 있음(bcd는 n=0), a→d. f 있고 c,d 없으면 a→d; d 있으면 두 끝; c만 있으면 cfh/cfj | a→d, i→h, i→j | RG-bde, RC-aeh, RC-aej | [RS 7절](R_SOURCE_CENTRAL.md#7-aei--피해-구슬의-두-끝-중-하나가-열린다) |
| RS-aej | bcf는 Ⅰ, bfg는 n=0. bcg에서는 a→d; cfg는 e→b; fgh는 ae→ei; 나머지는 RC3 순서 | ae→ei, a→d, e→b, j→g | RC-abf, RC-afg, RC-abj, RG-aeg | [RS 4절](R_SOURCE_CENTRAL.md#aej) |
| RS-afg | e 있음. d 없으면 a→d; de와 셋째 c/i/j면 a→b; deh면 fg→ij; bde는 n=0 | a→d, a→b, fg→ij | RG-deg, RG-bde, RC-abj | [RS 4절](R_SOURCE_CENTRAL.md#afg) |
| RS-afh | e 있음; de와 빈 g는 n=0, deg는 X. 두 피해 경우 배제 후 H로 e{x}{y}, x∈bc,y∈gj | h→i | RC-afi | [RS 6절](R_SOURCE_CENTRAL.md#afh) |
| RS-afi | e 있음,c 없음; de와 빈 g는 Ⅳ의 n≤1이라 R 밖 | fi→cf | RG-ace | [RS 5절](R_SOURCE_CENTRAL.md#afi--중앙을-동시에-막은-세-구슬은-외길만-남긴다) |
| RS-bde | f 있음. g 없으면 W1이므로 g 있음; 셋째 a/c면 be→eh, i/j면 b→a | be→eh, b→a | RG-ade | [RS 2절](R_SOURCE_CENTRAL.md#2-걸침받침의-네-형태-aeg-bdf-bde-deg) |
| RS-bdf | e 있음; c 비면 b→c, c 있으면 bf→fj | b→c, bf→fj | RG-aeg | [RS 2절](R_SOURCE_CENTRAL.md#2-걸침받침의-네-형태-aeg-bdf-bde-deg) |
| RS-bei | f 있음; cfj는 Ⅰ,cfg/fgj는 Ⅲ 외길. cdf/dfg는 ei→ae, dfj는 H로 be→eh | ei→ae, be→eh | RC-abe | [RS 6절](R_SOURCE_CENTRAL.md#bei) |
| RS-deg | f 있음; a 비고 bc 없으면 d→a, 다음 h 비고 ij 없으면 d→h; 동시 봉쇄 afh면 g→c | d→a, d→h, g→c | RG-aeg, RC-afg | [RS 2절](R_SOURCE_CENTRAL.md#2-걸침받침의-네-형태-aeg-bdf-bde-deg) |

## 4. RE: 중앙 공백 17형태

RE0의 열 형태에서 회색 e가 있고 f가 비면 A가 지정 한 후보에 포함되어 n≤1의 복합 위협이다.
따라서 그 경우는 R에 없다. 아래의 “RE0”는 이 **응수 포함 관계의 증명**을 인용한다.

| ID | W1 배제·회색 점유에 따른 분기 | 구성한 수 | 도착 ID | 원문 |
|---|---|---|---|---|
| RE-abc | 빈 중앙 둘이면 W1. e 있으면 ei 공격 및 de/빈 g 외길 배제 후 b→f; f 있는 대칭은 b→e | b→f, b→e | RG-ace | [RE 3절](R_SOURCE_EMPTY.md#abc) |
| RE-abd | 중앙 둘 빈 W1과 RE0 배제 후 e 비고 f 있음; c 없음 | b→e | RG-ade | [RE 3절](R_SOURCE_EMPTY.md#abd-abg) |
| RE-abg | 중앙 둘 빈 W1과 RE0 배제 후 e 비고 f 있음; c 없음 | b→e | RG-aeg | [RE 3절](R_SOURCE_EMPTY.md#abd-abg) |
| RE-abh | RE0 뒤 e 비고 f 있음; Ⅰ·외길 분기를 제외하면 dfg/dfi | b→e | RC-aeh | [RE 3절](R_SOURCE_EMPTY.md#abh) |
| RE-abi | 빈 중앙 둘은 W1. e 있으면 eh/dej 배제 후 deg/egj에서 i→f; f 있으면 d 부재는 ab→de, d 존재는 i→e | i→f, ab→de, i→e | RC-abf, RG-bde, RC-abe | [RE 3절](R_SOURCE_EMPTY.md#abi) |
| RE-abj | 빈 중앙 둘의 hi 외길 배제. e 있으면 dg만 남아 j→f; f와 d 있으면 b→e; d 없으면 fhi/fgh 배제 후 C3=fgi | j→f, b→e, ab→de | RC-abf, RC-aej, RC-afg | [RE 3절](R_SOURCE_EMPTY.md#abj) |
| RE-acd | RE0 뒤 e 없음; fi는 n=0, fg는 외길. 기본 d→e; bgj는 ad→eh, gij는 a→e로 도착 제외 회피 | d→e, ad→eh, a→e | RG-ace, RC-aej, RC-afg | [RE 4절](R_SOURCE_EMPTY.md#acd) |
| RE-ach | RE0 뒤 e 없음; fi/빈 d의 fg/ij 외길 배제. 기본 h→e, bgj만 a→e | h→e, a→e | RG-ace, RC-aej | [RE 4절](R_SOURCE_EMPTY.md#ach) |
| RE-aci | 빈 e면 i→e, e 있으면 i→f; 중앙 밀기는 공통 봉쇄로 배제. 정규화가 ace/bgj를 제외 | i→e, i→f | RG-ace | [RE 4절](R_SOURCE_EMPTY.md#aci) |
| RE-adg | RE0 뒤 e 없음; bc 있으면 a→e, 없으면 d→e | a→e, d→e | RG-deg, RG-aeg | [RE 5절](R_SOURCE_EMPTY.md#adg-agh) |
| RE-adh | RE0 뒤 e 없음; bc/ij는 외길이라 제외. 기본 h→e; bfg/bgj는 a→e; 교집합 bfi/cfj는 d→e | h→e, a→e, d→e | RG-ade, RC-aeh | [RE 5절](R_SOURCE_EMPTY.md#adh) |
| RE-adi | RE0 뒤 e 없음; cf가 있으면 외길 또는 X(E1)이므로 배제 | a→e | RG-bde | [RE 5절](R_SOURCE_EMPTY.md#adi) |
| RE-adj | RE0 뒤 e 없음; bf/hi/fg 봉쇄는 n=0 또는 외길. bi 함께면 ad→eh, 다음 bc면 a→e, 나머지 d→e | ad→eh, a→e, d→e | RG-ace, RC-afg, RC-aej | [RE 5절](R_SOURCE_EMPTY.md#adj) |
| RE-agh | RE0 뒤 e 없음; bc 있으면 a→e(ij 동시 점유 불가), 없으면 h→e | a→e, h→e | RG-aeg | [RE 5절](R_SOURCE_EMPTY.md#adg-agh) |
| RE-agi | e 비면 bc에 따라 a→e/i→e. e 있으면 bc·d 있고 h 없음 배제; bh/dh는 g→j, bj/ch/cj/hj는 i→f | a→e, i→e, g→j, i→f | RG-bdf, RG-aeg, RC-abj, RC-afg | [RE 6절](R_SOURCE_EMPTY.md#6-agi--중앙-대신-바깥-연결을-택하는-경계) |
| RE-bdg | f 있으면 b→e; f 없으면 eh에 따라 b→f/g→f. 걸침 유지 | b→e, b→f, g→f | RG-deg, RG-bdf | [RE 7절](R_SOURCE_EMPTY.md#bdg) |
| RE-bdi | e 비면 fj에 따라 b→e/i→e; e 있으면 eh에 따라 b→f/i→f. 두 피해 동시 발생은 Ⅰ로 배제 | b→e, i→e, b→f, i→f | RG-bde, RG-bdf | [RE 7절](R_SOURCE_EMPTY.md#bdi) |

## 5. 각 행에서 실제로 검토할 것

1. 위 분할이 전체인지: RS의 (28+4)/2=16, RE의 (56+6+6)/4=17과 실제 목록.
2. W1 밖이라는 가정과 R의 n 조건으로 배제한 분기가 정말 n=0 또는 복합 외길인지.
3. 선택 수의 합법성·안전성에 단독/쌍/세 구슬 이동·밀기·강제 패스가 모두 반영됐는지.
4. 도착 ID로 양쪽 색을 함께 변환하고 2절의 **제외 조건까지** 확인했는지.
5. 서로 다른 흑 후보 뒤 회색 반박의 도착 칸들을 같은 차례의 동시 점유로 합산하지 않았는지.

통합 검사는 33행의 ID·수 목록과 선택 전략의 대응, 13행 도착 조건, 원문 링크를 검사한다.
모든 회색 점유 분기의 자연어 의미를 파싱하거나, 표에 적힌 모든 수를 어느 때나 안전하다고 인증하지 않는다.
일부 수는 H로 정규화하기 전의 설명 분기에만 나타난다. 도달하지 않는 목록 항목을 삭제해 원문 논증을 축소하지 않는다.
