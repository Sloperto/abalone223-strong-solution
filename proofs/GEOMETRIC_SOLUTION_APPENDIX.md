# 기하학적 강한 해결 통합 부록 — v1

2026-10-18. [본문](GEOMETRIC_SOLUTION_MAIN.md)과 함께 읽는다. 기존 표를 한곳에
모은 것은 **새 압축이 아니다**. SOURCE 구간은 원문에서 그대로 가져왔으며
[출처 목록](../verification/final_acceptance/APPENDIX_SOURCES.json)으로 대응한다.
원래 표·ID는 보존했다. 원래 절 번호와 상대 링크는 출처 문맥으로 읽는다.

A는 본문의 중앙 불변량·안전 진입·순위 귀납을 보충한다.
B의 F 좌표/전술은 원래 유한 증명의 보존 자료다. 새 S 정의는 Z4의 구조적 Q를 쓴다.
B 일곱 전술은 계속 사용한다. Q 판정의 **모든 합법 수** 확인도 없어지지 않는다.
정리 11의 30후보와 집단 이동 보충은 [기초 정리](PROOFS.md),
[완전성 보충](PROOF_FOUNDATIONS.md)을 함께 사용한다.

C는 승자의 모든 수와 패자의 선택을 구별하며 실제 퇴장을 확인한다.
D의 DB27은 보존한 대체 상한이다. 현재 본문은 Z6의 DB-G를 사용한다.
D를 별도로 읽을 때 ALL의 생략된 응수는 원래 DB의 국소 상한으로 확인한다.
E의 하한 참조는 더 큰 숫자로 되돌아갈 수 있다. 본문 3절의 **남은 시간 r 귀납**을 쓴다.
이것을 상한의 감소 DAG로 읽지 않는다. V1–V7의 근거는 C와 본문 4·12절이다.

전체 이동의 완전한 열거 틀·대칭·패스는 본문 2절을 따른다.
I/L/H/R의 abcdefghij 영상은 각각 abcdefghij / cbagfedjih / hijdefgabc / jihgfedcba다.
C는 두 색과 차례를 함께 교환한다. 표 참조는 **실제 도착을 변환해서** 그 대표를 얻는다.

## A1. 중앙의 다섯 전술과 22응수

<!-- SOURCE:CENTER5:BEGIN -->
| ID | 시작 국면 | 상한 | 흑의 선택 | 회색 차례 국면 | 모든 회색 응수 → 다음 흑의 증거 |
|---|---|---:|---|---|---|
| C01 | `aef/bch;B` | 3 | ae→ei | `efi/bch;G` | b→a: ei⇒a; c→g: ef⇒g; bc→ab: ei⇒a; h→d: ef⇒d |
| C02 | `aef/bcj;B` | 3 | ae→ei | `efi/bcj;G` | b→a: ei⇒a; c→g: ef⇒g; bc→ab: ei⇒a; j→g: ef⇒g |
| C03 | `aef/bhj;B` | 3 | ae→ei | `efi/bhj;G` | b→a: ei⇒a; b→c: fi⇒c; h→d: ef⇒d; j→g: ef⇒g |
| C04 | `aef/chj;B` | 3 | a→b | `bef/chj;G` | c→g: be⇒h; h→d: bf⇒j; h→i: bf⇒j; j→g: be⇒h; j→i: be⇒h |
| C06 | `bef/aci;B` | 5 | be→eh | `efh/aci;G` | a→b: eh⇒b; a→d: ef⇒d; c→b: eh⇒b; c→g: ef⇒g; i→j: C04(H) |
<!-- SOURCE:CENTER5:END -->

## A2. 안전 끝칸 준비

<!-- SOURCE:CENTER_ENDS:BEGIN -->
| 처음 회색 배치 | d에 들어오지 않는 모든 회색 수 | 다음 회색 배치 | g에서 진입할 안전한 끝칸 |
|---|---|---|---|
| abh | b→c; ab→bc; h→i | ach; bch; abi | 모두 j |
| ach | a→b; c→b; h→i | bch; abh; aci | 모두 j |
| aij | a→b; i→h; ij→hi | bij; ahj; ahi | 모두 c |
<!-- SOURCE:CENTER_ENDS:END -->

## B1. F 70좌표 — 마지막 열은 원래 전술 단계, 경계 거리 c가 아님

<!-- SOURCE:F_COORDS:BEGIN -->
| 이름 | 흑/회색 | 값 | 단계 |
|---|---|---|---:|
| F01 | abf/ehi | L | 1 |
| F02 | ade/bcf | L | 1 |
| F03 | adf/bce | L | 1 |
| F04 | adf/beg | L | 1 |
| F05 | adf/beh | L | 1 |
| F06 | adf/bei | L | 1 |
| F07 | adf/bej | L | 1 |
| F08 | adf/ceh | L | 1 |
| F09 | adf/egh | L | 1 |
| F10 | adf/ehi | L | 1 |
| F11 | adf/ehj | L | 1 |
| F12 | aei/bcf | L | 1 |
| F13 | aej/bcf | L | 1 |
| F14 | afh/bce | L | 1 |
| F15 | afh/bei | L | 1 |
| F16 | bei/cfj | L | 1 |
| F17 | ade/bfh | W | 1 |
| F18 | ade/bfj | W | 1 |
| F19 | ade/cfh | W | 1 |
| F20 | ade/cfj | W | 1 |
| F21 | ade/fhj | W | 1 |
| F22 | afg/beh | W | 1 |
| F23 | afg/bei | W | 1 |
| F24 | afg/bej | W | 1 |
| F25 | afg/ceh | W | 1 |
| F26 | afg/cei | W | 1 |
| F27 | afg/cej | W | 1 |
| F28 | afg/ehi | W | 1 |
| F29 | afg/ehj | W | 1 |
| F30 | afg/eij | W | 1 |
| F31 | bde/acf | W | 1 |
| F32 | bde/afi | W | 1 |
| F33 | bde/afj | W | 1 |
| F34 | bde/cfi | W | 1 |
| F35 | bde/cfj | W | 1 |
| F36 | bde/fij | W | 1 |
| F37 | bdf/aei | W | 1 |
| F38 | deg/bfj | W | 1 |
| F39 | abe/fgj | L | 2 |
| F40 | abf/deh | L | 2 |
| F41 | abf/dei | L | 2 |
| F42 | aei/cfg | L | 2 |
| F43 | aej/bfg | L | 2 |
| F44 | afg/bde | L | 2 |
| F45 | afh/bde | L | 2 |
| F46 | afh/cde | L | 2 |
| F47 | afi/bde | L | 2 |
| F48 | afi/dej | L | 2 |
| F49 | ace/dfh | W | 2 |
| F50 | adf/ceg | W | 2 |
| F51 | aeg/dfh | W | 2 |
| F52 | aeh/cfg | W | 2 |
| F53 | aei/dfh | W | 2 |
| F54 | aej/dfh | W | 2 |
| F55 | afh/ceg | W | 2 |
| F56 | afi/egj | W | 2 |
| F57 | bde/cfg | W | 2 |
| F58 | bdf/ceg | W | 2 |
| F59 | bei/cfg | W | 2 |
| F60 | aeh/cfj | L | 3 |
| F61 | ace/bfh | W | 3 |
| F62 | ade/fgh | W | 3 |
| F63 | aei/bfh | W | 3 |
| F64 | aei/fgh | W | 3 |
| F65 | afg/cde | W | 3 |
| F66 | deg/afh | W | 3 |
| F67 | deg/afi | W | 3 |
| F68 | ace/fgj | L | 4 |
| F69 | afh/deg | L | 4 |
| F70 | aei/cfj | W | 4 |
<!-- SOURCE:F_COORDS:END -->

## B2. B의 7행과 남는 응수 2행

<!-- SOURCE:BX:BEGIN -->
| ID | 국면 | 값 | 거리 | 수 | 도착 |
|---|---|---|---|---|---|
| BX1 | ade/bcj;B | W | 4 | ae→ei | L3 |
| BX2 | aeh/cdg;B | W | 3 | eh→fi | L2 |
| BX3 | aeh/cdj;B | W | 3 | eh→fi | L2 |
| BX4 | aeh/cgj;B | W | 3 | e→f | L2 |
| BX5 | beh/cij;B | W | 4 | h→d | L3 |
| BX6 | ceh/aij;B | W | 3 | eh→be | L2 |
| BX7 | beh/dij;B | L | 1 | ALL | — |

| ID | 출발 | 상대의 남는 응수 | 도착 |
|---|---|---|---|
| BR1 | BX1 | bc→fg | F57[H] |
| BR5 | BX5 | ij→fg | F57[I] |
<!-- SOURCE:BX:END -->

## B3. S의 안전 중앙·양보 유형과 선택 21행·응수 6행

<!-- SOURCE:F_TABLES:BEGIN -->
| ID | 판정 | F 유형 |
|---|---|---|
| W1 | 안전한 중앙 확보(밀기 포함)가 있다 | F17, F18, F19, F20, F21, F22, F23, F24, F25, F26, F27, F28, F29, F30, F31, F32, F33, F34, F35, F36 |
| L1 | 모든 수가 즉시 양보 | F01, F02, F03, F06, F10, F12, F13, F14, F15, F16 |
| L2 | 모든 수가 양보 | F04, F05, F07, F08, F09, F11, F39, F40, F41, F42, F43, F44, F45, F46, F47, F48 |

W1의 중앙 확보는 대부분 상대 중앙 구슬을 미는 수이며 [SC-1](SPLIT_TACTICS_COMPRESSED.md#sc-1-중앙-밀기의-안전-조건)의
안전 조건과 같다. L1·L2의 26유형은 표가 필요 없다. 각 수 뒤의 국면 하나를 보고 양보인지 확인하면 끝난다.

나머지 24유형 중 승리 21유형의 수는 아래 표에 있다. 그중 20유형은 정리 TB1-W의 원리 3이다. 한 수로 L1 또는 L2 국면을 만들고,
도착 국면에서 다시 "모든 수가 (즉시) 양보"를 확인한다. T70만 깊은 유형 D3로, 도착이 거리 4의 패배 F60이다.

| ID | F | 거리 | 수 | 도착 |
|---|---|---|---|---|
| T37 | F37 | 2 | f→c | L1 |
| T38 | F38 | 2 | de→hi | L1 |
| T49 | F49 | 2 | c→b | L1 |
| T52 | F52 | 2 | eh→be | L1 |
| T53 | F53 | 2 | a→b | L1 |
| T54 | F54 | 2 | ae→ei | L1 |
| T56 | F56 | 2 | a→b | L1 |
| T57 | F57 | 2 | d→a | L1 |
| T58 | F58 | 2 | d→a | L1 |
| T59 | F59 | 2 | ei→ae | L1 |
| T50 | F50 | 3 | a→b | L2 |
| T51 | F51 | 3 | g→c | L2 |
| T55 | F55 | 3 | a→b | L2 |
| T61 | F61 | 3 | a→d | L2 |
| T62 | F62 | 3 | ae→ei | L2 |
| T63 | F63 | 3 | a→d | L2 |
| T64 | F64 | 3 | a→d | L2 |
| T65 | F65 | 3 | a→b | L2 |
| T66 | F66 | 3 | g→c | L2 |
| T67 | F67 | 3 | g→j | L2 |
| T70 | F70 | 5 | i→h | F60[LC] |

남은 셋은 거리 4의 패배다. 양보가 아닌 수는 여섯 개뿐이고, 모두 거리 3 이하의 상대 승리로 간다.

| ID | F | 남는 수 | 도착 |
|---|---|---|---|
| R60a | F60 | e→d | BX4[LC] |
| R60b | F60 | a→d | F52[RC] |
| R60c | F60 | h→d | F52[LC] |
| R68a | F68 | a→d | F62[RC] |
| R69a | F69 | a→b | F67[HC] |
| R69b | F69 | h→i | F67[IC] |
<!-- SOURCE:F_TABLES:END -->

## B4. 깊은 승리로 가는 N 직전 7대표

<!-- SOURCE:N_PRE:BEGIN -->
| ID | 국면 | 이기는 수 | 도착 |
|---|---|---|---|
| NP1 | abd/cfg;B | 즉시 | — |
| NP2 | abd/cfi;B | 즉시 | — |
| NP3 | abh/cfi;B | 즉시 | — |
| NP4 | abi/cfg;B | 즉시 | — |
| NP5 | adh/bfj;B | a→e | L2 |
| NP6 | adi/bfj;B | ad→eh | L1 |
| NP7 | bgj/ade;B | gj→cf | L1 |
<!-- SOURCE:N_PRE:END -->

## C. 중앙 하한 — 중앙을 버리는 수까지 포함하는 62행

<!-- SOURCE:CENTER_LOWER:BEGIN -->
## `bef/aci;B`: 3 ply 내 흑 강제 승리 불가

### `bef/aci;B`, 남은 수순 3

| 흑의 모든 합법 수 | 회색의 선택 응수 | 응수 후 국면 | 확인할 경계 |
|---|---|---|---|
| e→d | a→e | `bdf/cei;B` | 흑의 즉시 퇴장 수 없음 |
| e→h | a→d | `bfh/cdi;B` | 흑의 즉시 퇴장 수 없음 |
| be→eh | i→j | `efh/acj;B` | 흑의 즉시 퇴장 수 없음 |
| f→g | a→d | `beg/cdi;B` | 흑의 즉시 퇴장 수 없음 |
| f→j | a→d | `bej/cdi;B` | 흑의 즉시 퇴장 수 없음 |
| bf→fj | i→h | `efj/ach;B` | 흑의 즉시 퇴장 수 없음 |
| ef→de | c→f | `bde/afi;B` | 흑의 즉시 퇴장 수 없음 |
| ef→fg | a→d | `bfg/cdi;B` | 흑의 즉시 퇴장 수 없음 |

## `efg/abj;B`: 5 ply 내 흑 강제 승리 불가

### `efg/abj;B`, 남은 수순 5

| 흑의 모든 합법 수 | 회색의 선택 응수 | 응수 후 국면 | 확인할 경계 |
|---|---|---|---|
| e→d | a→e | `dfg/bej;B` | 이 국면의 아래 3-ply 표 |
| e→h | ab→bc | `fgh/bcj;B` | 이 국면의 아래 3-ply 표 |
| e→i | a→e | `fgi/bej;B` | 이 국면의 아래 3-ply 표 |
| f→c | ab→bc | `eg/bcj;B` | 회색이 흑 c 퇴장 |
| f→i | a→d | `egi/bdj;B` | 이 국면의 아래 3-ply 표 |
| ef→de | b→f | `deg/afj;B` | 이 국면의 아래 3-ply 표 |
| ef→hi | j→f | `ghi/abf;B` | 이 국면의 아래 3-ply 표 |
| g→c | ab→bc | `ef/bcj;B` | 회색이 흑 c 퇴장 |
| efg→def | j→i | `def/abi;B` | 이 국면의 아래 3-ply 표 |

### `def/abi;B`, 남은 수순 3

| 흑의 모든 합법 수 | 회색의 선택 응수 | 응수 후 국면 | 확인할 경계 |
|---|---|---|---|
| d→h | b→c | `efh/aci;B` | 흑의 즉시 퇴장 수 없음 |
| e→h | ab→bc | `dfh/bci;B` | 흑의 즉시 퇴장 수 없음 |
| f→c | ab→bc | `de/bci;B` | 회색이 흑 c 퇴장 |
| f→g | ab→bc | `deg/bci;B` | 흑의 즉시 퇴장 수 없음 |
| f→j | ab→bc | `dej/bci;B` | 흑의 즉시 퇴장 수 없음 |
| ef→fg | ab→bc | `dfg/bci;B` | 흑의 즉시 퇴장 수 없음 |
| def→efg | ab→bc | `efg/bci;B` | 흑의 즉시 퇴장 수 없음 |

### `deg/afj;B`, 남은 수순 3

| 흑의 모든 합법 수 | 회색의 선택 응수 | 응수 후 국면 | 확인할 경계 |
|---|---|---|---|
| d→h | a→d | `egh/dfj;B` | 흑의 즉시 퇴장 수 없음 |
| e→b | a→e | `bdg/efj;B` | 흑의 즉시 퇴장 수 없음 |
| e→h | a→b | `dgh/bfj;B` | 흑의 즉시 퇴장 수 없음 |
| e→i | a→b | `dgi/bfj;B` | 흑의 즉시 퇴장 수 없음 |
| de→hi | fj→bf | `ghi/abf;B` | 흑의 즉시 퇴장 수 없음 |
| g→c | a→b | `cde/bfj;B` | 흑의 즉시 퇴장 수 없음 |

### `dfg/bej;B`, 남은 수순 3

| 흑의 모든 합법 수 | 회색의 선택 응수 | 응수 후 국면 | 확인할 경계 |
|---|---|---|---|
| d→a | be→eh | `afg/ehj;B` | 흑의 즉시 퇴장 수 없음 |
| d→h | be→ad | `fgh/adj;B` | 흑의 즉시 퇴장 수 없음 |
| f→c | be→eh | `cdg/ehj;B` | 흑의 즉시 퇴장 수 없음 |
| f→i | be→cf | `dgi/cfj;B` | 흑의 즉시 퇴장 수 없음 |
| g→c | be→eh | `cdf/ehj;B` | 흑의 즉시 퇴장 수 없음 |

### `egi/bdj;B`, 남은 수순 3

| 흑의 모든 합법 수 | 회색의 선택 응수 | 응수 후 국면 | 확인할 경계 |
|---|---|---|---|
| e→a | b→c | `agi/cdj;B` | 흑의 즉시 퇴장 수 없음 |
| e→f | b→a | `fgi/adj;B` | 흑의 즉시 퇴장 수 없음 |
| e→h | j→f | `ghi/bdf;B` | 흑의 즉시 퇴장 수 없음 |
| g→c | b→f | `cei/dfj;B` | 흑의 즉시 퇴장 수 없음 |
| g→f | d→h | `efi/bhj;B` | 흑의 즉시 퇴장 수 없음 |
| i→f | d→a | `efg/abj;B` | 흑의 즉시 퇴장 수 없음 |
| i→h | b→a | `egh/adj;B` | 흑의 즉시 퇴장 수 없음 |
| ei→ae | b→c | `aeg/cdj;B` | 흑의 즉시 퇴장 수 없음 |

### `fgh/bcj;B`, 남은 수순 3

| 흑의 모든 합법 수 | 회색의 선택 응수 | 응수 후 국면 | 확인할 경계 |
|---|---|---|---|
| f→e | b→a | `egh/acj;B` | 흑의 즉시 퇴장 수 없음 |
| f→i | j→f | `ghi/bcf;B` | 흑의 즉시 퇴장 수 없음 |
| fg→ef | b→a | `efh/acj;B` | 흑의 즉시 퇴장 수 없음 |
| h→d | bc→ab | `dfg/abj;B` | 흑의 즉시 퇴장 수 없음 |
| h→e | bc→ab | `efg/abj;B` | 흑의 즉시 퇴장 수 없음 |
| h→i | bc→ab | `fgi/abj;B` | 흑의 즉시 퇴장 수 없음 |

### `fgi/bej;B`, 남은 수순 3

| 흑의 모든 합법 수 | 회색의 선택 응수 | 응수 후 국면 | 확인할 경계 |
|---|---|---|---|
| f→c | be→ad | `cgi/adj;B` | 흑의 즉시 퇴장 수 없음 |
| g→c | be→ad | `cfi/adj;B` | 흑의 즉시 퇴장 수 없음 |
| fg→ef | d→h | `efi/bhj;B` | 흑의 즉시 퇴장 수 없음 |
| i→h | be→ad | `fgh/adj;B` | 흑의 즉시 퇴장 수 없음 |
| fi→cf | be→ad | `cfg/adj;B` | 흑의 즉시 퇴장 수 없음 |

### `ghi/abf;B`, 남은 수순 3

| 흑의 모든 합법 수 | 회색의 선택 응수 | 응수 후 국면 | 확인할 경계 |
|---|---|---|---|
| g→c | ab→bc | `hi/bcf;B` | 회색이 흑 c 퇴장 |
| g→j | ab→bc | `hij/bcf;B` | 흑의 즉시 퇴장 수 없음 |
| h→d | ab→bc | `dgi/bcf;B` | 흑의 즉시 퇴장 수 없음 |
| h→e | ab→bc | `egi/bcf;B` | 흑의 즉시 퇴장 수 없음 |
| i→e | bf→fj | `egh/afj;B` | 흑의 즉시 퇴장 수 없음 |
| i→j | ab→bc | `ghj/bcf;B` | 흑의 즉시 퇴장 수 없음 |
| hi→de | ab→bc | `deg/bcf;B` | 흑의 즉시 퇴장 수 없음 |
| hi→ij | ab→bc | `gij/bcf;B` | 흑의 즉시 퇴장 수 없음 |
<!-- SOURCE:CENTER_LOWER:END -->

## D. DB 상한 27행

<!-- SOURCE:DB:BEGIN -->
| ID | 국면 | 부류·값·경계 거리 | 상한 | 수 | 근거 또는 남는 수 |
|---|---|---|---|---|---|
| D01 | ach/bgj;B | E W5 | 12 | c→f | D15[RC] |
| D02 | ach/dgj;B | E W5 | 12 | c→f | D14[RC] |
| D03 | adh/bgj;B | E W5 | 12 | d→e | D16[RC] |
| D04 | adh/cfj;B | N W5 | 12 | d→e | D17[LC] |
| D05 | adj/bgh;B | E W5 | 12 | a→e | D19[RC] |
| D06 | bdg/afh;B | N W5 | 12 | b→e | D18[IC] |
| D07 | bfj/aeh;B | S W5 | 12 | b→c | D17[IC] |
| D08 | bgj/ace;B | N W5 | 12 | b→f | D21[IC] |
| D09 | cgh/abj;B | E W5 | 12 | c→f | D13[IC] |
| D10 | cgh/adi;B | E W5 | 12 | h→e | D20[LC] |
| D11 | chj/abd;B | E L6 | 12 | ALL | c→f:D12[IC] |
| D12 | abd/fhj;B | N W5 | 11 | b→e | D21[RC] |
| D13 | abj/fgh;B | N L4 | 11 | ALL | ab→de:D23[HC] |
| D14 | adg/cej;B | N L4 | 11 | ALL | g→f:D24[IC] |
| D15 | adi/cej;B | N L4 | 11 | ALL | i→f:D24[IC] |
| D16 | adi/cfj;B | N L4 | 11 | ALL | i→h:D25[IC] |
| D17 | aeh/cfj;B | S L4 | 11 | ALL | e→d:D25[IC] |
| D18 | afh/deg;B | S L4 | 11 | ALL | a→b:D26[HC]; h→i:D26[IC] |
| D19 | cdi/afg;B | N L4 | 11 | ALL | i→e:D23[IC] |
| D20 | cgi/adf;B | N L4 | 11 | ALL | i→e:D22[IC] |
| D21 | ace/fgj;B | S L4 | 10 | ALL | a→d:D27[RC] |
| D22 | adf/ceg;B | S W3 | 10 | a→b | 국소 8 |
| D23 | afg/cde;B | S W3 | 10 | a→b | 국소 8 |
| D24 | cej/adf;B | S W3 | 10 | c→b | 국소 6 |
| D25 | cfj/adh;B | B W3 | 10 | fj→ei | 국소 6 |
| D26 | deg/afi;B | S W3 | 10 | g→j | 국소 6 |
| D27 | ade/fgh;B | S W3 | 9 | ae→ei | 국소 8 |
<!-- SOURCE:DB:END -->

## E1. 중앙 하한 경계 V1–V7

<!-- SOURCE:V3_LEAVES:BEGIN -->
| ID | 국면 | v3가 증명한 정확한 거리 |
|---|---|---|
| V1 | aef/bch;B | 3 |
| V2 | aef/bdj;G | 4 |
| V3 | bef/aci;B | 5 |
| V4 | bef/ach;G | 6 |
| V5 | efg/abj;B | 7 |
| V6 | def/aij;B | 7 |
| V7 | def/abh;G | 8 |
<!-- SOURCE:V3_LEAVES:END -->

## E2. DL 하한 15행

<!-- SOURCE:DL:BEGIN -->
| ID | 국면 | 역할 | 하한 | 수 | 근거 또는 남는 수 |
|---|---|---|---|---|---|
| H01 | abh/deg;B | 패자 | 12 | b→f | H05[IC] |
| H02 | ach/deg;B | 패자 | 12 | c→f | H05[IC] |
| H03 | chj/abd;B | 패자 | 12 | c→f | H04[IC] |
| H04 | abd/fhj;B | 승자 | 11 | ALL | b→e:H06[RC] |
| H05 | deg/afh;B | 승자 | 11 | ALL | g→j:H07[RC]; g→c:H07[LC] |
| H06 | ace/fgj;B | 패자 | 10 | a→d | H08[RC] |
| H07 | cej/afg;B | 패자 | 10 | e→b | H09[LC] |
| H08 | ade/fgh;B | 승자 | 9 | ALL | ae→ei:H10[HC] |
| H09 | cde/abh;B | 승자 | 9 | ALL | c→g:H01[IC]; c→f:v3 8 |
| H10 | afg/bde;B | 패자 | 8 | f→i | H11[IC] |
| H11 | bde/agi;B | 승자 | 7 | ALL | b→c:H14[LC]; de→ef:H12[IC]; b→f:H13[IC] |
| H12 | agi/bef;B | 패자 | 6 | g→c | v3 5 |
| H13 | agi/def;B | 패자 | 6 | g→j | v3 7 |
| H14 | cdi/afg;B | 패자 | 6 | i→e | H15[IC] |
| H15 | afg/cde;B | 승자 | 5 | ALL | a→b:H10[LC] |
<!-- SOURCE:DL:END -->

## R. 기하 방어의 구조화된 보충 장

다음은 현재도 사용되는 세부 증명이다. 본문의 설명만으로 각 장의 모든 칸 분기를
대체하지 않았다. **인용 유지/재배치**이지 이번에 제거한 의무가 아니다.

정확한 선후 순서와 범위는 [단일 읽기 경로](../docs/FINAL_READING_PATH.ko.md) §2에 둔다.
이 목록은 새 증명 표의 복제가 아니라 원문에서 읽어야 할 절의 색인이다.

| 순서 | 장 | 실제 사용 범위 |
|---|---|---|
| 1 | [RI](LEMMA_R_INVARIANT.md) §1·[G3](THREAT_ANSWERS.md) §1 | R₀/C/X/A/n 정의와 응수 후보; 옛 RI2/RI3/X 전술은 불필요 |
| 2 | [유한 전술](DEFENDER_TACTICS.md), [PF](DEFENDER_SHAPES.md), [PK](DEFENDER_SHAPE_CLASSIFICATION.md) | Q3/T3, PF1–4, PK1–4; PF5/PK5 미사용 |
| 3 | [CP/CE](R_COMMON_PRINCIPLES.md), [받침/왕복](R_BRACE_AND_SHUTTLE.md) | CP1–5/CE, AK/SB/SG/ST/SF; 계산 8-ply 환원 미사용 |
| 4 | [EX4/DP](R_GATE_COMMON_PRINCIPLES.md), [SP](R_SPLIT_PROGRESS.md) | 국소 원리, 일곱 문의 모든 응수, 중앙432출발의 점유 분할 |
| 5 | [바깥 문](R_OUTER_HANDOFF.md) §1–4 | CA/CH/CJ 내부의 모든 응수·역상; 출발 존재보다 먼저 |
| 6 | [OE 직접](R_OUTER_DIRECT_ENTRY.md), [EE](R_EMPTY_CENTER_ENTRY.md) §1–2·§4–5 | DS/DG/DO 및 피해/모서리 분류; EE 조건식은 HANDOFF §5.2로 새 기초/문에 대응 |
| 7 | [R-HANDOFF](R_OUTER_HANDOFF.md) §6–7 | 전체 분할·실제 문/대칭틀·7-ply 이양 |

SP의 옛 RS 국소 봉쇄와 RG3 외길도 읽기 범위에 명시했다. 옛 RG/RC 전체의 양의 복귀
결론은 사용하지 않는다. R 기초 범위는 18구간·1,739줄·자료행125개로 계량했으며,
자료행은 독립 예외 개수가 아니다. 부록 B1/B3/D의 원래 표는 대체 경로로 보존한다.

## Z. 전체 DN과 현재 선수 방어의 작은 보충

Z1–Z4가 구조적 W/L와 전체 DN을 증명하고, Z5가 S의 현재 선수 비패로 전체
Z 유지를 닫는다. 옛 [P′ 국소 인증](LOCAL_CERTIFICATES.md), [이전 DN](DZ_NO_LOSS_GEOMETRY.md),
[DZ′](DZ_LOCAL_STRUCTURE.md)는 보존한 대조 경로이며 현행 주증명의 전제가 아니다.
[장부](../docs/PROOF_BURDEN_LEDGER.md)는 남는 국소 Q·R 기초·거리 표의 부담을 기록한다.

### Z1. 새 역기하 보조정리 DN-S

[DN-S의 열 행과 완전한 원점 배제](DN_SPLIT_PREDECESSORS.md)는 잔여 96쌍 중
S 출발 48쌍을 처리한다. 기존 요약표를 복사한 것이 아니라, 세 도착에서 가능한
역이동을 분류한 증명이다. B 출발은 다음 Z2, E는 Z3, 낮은 S는 Z4의 정의로 처리한다.

### Z2. 단일 피해와 세 피신으로 B 전체를 처리하는 DN-B

[DN-B](DN_B_PREDECESSORS.md)는 정리 11/TB1의 기존 후보를 사용하되, 나머지 아홉
후보의 상대 비패를 피해 a·세 피신 형식·두 중앙 응수로 증명한다. 완성된 D 분류를
전제로 하지 않는다. 원래 7,204 직전 쌍의 검색을 새 전제로 숨기지 않으며,
후보 네 행·피신 세 형식·B2 두 봉쇄·C3 한 경계를 직접 검토한다. R의 선행 기초는
위 R절의 보충 자료로 유지한다. 이 비용까지 0이라고 주장하지 않는다.


### Z3. E-DIRECT의 여덟 점유 규칙과 EF의 공격 쌍 고정

[E-DIRECT 전체 증명](EMPTY_CENTER_DIRECT_GEOMETRY.md)에 17형태/56삼중항의 완전
분할, 여덟 규칙의 모든 조건, K_E 여섯 전술과 두 가족의 공격 쌍 고정을 직접 적었다.
이 경로는 옛 EC-4의 110개 N 값 경계를 읽지 않는다. 선행 PF3/PK4/ST/F/N/CA/CJ의
비패를 재사용하며 그 증명의 비용을 없애지 않는다. 기존 EC-2의 여섯 전술은 유지하고,
EC-3의 다섯 역상 수를 전제로 삼는 대신 ab/c/d 점유의 공통 역기하를 사용한다.

### Z4. 구조적 Q와 세 깊은 패배

[STRUCTURAL-WL/DN](STRUCTURAL_WL_AND_DN.md)은 C0/C1/Q, 네 Q의 20응수,
다섯 진입, 깊은 세 패배의 잔여 6행, 깊은 승리 1수를 직접 제시한다.
Q 진입을 W 정의에 넣어 F70 목록 포함을 별도 전제로 요구하지 않는다.
B 아홉 후보의 현재 선수 R 비패는 Z2의 상대 비패와 별도로 증명한다.
이로써 Q_B=BX7, W의 증인과 전체 DN이 성립한다. 각 국면의 국소 Q 검사는
여전히 필요하다. 다음 Z5가 S 방어의 완전성을 닫는다.

### Z5. S의 현재 선수 방어와 첫 수 보조정리 S0

[S-CURRENT 전체 증명](S_CURRENT_PLAYER_DEFENSE.md)에 이중 위협 6행, 가로 밀기의
3×10 점유 분할, 그중 외길 7행·두 추가 피신의 합법성과 선행 비패를 적었다.
현재 선수 비패의 첫 수는 상대 W일 수 없고 DN에 의해 L도 아니므로 Z다.
B의 현재 선수 R 비패와 N/E 정의의 머무는 수까지 결합하면 모든 Z에서 유지 수가
있고 양쪽 각각의 비패가 따른다. P′/G8이나 추가 여덟 상대 차례 문은 쓰지 않는다.

## Z6. 느린 양보 하나와 E 우회: 새 전역 12 상한

[DB-G](STRUCTURAL_DISTANCE_BOUND.md)의 느린 C1/Q8/W9, N 역상과 E 우회를 사용한다.
역상 2+7+4+3행·네 B 진입·여섯 Q의 36응수를 그 보충 장에 직접 적었다.
D의 원래 27행과 높은 경계 목록은 새 상한의 전제에서 제외되며 삭제하지 않는다.
E의 DL 15행은 새 구조적 W/L·Z 비패에 연결하여 그대로 사용한다.
