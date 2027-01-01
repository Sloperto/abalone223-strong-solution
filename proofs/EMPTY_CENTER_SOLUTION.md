# 중앙 두 칸이 모두 빈 경우의 완전 분류

E는 e,f가 모두 빈 국면이다. [정리 27](CENTER_REDUCTION.md)에 따라 E의 비종료 수는 E, A, N 중 하나로 간다. A는 기본 중앙 점유 정리로, N은 [정리 32](NONOWNER_SOLUTION.md)로 이미 해결했다.

이 문서는 한 수로 중앙에 들어가 이기는 V 유형, 그 밖의 Z 유형, 모든 배치를 덮는 기하학적 경우표를 제시한다. Z의 참조 단계는 엄격히 감소한다. 중앙 공백 부류에는 새로운 무승부 순환 가정이 필요하지 않다.

## 1. 중앙 진입으로 이기는 V 유형

아래 대표는 모두 흑 차례다. 실제 도착에서 회색이 현재 선수이며, A:L 또는 N:L은 그 회색이 패배한다는 뜻이다. A의 값은 기본 정리 4, N의 값은 정리 32의 한 수 검사로 판단한다. 특히 N:L은 그곳의 모든 합법 수가 상대의 이미 증명된 W로 간다는 조건이다.

| 이름 | 흑/회색 | 승리 수 | 실제 도착 국면 | 도착의 근거 |
|---|---|---|---|---|
| V01 | abc/dgh | a→e | bce/dgh;G | N:L |
| V02 | abc/dgi | ab→ef | cef/dgi;G | A:L |
| V03 | abc/dhi | a→e | bce/dhi;G | N:L |
| V04 | abc/dhj | a→e | bce/dhj;G | N:L |
| V05 | abc/dij | c→f | abf/dij;G | N:L |
| V06 | abc/hij | a→e | bce/hij;G | N:L |
| V07 | abd/ghi | a→e | bde/ghi;G | N:L |
| V08 | abd/ghj | a→e | bde/ghj;G | N:L |
| V09 | abd/gij | ab→ef | def/gij;G | A:L |
| V10 | abd/hij | a→e | bde/hij;G | N:L |
| V11 | abg/dhi | a→e | beg/dhi;G | N:L |
| V12 | abg/dhj | a→e | beg/dhj;G | N:L |
| V13 | abg/dij | g→f | abf/dij;G | N:L |
| V14 | abg/hij | a→e | beg/hij;G | N:L |
| V15 | abh/dgi | ab→ef | efh/dgi;G | A:L |
| V16 | abh/dgj | b→f | afh/dgj;G | N:L |
| V17 | abi/dgh | a→e | bei/dgh;G | N:L |
| V18 | abi/dgj | b→f | afi/dgj;G | N:L |
| V19 | abi/dhj | a→e | bei/dhj;G | N:L |
| V20 | abi/ghj | a→e | bei/ghj;G | N:L |
| V21 | abj/dgh | a→e | bej/dgh;G | N:L |
| V22 | abj/dgi | ab→ef | efj/dgi;G | A:L |
| V23 | acd/bhi | a→e | cde/bhi;G | N:L |
| V24 | acd/bhj | a→e | cde/bhj;G | N:L |
| V25 | acd/ghi | ad→be | bce/ghi;G | N:L |
| V26 | acd/ghj | ad→be | bce/ghj;G | N:L |
| V27 | acd/hij | ad→be | bce/hij;G | N:L |
| V28 | ach/bgj | c→f | afh/bgj;G | N:L |
| V29 | ach/dgj | c→f | afh/dgj;G | N:L |
| V30 | aci/bdh | a→e | cei/bdh;G | N:L |
| V31 | aci/dgh | a→e | cei/dgh;G | N:L |
| V32 | aci/dhj | a→e | cei/dhj;G | N:L |
| V33 | adg/chi | ad→be | beg/chi;G | N:L |
| V34 | adg/chj | ad→be | beg/chj;G | N:L |
| V35 | adg/hij | ad→be | beg/hij;G | N:L |
| V36 | adh/bgi | d→e | aeh/bgi;G | N:L |
| V37 | adh/bgj | d→e | aeh/bgj;G | N:L |
| V38 | adi/bcj | a→e | dei/bcj;G | N:L |
| V39 | adi/bgj | ad→eh | ehi/bgj;G | N:L |
| V40 | adi/bhj | a→e | dei/bhj;G | N:L |
| V41 | adi/cgh | i→e | ade/cgh;G | N:L |
| V42 | adi/cgj | i→f | adf/cgj;G | N:L |
| V43 | adi/chj | a→e | dei/chj;G | N:L |
| V44 | adi/ghj | i→e | ade/ghj;G | N:L |
| V45 | adj/bch | a→e | dej/bch;G | N:L |
| V46 | adj/bgh | a→e | dej/bgh;G | N:L |
| V47 | adj/cgh | a→e | dej/cgh;G | N:L |
| V48 | adj/cgi | j→f | adf/cgi;G | N:L |
| V49 | agi/bdh | a→e | egi/bdh;G | N:L |
| V50 | agi/bhj | i→f | afg/bhj;G | N:L |
| V51 | agi/cdh | a→e | egi/cdh;G | N:L |
| V52 | agi/cdj | g→f | afi/cdj;G | N:L |
| V53 | agi/chj | g→f | afi/chj;G | N:L |
| V54 | agi/dhj | a→e | egi/dhj;G | N:L |
| V55 | bdg/ach | b→e | deg/ach;G | N:L |
| V56 | bdg/ahi | b→e | deg/ahi;G | N:L |
| V57 | bdg/ahj | b→e | deg/ahj;G | N:L |
| V58 | bdg/aij | g→f | bdf/aij;G | N:L |
| V59 | bdg/hij | d→e | beg/hij;G | N:L |
| V60 | bdi/acg | b→e | dei/acg;G | N:L |
| V61 | bdi/ach | b→e | dei/ach;G | N:L |
| V62 | bdi/acj | b→e | dei/acj;G | N:L |
| V63 | bdi/agh | b→e | dei/agh;G | N:L |
| V64 | bdi/agj | b→e | dei/agj;G | N:L |
| V65 | bdi/cgj | b→f | dfi/cgj;G | N:L |

각 행에서 도착이 L이므로 원래 국면은 W다. 이 수들은 모두 중앙에 적어도 한 구슬을 넣는다. 중앙 진입 뒤에는 이미 증명한 유한 승리 전략을 사용한다.

## 2. 나머지 유한 환원 유형 Z

I,L,H,R,C의 뜻은 앞 문서와 같다. `Z03[HC]`는 실제 국면에 H와 C를 적용하면 Z03이라는 뜻이다. 아래의 단계는 종료까지의 최적 거리가 아니라 증명의 의존 순서다. V의 승리는 1절에서 먼저 증명했다.

| 이름 | 흑/회색 | 값 | 단계 |
|---|---|---|---:|
| Z01 | abh/dij | D | 1 |
| Z02 | abj/ghi | D | 1 |
| Z03 | acd/bgh | D | 1 |
| Z04 | ach/dij | D | 1 |
| Z05 | adg/bch | D | 1 |
| Z06 | adg/bci | D | 1 |
| Z07 | adg/bcj | D | 1 |
| Z08 | adh/bcg | D | 1 |
| Z09 | adh/bci | D | 1 |
| Z10 | adh/bcj | D | 1 |
| Z11 | adi/bcg | D | 1 |
| Z12 | adi/bch | D | 1 |
| Z13 | adj/bcg | D | 1 |
| Z14 | adj/bci | D | 1 |
| Z15 | agh/bcd | D | 1 |
| Z16 | agi/bcd | D | 1 |
| Z17 | adj/ghi | L | 1 |
| Z18 | acd/bgi | D | 2 |
| Z19 | acd/bgj | D | 2 |
| Z20 | acd/bij | D | 2 |
| Z21 | acd/gij | D | 2 |
| Z22 | ach/bdi | D | 2 |
| Z23 | ach/bdj | D | 2 |
| Z24 | ach/bgi | D | 2 |
| Z25 | ach/bij | D | 2 |
| Z26 | ach/dgi | D | 2 |
| Z27 | aci/bdg | D | 2 |
| Z28 | adg/bhi | D | 2 |
| Z29 | adg/bhj | D | 2 |
| Z30 | adg/bij | D | 2 |
| Z31 | adg/cij | D | 2 |
| Z32 | adh/cgj | D | 2 |
| Z33 | adi/bgh | D | 2 |
| Z34 | adj/bgi | D | 2 |
| Z35 | agh/bci | D | 2 |
| Z36 | agh/bcj | D | 2 |
| Z37 | agh/bdi | D | 2 |
| Z38 | agi/bch | D | 2 |
| Z39 | agi/bcj | D | 2 |
| Z40 | agi/bdj | D | 2 |
| Z41 | abh/gij | L | 2 |
| Z42 | abj/dhi | L | 2 |
| Z43 | ach/gij | L | 2 |
| Z44 | adj/bhi | L | 2 |
| Z45 | adj/chi | L | 2 |
| Z46 | aci/bdj | D | 3 |
| Z47 | agh/bdj | D | 3 |
| Z48 | aci/bhj | D | 4 |
| Z49 | agh/cdj | D | 4 |
| Z50 | bdg/aci | D | 4 |
| Z51 | ach/bdg | D | 5 |

## 3. Z에서 가능한 모든 수

같은 이름의 모든 행을 합치면 그 국면의 합법 수 전부다. `즉시`는 도착의 현재 선수가 표시된 쌍으로 퇴장시킨다는 뜻이다. A·N 참조는 이미 해결한 부류이며, Z 참조는 반드시 더 작은 단계로 간다. D 대표마다 선택 열에 한 개의 안전한 수를 표시했다. L 대표에는 안전한 수가 없다.

| 이름 | 현재 선수의 수 | 실제 도착 국면 | 도착의 근거 | 안전한 선택 |
|---|---|---|---|---|
| Z01 | a→e | beh/dij;G | N:W |  |
| Z01 | ab→bc | bch/dij;G | 즉시 ij⇒h |  |
| Z01 | ab→ef | efh/dij;G | A:W |  |
| Z01 | b→c | ach/dij;G | 즉시 ij⇒h |  |
| Z01 | b→e | aeh/dij;G | N:W |  |
| Z01 | b→f | afh/dij;G | N:W |  |
| Z01 | h→e | abe/dij;G | N:D | 선택 |
| Z02 | a→d | bdj/ghi;G | 즉시 hi⇒j |  |
| Z02 | a→e | bej/ghi;G | N:W |  |
| Z02 | ab→bc | bcj/ghi;G | 즉시 hi⇒j |  |
| Z02 | ab→de | dej/ghi;G | N:W |  |
| Z02 | ab→ef | efj/ghi;G | A:W |  |
| Z02 | b→c | acj/ghi;G | 즉시 hi⇒j |  |
| Z02 | b→e | aej/ghi;G | N:W |  |
| Z02 | b→f | afj/ghi;G | N:W |  |
| Z02 | j→f | abf/ghi;G | N:D | 선택 |
| Z03 | a→e | cde/bgh;G | N:D | 선택 |
| Z03 | c→f | adf/bgh;G | N:W |  |
| Z03 | d→e | ace/bgh;G | N:D |  |
| Z04 | a→b | bch/dij;G | 즉시 ij⇒h |  |
| Z04 | a→e | ceh/dij;G | N:W |  |
| Z04 | c→b | abh/dij;G | 즉시 ij⇒h |  |
| Z04 | c→f | afh/dij;G | N:W |  |
| Z04 | c→g | agh/dij;G | 즉시 ij⇒h |  |
| Z04 | h→e | ace/dij;G | N:D | 선택 |
| Z05 | a→e | deg/bch;G | N:D | 선택 |
| Z05 | d→e | aeg/bch;G | N:W |  |
| Z05 | g→f | adf/bch;G | N:W |  |
| Z05 | g→j | adj/bch;G | 즉시 bc⇒a |  |
| Z06 | a→e | deg/bci;G | N:D | 선택 |
| Z06 | ad→eh | egh/bci;G | N:D |  |
| Z06 | d→e | aeg/bci;G | N:W |  |
| Z06 | d→h | agh/bci;G | 즉시 bc⇒a |  |
| Z06 | g→f | adf/bci;G | N:W |  |
| Z06 | g→j | adj/bci;G | 즉시 bc⇒a |  |
| Z07 | a→e | deg/bcj;G | N:D | 선택 |
| Z07 | ad→eh | egh/bcj;G | N:D |  |
| Z07 | d→e | aeg/bcj;G | N:W |  |
| Z07 | d→h | agh/bcj;G | 즉시 bc⇒a |  |
| Z07 | g→f | adf/bcj;G | N:W |  |
| Z08 | a→e | deh/bcg;G | N:D | 선택 |
| Z08 | d→e | aeh/bcg;G | N:W |  |
| Z08 | dh→ei | aei/bcg;G | N:W |  |
| Z08 | h→e | ade/bcg;G | N:W |  |
| Z08 | h→i | adi/bcg;G | 즉시 bc⇒a |  |
| Z09 | a→e | deh/bci;G | N:D | 선택 |
| Z09 | d→e | aeh/bci;G | N:W |  |
| Z09 | h→e | ade/bci;G | N:W |  |
| Z10 | a→e | deh/bcj;G | N:D | 선택 |
| Z10 | d→e | aeh/bcj;G | N:W |  |
| Z10 | dh→ei | aei/bcj;G | N:W |  |
| Z10 | h→e | ade/bcj;G | N:W |  |
| Z10 | h→i | adi/bcj;G | 즉시 bc⇒a |  |
| Z11 | a→e | dei/bcg;G | N:D | 선택 |
| Z11 | ad→eh | ehi/bcg;G | N:W |  |
| Z11 | d→e | aei/bcg;G | N:W |  |
| Z11 | d→h | ahi/bcg;G | 즉시 bc⇒a |  |
| Z11 | i→e | ade/bcg;G | N:W |  |
| Z11 | i→f | adf/bcg;G | N:W |  |
| Z11 | i→h | adh/bcg;G | 즉시 bc⇒a |  |
| Z11 | i→j | adj/bcg;G | 즉시 bc⇒a |  |
| Z12 | a→e | dei/bch;G | N:D | 선택 |
| Z12 | d→e | aei/bch;G | N:W |  |
| Z12 | i→e | ade/bch;G | N:W |  |
| Z12 | i→f | adf/bch;G | N:W |  |
| Z12 | i→j | adj/bch;G | 즉시 bc⇒a |  |
| Z13 | a→e | dej/bcg;G | N:D | 선택 |
| Z13 | ad→eh | ehj/bcg;G | N:W |  |
| Z13 | d→e | aej/bcg;G | N:W |  |
| Z13 | d→h | ahj/bcg;G | 즉시 bc⇒a |  |
| Z13 | j→f | adf/bcg;G | N:W |  |
| Z13 | j→i | adi/bcg;G | 즉시 bc⇒a |  |
| Z14 | a→e | dej/bci;G | N:W |  |
| Z14 | ad→eh | ehj/bci;G | N:D | 선택 |
| Z14 | d→e | aej/bci;G | N:W |  |
| Z14 | d→h | ahj/bci;G | 즉시 bc⇒a |  |
| Z14 | j→f | adf/bci;G | N:W |  |
| Z14 | j→g | adg/bci;G | 즉시 bc⇒a |  |
| Z15 | a→e | egh/bcd;G | N:D | 선택 |
| Z15 | g→f | afh/bcd;G | N:W |  |
| Z15 | g→j | ahj/bcd;G | 즉시 bc⇒a |  |
| Z15 | h→e | aeg/bcd;G | N:W |  |
| Z15 | h→i | agi/bcd;G | 즉시 bc⇒a |  |
| Z16 | a→e | egi/bcd;G | N:D | 선택 |
| Z16 | g→f | afi/bcd;G | N:W |  |
| Z16 | g→j | aij/bcd;G | 즉시 bc⇒a |  |
| Z16 | i→e | aeg/bcd;G | N:W |  |
| Z16 | i→f | afg/bcd;G | N:W |  |
| Z16 | i→h | agh/bcd;G | 즉시 bc⇒a |  |
| Z16 | i→j | agj/bcd;G | 즉시 bc⇒a |  |
| Z17 | a→b | bdj/ghi;G | 즉시 hi⇒j |  |
| Z17 | a→e | dej/ghi;G | N:W |  |
| Z17 | ad→be | bej/ghi;G | N:W |  |
| Z17 | d→e | aej/ghi;G | N:W |  |
| Z17 | j→f | adf/ghi;G | N:W |  |
| Z18 | a→e | cde/bgi;G | N:W |  |
| Z18 | ad→eh | ceh/bgi;G | N:W |  |
| Z18 | c→f | adf/bgi;G | N:W |  |
| Z18 | d→e | ace/bgi;G | N:D | 선택 |
| Z18 | d→h | ach/bgi;G | V62[LC] |  |
| Z19 | a→e | cde/bgj;G | N:W |  |
| Z19 | ad→eh | ceh/bgj;G | N:D |  |
| Z19 | c→f | adf/bgj;G | N:D | 선택 |
| Z19 | d→e | ace/bgj;G | N:W |  |
| Z19 | d→h | ach/bgj;G | V43[RC] |  |
| Z20 | a→e | cde/bij;G | N:W |  |
| Z20 | ad→eh | ceh/bij;G | N:W |  |
| Z20 | c→f | adf/bij;G | N:W |  |
| Z20 | c→g | adg/bij;G | V18[RC] |  |
| Z20 | d→e | ace/bij;G | N:D | 선택 |
| Z20 | d→h | ach/bij;G | 즉시 ij⇒h |  |
| Z21 | a→b | bcd/gij;G | V07[RC] |  |
| Z21 | a→e | cde/gij;G | N:D | 선택 |
| Z21 | ad→be | bce/gij;G | N:W |  |
| Z21 | ad→eh | ceh/gij;G | N:W |  |
| Z21 | c→b | abd/gij;G | V09[RC] |  |
| Z21 | c→f | adf/gij;G | N:D |  |
| Z21 | d→e | ace/gij;G | N:W |  |
| Z21 | d→h | ach/gij;G | 즉시 ij⇒h |  |
| Z22 | a→e | ceh/bdi;G | N:D | 선택 |
| Z22 | c→f | afh/bdi;G | N:W |  |
| Z22 | c→g | agh/bdi;G | V63[IC] |  |
| Z22 | h→e | ace/bdi;G | N:D |  |
| Z23 | a→e | ceh/bdj;G | N:D | 선택 |
| Z23 | c→f | afh/bdj;G | N:W |  |
| Z23 | c→g | agh/bdj;G | V52[RC] |  |
| Z23 | h→e | ace/bdj;G | N:D |  |
| Z23 | h→i | aci/bdj;G | V50[RC] |  |
| Z24 | a→d | cdh/bgi;G | V64[LC] |  |
| Z24 | a→e | ceh/bgi;G | N:W |  |
| Z24 | c→f | afh/bgi;G | N:D | 선택 |
| Z24 | h→d | acd/bgi;G | V60[LC] |  |
| Z24 | h→e | ace/bgi;G | N:D |  |
| Z25 | a→d | cdh/bij;G | 즉시 ij⇒h |  |
| Z25 | a→e | ceh/bij;G | N:W |  |
| Z25 | c→f | afh/bij;G | N:W |  |
| Z25 | c→g | agh/bij;G | 즉시 ij⇒h |  |
| Z25 | h→d | acd/bij;G | V20[RC] |  |
| Z25 | h→e | ace/bij;G | N:D | 선택 |
| Z26 | a→b | bch/dgi;G | V58[HC] |  |
| Z26 | a→e | ceh/dgi;G | N:D | 선택 |
| Z26 | c→b | abh/dgi;G | V56[HC] |  |
| Z26 | c→f | afh/dgi;G | N:W |  |
| Z26 | h→e | ace/dgi;G | N:D |  |
| Z27 | a→e | cei/bdg;G | N:D | 선택 |
| Z27 | c→f | afi/bdg;G | N:D |  |
| Z27 | i→e | ace/bdg;G | N:D |  |
| Z27 | i→f | acf/bdg;G | N:D |  |
| Z27 | i→h | ach/bdg;G | V55[IC] |  |
| Z27 | i→j | acj/bdg;G | V55[LC] |  |
| Z28 | a→e | deg/bhi;G | N:D | 선택 |
| Z28 | d→e | aeg/bhi;G | N:D |  |
| Z28 | g→c | acd/bhi;G | V19[HC] |  |
| Z28 | g→f | adf/bhi;G | N:W |  |
| Z28 | g→j | adj/bhi;G | 즉시 hi⇒j |  |
| Z29 | a→e | deg/bhj;G | N:D | 선택 |
| Z29 | d→e | aeg/bhj;G | N:D |  |
| Z29 | g→c | acd/bhj;G | V32[HC] |  |
| Z29 | g→f | adf/bhj;G | N:W |  |
| Z30 | a→e | deg/bij;G | N:D | 선택 |
| Z30 | ad→eh | egh/bij;G | N:W |  |
| Z30 | d→e | aeg/bij;G | N:D |  |
| Z30 | d→h | agh/bij;G | 즉시 ij⇒h |  |
| Z30 | g→c | acd/bij;G | V20[RC] |  |
| Z30 | g→f | adf/bij;G | N:W |  |
| Z31 | a→b | bdg/cij;G | V15[RC] |  |
| Z31 | a→e | deg/cij;G | N:D | 선택 |
| Z31 | ad→be | beg/cij;G | N:D |  |
| Z31 | ad→eh | egh/cij;G | N:W |  |
| Z31 | d→e | aeg/cij;G | N:D |  |
| Z31 | d→h | agh/cij;G | 즉시 ij⇒h |  |
| Z31 | g→f | adf/cij;G | N:D |  |
| Z32 | a→b | bdh/cgj;G | V37[LC] |  |
| Z32 | a→e | deh/cgj;G | N:D | 선택 |
| Z32 | ad→be | beh/cgj;G | N:W |  |
| Z32 | d→e | aeh/cgj;G | N:W |  |
| Z32 | dh→ei | aei/cgj;G | N:W |  |
| Z32 | h→e | ade/cgj;G | N:D |  |
| Z32 | h→i | adi/cgj;G | V37[RC] |  |
| Z33 | a→e | dei/bgh;G | N:D | 선택 |
| Z33 | d→e | aei/bgh;G | N:D |  |
| Z33 | i→e | ade/bgh;G | N:D |  |
| Z33 | i→f | adf/bgh;G | N:W |  |
| Z33 | i→j | adj/bgh;G | V51[HC] |  |
| Z34 | a→e | dej/bgi;G | N:W |  |
| Z34 | ad→eh | ehj/bgi;G | N:D | 선택 |
| Z34 | d→e | aej/bgi;G | N:W |  |
| Z34 | d→h | ahj/bgi;G | V62[RC] |  |
| Z34 | j→f | adf/bgi;G | N:W |  |
| Z35 | a→d | dgh/bci;G | V18[LC] |  |
| Z35 | a→e | egh/bci;G | N:D | 선택 |
| Z35 | g→f | afh/bci;G | N:W |  |
| Z35 | g→j | ahj/bci;G | 즉시 bc⇒a |  |
| Z35 | h→d | adg/bci;G | 즉시 bc⇒a |  |
| Z35 | h→e | aeg/bci;G | N:W |  |
| Z36 | a→d | dgh/bcj;G | V16[LC] |  |
| Z36 | a→e | egh/bcj;G | N:D | 선택 |
| Z36 | g→f | afh/bcj;G | N:W |  |
| Z36 | h→d | adg/bcj;G | 즉시 bc⇒a |  |
| Z36 | h→e | aeg/bcj;G | N:W |  |
| Z36 | h→i | agi/bcj;G | 즉시 bc⇒a |  |
| Z37 | a→e | egh/bdi;G | N:D | 선택 |
| Z37 | g→c | ach/bdi;G | V61[IC] |  |
| Z37 | g→f | afh/bdi;G | N:W |  |
| Z37 | g→j | ahj/bdi;G | V61[HC] |  |
| Z37 | h→e | aeg/bdi;G | N:D |  |
| Z38 | a→d | dgi/bch;G | V22[LC] |  |
| Z38 | a→e | egi/bch;G | N:D | 선택 |
| Z38 | g→f | afi/bch;G | N:W |  |
| Z38 | g→j | aij/bch;G | 즉시 bc⇒a |  |
| Z38 | i→e | aeg/bch;G | N:W |  |
| Z38 | i→f | afg/bch;G | N:W |  |
| Z38 | i→j | agj/bch;G | 즉시 bc⇒a |  |
| Z39 | a→d | dgi/bcj;G | V15[LC] |  |
| Z39 | a→e | egi/bcj;G | N:D | 선택 |
| Z39 | g→f | afi/bcj;G | N:W |  |
| Z39 | i→e | aeg/bcj;G | N:W |  |
| Z39 | i→f | afg/bcj;G | N:W |  |
| Z39 | i→h | agh/bcj;G | 즉시 bc⇒a |  |
| Z40 | a→e | egi/bdj;G | N:D | 선택 |
| Z40 | g→c | aci/bdj;G | V50[RC] |  |
| Z40 | g→f | afi/bdj;G | N:W |  |
| Z40 | i→e | aeg/bdj;G | N:D |  |
| Z40 | i→f | afg/bdj;G | N:D |  |
| Z40 | i→h | agh/bdj;G | V52[RC] |  |
| Z41 | a→d | bdh/gij;G | 즉시 ij⇒h |  |
| Z41 | a→e | beh/gij;G | N:W |  |
| Z41 | ab→bc | bch/gij;G | 즉시 ij⇒h |  |
| Z41 | ab→de | deh/gij;G | N:W |  |
| Z41 | ab→ef | efh/gij;G | A:W |  |
| Z41 | b→c | ach/gij;G | 즉시 ij⇒h |  |
| Z41 | b→e | aeh/gij;G | N:W |  |
| Z41 | b→f | afh/gij;G | N:W |  |
| Z41 | h→d | abd/gij;G | V09[RC] |  |
| Z41 | h→e | abe/gij;G | N:W |  |
| Z42 | a→e | bej/dhi;G | N:W |  |
| Z42 | ab→bc | bcj/dhi;G | 즉시 hi⇒j |  |
| Z42 | ab→ef | efj/dhi;G | A:W |  |
| Z42 | b→c | acj/dhi;G | 즉시 hi⇒j |  |
| Z42 | b→e | aej/dhi;G | N:W |  |
| Z42 | b→f | afj/dhi;G | N:W |  |
| Z42 | j→f | abf/dhi;G | N:W |  |
| Z42 | j→g | abg/dhi;G | V07[HC] |  |
| Z43 | a→b | bch/gij;G | 즉시 ij⇒h |  |
| Z43 | a→d | cdh/gij;G | 즉시 ij⇒h |  |
| Z43 | a→e | ceh/gij;G | N:W |  |
| Z43 | c→b | abh/gij;G | 즉시 ij⇒h |  |
| Z43 | c→f | afh/gij;G | N:W |  |
| Z43 | h→d | acd/gij;G | V08[RC] |  |
| Z43 | h→e | ace/gij;G | N:W |  |
| Z44 | a→e | dej/bhi;G | N:W |  |
| Z44 | d→e | aej/bhi;G | N:W |  |
| Z44 | j→f | adf/bhi;G | N:W |  |
| Z44 | j→g | adg/bhi;G | V17[HC] |  |
| Z45 | a→b | bdj/chi;G | 즉시 hi⇒j |  |
| Z45 | a→e | dej/chi;G | N:W |  |
| Z45 | ad→be | bej/chi;G | N:W |  |
| Z45 | d→e | aej/chi;G | N:W |  |
| Z45 | j→f | adf/chi;G | N:W |  |
| Z45 | j→g | adg/chi;G | V21[HC] |  |
| Z46 | a→e | cei/bdj;G | N:D | 선택 |
| Z46 | c→f | afi/bdj;G | N:W |  |
| Z46 | c→g | agi/bdj;G | Z40[RC] |  |
| Z46 | i→e | ace/bdj;G | N:D |  |
| Z46 | i→f | acf/bdj;G | N:D |  |
| Z46 | i→h | ach/bdj;G | V53[RC] |  |
| Z47 | a→e | egh/bdj;G | N:D | 선택 |
| Z47 | g→c | ach/bdj;G | V53[RC] |  |
| Z47 | g→f | afh/bdj;G | N:W |  |
| Z47 | h→e | aeg/bdj;G | N:D |  |
| Z47 | h→i | agi/bdj;G | Z40[RC] |  |
| Z48 | a→d | cdi/bhj;G | Z46[HC] | 선택 |
| Z48 | a→e | cei/bhj;G | N:D |  |
| Z48 | c→f | afi/bhj;G | N:D |  |
| Z48 | c→g | agi/bhj;G | Z46[RC] |  |
| Z48 | i→e | ace/bhj;G | N:D |  |
| Z48 | i→f | acf/bhj;G | N:D |  |
| Z49 | a→b | bgh/cdj;G | Z47[LC] | 선택 |
| Z49 | a→e | egh/cdj;G | N:D |  |
| Z49 | g→f | afh/cdj;G | N:D |  |
| Z49 | h→e | aeg/cdj;G | N:D |  |
| Z49 | h→i | agi/cdj;G | Z47[RC] |  |
| Z50 | b→e | deg/aci;G | N:D | 선택 |
| Z50 | b→f | dfg/aci;G | N:D |  |
| Z50 | d→e | beg/aci;G | N:D |  |
| Z50 | d→h | bgh/aci;G | Z46[LC] |  |
| Z50 | g→f | bdf/aci;G | N:D |  |
| Z50 | g→j | bdj/aci;G | Z46[IC] |  |
| Z51 | a→e | ceh/bdg;G | N:D | 선택 |
| Z51 | c→f | afh/bdg;G | N:W |  |
| Z51 | h→e | ace/bdg;G | N:D |  |
| Z51 | h→i | aci/bdg;G | Z50[IC] |  |

## 보조정리 33. Z 유형의 값과 진행

2절의 W/D/L 중 실제로 나타나는 D와 L의 값은 표대로다. D에서 패배를 허용하지 않는 수만 계속 두면, 최대 다섯 번의 구슬 이동 안에 중앙이 점유된다.

**증명.** 단계를 따라 귀납한다. L 대표의 모든 수는 즉시 퇴장, V, A 또는 N의 W로 간다. 따라서 현재 선수가 어느 수를 선택해도 상대가 유한하게 이긴다.

D 대표에서는 모든 수가 도착의 현재 선수에게 W 또는 D를 준다. 선택 열의 수는 N의 D 또는 앞 단계 Z의 D로 간다. 따라서 현재 선수는 패배를 피할 수 있다. 상대도 임의의 도착에서 W 또는 D의 전략을 사용해 패배를 피할 수 있으므로 원래 국면은 D다. 앞 단계 Z 참조가 쓰이는 경우에는 귀납 가정이 적용된다.

D에서 상대에게 W를 주는 수는 패배를 허용하므로, 비패를 보장하려면 D로 가는 수를 선택한다. E 안에 남는 그러한 수는 더 작은 단계의 Z로만 간다. 최대 단계가 5이므로 다섯 수 안에 N의 D로 가며 그곳에는 이미 중앙 구슬이 있다. 따라서 무한히 E 안에 머무는 수순을 무승부의 근거로 사용하지 않는다. ∎

## 4. 중앙 공백의 기하학적 완전성 표

현재 선수를 흑으로 놓으면 흑은 바깥 여덟 칸에서 세 칸을 가진다. 기하 대칭 I,L,H,R 중 사전식으로 가장 작은 흑 세 칸을 고르면 다음 17행이 전부다. 흑 형태를 고정하는 반사가 있으면 회색도 그 반사 중 사전식으로 가장 작은 세 칸을 택한다.

흑 세 칸의 전체 선택은 56개다. 상하 반사와 좌우 반사에 각각 고정되는 선택은 6개씩이며, 180도 회전에 고정되는 세 칸 선택은 없다. 각 반사의 고정 선택은 고정된 바깥 칸 둘 중 하나와 서로 교환되는 쌍 셋 중 하나를 고른 2×3개다. 두 반사에 동시에 고정되면 회전에도 고정되므로 그런 세 칸은 없다. 따라서 12개 선택은 크기 2인 여섯 대칭 궤도, 나머지 44개는 크기 4인 열한 궤도를 이룬다. 합계는 17행이다.

반사에 고정되지 않는 흑 형태의 행에는 남은 다섯 칸에서 회색 셋을 고르는 10가지가 있다. 반사에 고정된 흑 형태에서는 남은 다섯 칸에 고정 칸 하나와 교환 쌍 둘이 남으므로, 회색 세 칸 선택 중 반사에 고정되는 것은 2개다. 따라서 대표 수는 (10+2)/2=6가지다. 전체 경우표는 11×10+6×6=146항목이며, 아래에 모두 적었다.

| 흑 | 회색의 세 칸 : 증명 근거 | 항목 수 |
|---|---|---:|
| abc | dgh: V01[I]; dgi: V02[I]; dhi: V03[I]; dhj: V04[I]; dij: V05[I]; hij: V06[I] | 6 |
| abd | cgh: 즉시 ab⇒c; cgi: 즉시 ab⇒c; cgj: 즉시 ab⇒c; chi: 즉시 ab⇒c; chj: 즉시 ab⇒c; cij: 즉시 ab⇒c; ghi: V07[I]; ghj: V08[I]; gij: V09[I]; hij: V10[I] | 10 |
| abg | cdh: 즉시 ab⇒c; cdi: 즉시 ab⇒c; cdj: 즉시 ab⇒c; chi: 즉시 ab⇒c; chj: 즉시 ab⇒c; cij: 즉시 ab⇒c; dhi: V11[I]; dhj: V12[I]; dij: V13[I]; hij: V14[I] | 10 |
| abh | cdg: 즉시 ab⇒c; cdi: 즉시 ab⇒c; cdj: 즉시 ab⇒c; cgi: 즉시 ab⇒c; cgj: 즉시 ab⇒c; cij: 즉시 ab⇒c; dgi: V15[I]; dgj: V16[I]; dij: Z01[I]; gij: Z41[I] | 10 |
| abi | cdg: 즉시 ab⇒c; cdh: 즉시 ab⇒c; cdj: 즉시 ab⇒c; cgh: 즉시 ab⇒c; cgj: 즉시 ab⇒c; chj: 즉시 ab⇒c; dgh: V17[I]; dgj: V18[I]; dhj: V19[I]; ghj: V20[I] | 10 |
| abj | cdg: 즉시 ab⇒c; cdh: 즉시 ab⇒c; cdi: 즉시 ab⇒c; cgh: 즉시 ab⇒c; cgi: 즉시 ab⇒c; chi: 즉시 ab⇒c; dgh: V21[I]; dgi: V22[I]; dhi: Z42[I]; ghi: Z02[I] | 10 |
| acd | bgh: Z03[I]; bgi: Z18[I]; bgj: Z19[I]; bhi: V23[I]; bhj: V24[I]; bij: Z20[I]; ghi: V25[I]; ghj: V26[I]; gij: Z21[I]; hij: V27[I] | 10 |
| ach | bdg: Z51[I]; bdi: Z22[I]; bdj: Z23[I]; bgi: Z24[I]; bgj: V28[I]; bij: Z25[I]; dgi: Z26[I]; dgj: V29[I]; dij: Z04[I]; gij: Z43[I] | 10 |
| aci | bdg: Z27[I]; bdh: V30[I]; bdj: Z46[I]; bhj: Z48[I]; dgh: V31[I]; dhj: V32[I] | 6 |
| adg | bch: Z05[I]; bci: Z06[I]; bcj: Z07[I]; bhi: Z28[I]; bhj: Z29[I]; bij: Z30[I]; chi: V33[I]; chj: V34[I]; cij: Z31[I]; hij: V35[I] | 10 |
| adh | bcg: Z08[I]; bci: Z09[I]; bcj: Z10[I]; bgi: V36[I]; bgj: V37[I]; cgj: Z32[I] | 6 |
| adi | bcg: Z11[I]; bch: Z12[I]; bcj: V38[I]; bgh: Z33[I]; bgj: V39[I]; bhj: V40[I]; cgh: V41[I]; cgj: V42[I]; chj: V43[I]; ghj: V44[I] | 10 |
| adj | bcg: Z13[I]; bch: V45[I]; bci: Z14[I]; bgh: V46[I]; bgi: Z34[I]; bhi: Z44[I]; cgh: V47[I]; cgi: V48[I]; chi: Z45[I]; ghi: Z17[I] | 10 |
| agh | bcd: Z15[I]; bci: Z35[I]; bcj: Z36[I]; bdi: Z37[I]; bdj: Z47[I]; cdj: Z49[I] | 6 |
| agi | bcd: Z16[I]; bch: Z38[I]; bcj: Z39[I]; bdh: V49[I]; bdj: Z40[I]; bhj: V50[I]; cdh: V51[I]; cdj: V52[I]; chj: V53[I]; dhj: V54[I] | 10 |
| bdg | ach: V55[I]; aci: Z50[I]; ahi: V56[I]; ahj: V57[I]; aij: V58[I]; hij: V59[I] | 6 |
| bdi | acg: V60[I]; ach: V61[I]; acj: V62[I]; agh: V63[I]; agj: V64[I]; cgj: V65[I] | 6 |

## 정리 34. 중앙 공백 E의 강한 해결

E의 1,120개 국면은 W 736개, D 336개, L 48개다. 각 국면의 전략은 완전성 표가 가리키는 즉시 퇴장, V의 중앙 진입 수 또는 Z의 전략이다.

**증명.** 4절은 흑 세 칸의 모든 기하 형태와 그 뒤 남은 다섯 칸에서 회색 셋을 고르는 모든 경우를 덮는다. 각 항목은 즉시 퇴장 또는 이미 증명한 V·Z 유형의 좌표 대칭이다. 따라서 모든 E가 분류된다. W/L의 유한 승리는 이미 증명한 A·N의 전략에서 따르고, D는 보조정리 33의 엄격한 단계 감소와 N의 비패 전략에서 따른다.

전체 국면의 수는 각 항목의 기하 사본 수에 색·차례 교환의 두 경우를 곱해 센다. 두 색 배치가 함께 반사에 고정되면 사본은 4개이고, 그렇지 않으면 8개다. 이를 표의 값별로 더하면 위 개수를 얻는다. ∎

이 결과와 A·B·S·N의 정리를 합하면 모든 비종료 3대3 국면의 승무패와 그 값을 보장하는 전략이 주어진다. 첫 퇴장 뒤에는 퇴장시킨 선수가 승리하므로 종료 국면도 결정되어 있다.
