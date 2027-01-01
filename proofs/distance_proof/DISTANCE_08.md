# 정확한 거리 8 ply의 경우표

[거리 정리와 읽는 방법](../EXACT_DISTANCE.md)을 먼저 적용한다. 아래 대표는 모두 흑 차례다. 선택 수는 W에서 가장 빠른 강제 승리 수, L에서 가장 긴 저항 수다. 도착의 W/L/D는 **그 도착에서 둘 선수**의 관점이다.

## 대표와 선택 수

| 번호 | 흑/회색 | 값 | 최적 수 |
|---|---|---|---|
| D08_001 | abh/def | L | ab→bc |
| D08_002 | abh/gij | L | h→e |
| D08_003 | abi/efg | L | i→j |
| D08_004 | abi/ehj | L | b→f |
| D08_005 | abj/egi | L | a→d |
| D08_006 | ach/def | L | a→b |
| D08_007 | aci/bde | L | c→f |
| D08_008 | adj/egi | L | a→b |
| D08_009 | afg/bde | L | f→i |
| D08_010 | afh/bde | L | h→i |
| D08_011 | afh/deg | L | a→b |
| D08_012 | afi/bde | L | f→g |
| D08_013 | agh/bde | L | h→i |
| D08_014 | agi/def | L | g→j |

## 모든 합법 수와 도착의 근거

`D`는 기존 전체 승무패 정리의 무승부, `W1 쌍⇒칸`은 그 자리의 즉시 퇴장이다. `Dnn_kkk[gC]`는 실제 도착에 해당 대칭을 적용하여 다른 거리 문서의 대표를 얻는다는 뜻이다. `pass`는 합법 구슬 이동이 없는 경우의 유일한 강제 패스다.

| 번호 | 수 | 실제 도착 | 도착의 근거 |
|---|---|---|---|
| D08_001 | ab→bc | bch/def;G | D07_026[HC] |
| D08_001 | b→c | ach/def;G | D05_098[IC] |
| D08_001 | h→i | abi/def;G | D05_096[IC] |
| D08_002 | a→d | bdh/gij;G | W1 ij⇒h |
| D08_002 | a→e | beh/gij;G | W1 ij⇒h |
| D08_002 | ab→bc | bch/gij;G | W1 ij⇒h |
| D08_002 | ab→de | deh/gij;G | W1 ij⇒h |
| D08_002 | ab→ef | efh/gij;G | W1 ij⇒h |
| D08_002 | b→c | ach/gij;G | W1 ij⇒h |
| D08_002 | b→e | aeh/gij;G | W1 ij⇒h |
| D08_002 | b→f | afh/gij;G | W1 ij⇒h |
| D08_002 | h→d | abd/gij;G | D05_003[RC] |
| D08_002 | h→e | abe/gij;G | D07_001[RC] |
| D08_003 | a→d | bdi/efg;G | W1 ef⇒d |
| D08_003 | ab→bc | bci/efg;G | D05_096[LC] |
| D08_003 | b→c | aci/efg;G | D05_099[LC] |
| D08_003 | i→h | abh/efg;G | D03_147[LC] |
| D08_003 | i→j | abj/efg;G | D07_026[RC] |
| D08_004 | a→d | bdi/ehj;G | W1 eh⇒b |
| D08_004 | ab→bc | bci/ehj;G | W1 eh⇒b |
| D08_004 | b→c | aci/ehj;G | D05_016[HC] |
| D08_004 | b→f | afi/ehj;G | D07_005[HC] |
| D08_004 | i→f | abf/ehj;G | W1 eh⇒b |
| D08_005 | a→d | bdj/egi;G | D07_025[RC] |
| D08_005 | ab→bc | bcj/egi;G | D03_131[RC] |
| D08_005 | b→c | acj/egi;G | W1 ei⇒a |
| D08_005 | b→f | afj/egi;G | W1 ei⇒a |
| D08_005 | j→f | abf/egi;G | W1 ei⇒a |
| D08_006 | a→b | bch/def;G | D07_026[HC] |
| D08_006 | c→b | abh/def;G | D05_095[IC] |
| D08_006 | c→g | agh/def;G | W1 ef⇒g |
| D08_006 | h→i | aci/def;G | D05_099[IC] |
| D08_007 | c→f | afi/bde;G | D07_023[IC] |
| D08_007 | c→g | agi/bde;G | D07_024[IC] |
| D08_007 | i→f | acf/bde;G | D03_113[IC] |
| D08_007 | i→h | ach/bde;G | W1 be⇒h |
| D08_007 | i→j | acj/bde;G | D05_082[IC] |
| D08_008 | a→b | bdj/egi;G | D07_025[RC] |
| D08_008 | d→h | ahj/egi;G | W1 ei⇒a |
| D08_008 | j→f | adf/egi;G | W1 ei⇒a |
| D08_009 | f→c | acg/bde;G | D03_114[IC] |
| D08_009 | f→i | agi/bde;G | D07_024[IC] |
| D08_009 | f→j | agj/bde;G | D03_117[IC] |
| D08_009 | fg→ij | aij/bde;G | D03_118[IC] |
| D08_009 | g→c | acf/bde;G | D03_113[IC] |
| D08_009 | g→j | afj/bde;G | D03_116[IC] |
| D08_010 | f→c | ach/bde;G | W1 be⇒h |
| D08_010 | f→g | agh/bde;G | W1 be⇒h |
| D08_010 | f→i | ahi/bde;G | W1 be⇒h |
| D08_010 | f→j | ahj/bde;G | W1 be⇒h |
| D08_010 | h→i | afi/bde;G | D07_023[IC] |
| D08_011 | a→b | bfh/deg;G | D07_033[HC] |
| D08_011 | f→b | abh/deg;G | D07_027[IC] |
| D08_011 | f→c | ach/deg;G | D07_030[IC] |
| D08_011 | f→i | ahi/deg;G | D07_027[HC] |
| D08_011 | f→j | ahj/deg;G | D07_030[HC] |
| D08_011 | h→i | afi/deg;G | D07_033[IC] |
| D08_012 | f→c | aci/bde;G | D03_115[IC] |
| D08_012 | f→g | agi/bde;G | D07_024[IC] |
| D08_012 | f→j | aij/bde;G | D03_118[IC] |
| D08_012 | fi→cf | acf/bde;G | D03_113[IC] |
| D08_012 | fi→gj | agj/bde;G | D03_117[IC] |
| D08_012 | i→h | afh/bde;G | W1 be⇒h |
| D08_012 | i→j | afj/bde;G | D03_116[IC] |
| D08_013 | g→c | ach/bde;G | W1 be⇒h |
| D08_013 | g→f | afh/bde;G | W1 be⇒h |
| D08_013 | g→j | ahj/bde;G | W1 be⇒h |
| D08_013 | h→i | agi/bde;G | D07_024[IC] |
| D08_014 | a→b | bgi/def;G | W1 ef⇒g |
| D08_014 | g→c | aci/def;G | D05_099[IC] |
| D08_014 | g→j | aij/def;G | D07_026[IC] |
| D08_014 | i→h | agh/def;G | W1 ef⇒g |
| D08_014 | i→j | agj/def;G | W1 ef⇒g |

이 문서는 대표 14개와 그 모든 합법 수 73개를 포함한다.
