# 정확한 거리 6 ply의 경우표

[거리 정리와 읽는 방법](../EXACT_DISTANCE.md)을 먼저 적용한다. 아래 대표는 모두 흑 차례다. 선택 수는 W에서 가장 빠른 강제 승리 수, L에서 가장 긴 저항 수다. 도착의 W/L/D는 **그 도착에서 둘 선수**의 관점이다.

## 대표와 선택 수

| 번호 | 흑/회색 | 값 | 최적 수 |
|---|---|---|---|
| D06_001 | abd/egh | L | b→f |
| D06_002 | abe/fgj | L | b→c |
| D06_003 | abf/deh | L | b→c |
| D06_004 | abg/def | L | g→j |
| D06_005 | abh/dej | L | ab→bc |
| D06_006 | abh/efg | L | ab→bc |
| D06_007 | abi/def | L | ab→bc |
| D06_008 | abi/deh | L | b→c |
| D06_009 | abi/dej | L | ab→bc |
| D06_010 | abj/def | L | j→i |
| D06_011 | abj/deh | L | b→c |
| D06_012 | abj/efg | L | ab→bc |
| D06_013 | acd/egh | L | c→f |
| D06_014 | ach/bef | L | h→i |
| D06_015 | ach/dej | L | a→b |
| D06_016 | ach/efg | L | a→b |
| D06_017 | ach/fgj | L | a→d |
| D06_018 | aci/def | L | a→b |
| D06_019 | aci/deh | L | c→f |
| D06_020 | aci/dej | L | a→b |
| D06_021 | adg/cej | L | d→h |
| D06_022 | adi/ceg | L | i→f |
| D06_023 | adi/cej | L | d→h |
| D06_024 | adi/cfj | L | i→h |
| D06_025 | adi/egh | L | i→f |
| D06_026 | adj/ceg | L | a→b |
| D06_027 | adj/cei | L | a→b |
| D06_028 | adj/chi | L | j→f |
| D06_029 | adj/egh | L | j→f |
| D06_030 | adj/ghi | L | j→f |
| D06_031 | aeh/cfj | L | e→d |
| D06_032 | aei/cfg | L | i→j |
| D06_033 | afi/dej | L | f→b |
| D06_034 | agh/bej | L | h→i |
| D06_035 | agh/cde | L | a→b |
| D06_036 | agh/def | L | g→c |
| D06_037 | agi/bef | L | g→c |
| D06_038 | bdi/efg | L | d→a |

## 모든 합법 수와 도착의 근거

`D`는 기존 전체 승무패 정리의 무승부, `W1 쌍⇒칸`은 그 자리의 즉시 퇴장이다. `Dnn_kkk[gC]`는 실제 도착에 해당 대칭을 적용하여 다른 거리 문서의 대표를 얻는다는 뜻이다. `pass`는 합법 구슬 이동이 없는 경우의 유일한 강제 패스다.

| 번호 | 수 | 실제 도착 | 도착의 근거 |
|---|---|---|---|
| D06_001 | ab→bc | bcd/egh;G | W1 eh⇒b |
| D06_001 | b→c | acd/egh;G | D03_059[HC] |
| D06_001 | b→f | adf/egh;G | D05_050[HC] |
| D06_002 | a→d | bde/fgj;G | W1 fj⇒b |
| D06_002 | ab→bc | bce/fgj;G | W1 fj⇒b |
| D06_002 | ae→dh | bdh/fgj;G | W1 fj⇒b |
| D06_002 | ae→ei | bei/fgj;G | W1 fj⇒b |
| D06_002 | b→c | ace/fgj;G | D05_030[RC] |
| D06_002 | be→eh | aeh/fgj;G | D03_032[RC] |
| D06_002 | e→d | abd/fgj;G | W1 fj⇒b |
| D06_002 | e→h | abh/fgj;G | W1 fj⇒b |
| D06_002 | e→i | abi/fgj;G | W1 fj⇒b |
| D06_003 | ab→bc | bcf/deh;G | W1 eh⇒b |
| D06_003 | b→c | acf/deh;G | D05_030[HC] |
| D06_003 | bf→cg | acg/deh;G | D05_031[HC] |
| D06_003 | bf→fj | afj/deh;G | D05_027[HC] |
| D06_003 | f→c | abc/deh;G | W1 eh⇒b |
| D06_003 | f→g | abg/deh;G | W1 eh⇒b |
| D06_003 | f→i | abi/deh;G | W1 eh⇒b |
| D06_003 | f→j | abj/deh;G | W1 eh⇒b |
| D06_004 | ab→bc | bcg/def;G | W1 ef⇒g |
| D06_004 | b→c | acg/def;G | W1 ef⇒g |
| D06_004 | g→c | abc/def;G | D03_145[IC] |
| D06_004 | g→j | abj/def;G | D05_097[IC] |
| D06_005 | ab→bc | bch/dej;G | D05_068[RC] |
| D06_005 | b→c | ach/dej;G | D05_069[RC] |
| D06_005 | b→f | afh/dej;G | D05_067[RC] |
| D06_005 | h→i | abi/dej;G | D05_065[RC] |
| D06_006 | a→d | bdh/efg;G | W1 ef⇒d |
| D06_006 | ab→bc | bch/efg;G | D05_097[LC] |
| D06_006 | b→c | ach/efg;G | D03_146[LC] |
| D06_006 | h→d | abd/efg;G | W1 ef⇒d |
| D06_006 | h→i | abi/efg;G | D05_100[LC] |
| D06_007 | ab→bc | bci/def;G | D05_100[IC] |
| D06_007 | b→c | aci/def;G | D05_099[IC] |
| D06_007 | i→h | abh/def;G | D05_095[IC] |
| D06_007 | i→j | abj/def;G | D05_097[IC] |
| D06_008 | ab→bc | bci/deh;G | W1 eh⇒b |
| D06_008 | b→c | aci/deh;G | D05_026[HC] |
| D06_008 | b→f | afi/deh;G | D05_022[HC] |
| D06_008 | i→f | abf/deh;G | W1 eh⇒b |
| D06_008 | i→j | abj/deh;G | W1 eh⇒b |
| D06_009 | ab→bc | bci/dej;G | D05_063[RC] |
| D06_009 | b→c | aci/dej;G | D05_064[RC] |
| D06_009 | b→f | afi/dej;G | D05_062[RC] |
| D06_009 | i→f | abf/dej;G | D03_093[RC] |
| D06_009 | i→h | abh/dej;G | D05_070[RC] |
| D06_010 | ab→bc | bcj/def;G | D03_147[IC] |
| D06_010 | b→c | acj/def;G | D03_146[IC] |
| D06_010 | j→g | abg/def;G | W1 ef⇒g |
| D06_010 | j→i | abi/def;G | D05_096[IC] |
| D06_011 | ab→bc | bcj/deh;G | W1 eh⇒b |
| D06_011 | b→c | acj/deh;G | D05_029[HC] |
| D06_011 | b→f | afj/deh;G | D05_027[HC] |
| D06_011 | j→f | abf/deh;G | W1 eh⇒b |
| D06_011 | j→g | abg/deh;G | W1 eh⇒b |
| D06_011 | j→i | abi/deh;G | W1 eh⇒b |
| D06_012 | a→d | bdj/efg;G | W1 ef⇒d |
| D06_012 | ab→bc | bcj/efg;G | D05_095[LC] |
| D06_012 | b→c | acj/efg;G | D05_098[LC] |
| D06_012 | j→i | abi/efg;G | D05_100[LC] |
| D06_013 | a→b | bcd/egh;G | W1 eh⇒b |
| D06_013 | c→b | abd/egh;G | W1 eh⇒b |
| D06_013 | c→f | adf/egh;G | D05_050[HC] |
| D06_014 | a→d | cdh/bef;G | W1 be⇒h |
| D06_014 | c→g | agh/bef;G | W1 be⇒h |
| D06_014 | h→d | acd/bef;G | W1 ef⇒d |
| D06_014 | h→i | aci/bef;G | D05_094[IC] |
| D06_015 | a→b | bch/dej;G | D05_068[RC] |
| D06_015 | c→b | abh/dej;G | D05_070[RC] |
| D06_015 | c→f | afh/dej;G | D05_067[RC] |
| D06_015 | c→g | agh/dej;G | D05_066[RC] |
| D06_015 | h→i | aci/dej;G | D05_064[RC] |
| D06_016 | a→b | bch/efg;G | D05_097[LC] |
| D06_016 | a→d | cdh/efg;G | W1 ef⇒d |
| D06_016 | c→b | abh/efg;G | D03_147[LC] |
| D06_016 | h→d | acd/efg;G | W1 ef⇒d |
| D06_016 | h→i | aci/efg;G | D05_099[LC] |
| D06_017 | a→b | bch/fgj;G | W1 fj⇒b |
| D06_017 | a→d | cdh/fgj;G | D05_028[RC] |
| D06_017 | a→e | ceh/fgj;G | D05_027[RC] |
| D06_017 | c→b | abh/fgj;G | W1 fj⇒b |
| D06_017 | h→d | acd/fgj;G | D05_031[RC] |
| D06_017 | h→e | ace/fgj;G | D05_030[RC] |
| D06_017 | h→i | aci/fgj;G | D05_026[RC] |
| D06_018 | a→b | bci/def;G | D05_100[IC] |
| D06_018 | c→b | abi/def;G | D05_096[IC] |
| D06_018 | c→g | agi/def;G | W1 ef⇒g |
| D06_018 | i→h | ach/def;G | D05_098[IC] |
| D06_018 | i→j | acj/def;G | D03_146[IC] |
| D06_019 | a→b | bci/deh;G | W1 eh⇒b |
| D06_019 | c→b | abi/deh;G | W1 eh⇒b |
| D06_019 | c→f | afi/deh;G | D05_022[HC] |
| D06_019 | c→g | agi/deh;G | D05_024[HC] |
| D06_019 | i→f | acf/deh;G | D05_030[HC] |
| D06_019 | i→j | acj/deh;G | D05_029[HC] |
| D06_020 | a→b | bci/dej;G | D05_063[RC] |
| D06_020 | c→b | abi/dej;G | D05_065[RC] |
| D06_020 | c→f | afi/dej;G | D05_062[RC] |
| D06_020 | c→g | agi/dej;G | D05_061[RC] |
| D06_020 | i→f | acf/dej;G | D03_092[RC] |
| D06_020 | i→h | ach/dej;G | D05_069[RC] |
| D06_021 | a→b | bdg/cej;G | D03_097[LC] |
| D06_021 | d→h | agh/cej;G | D05_073[LC] |
| D06_021 | g→f | adf/cej;G | D05_074[LC] |
| D06_022 | a→b | bdi/ceg;G | D03_035[LC] |
| D06_022 | d→h | ahi/ceg;G | D03_042[LC] |
| D06_022 | i→f | adf/ceg;G | D05_038[LC] |
| D06_022 | i→h | adh/ceg;G | D03_039[LC] |
| D06_022 | i→j | adj/ceg;G | D03_037[LC] |
| D06_023 | a→b | bdi/cej;G | D03_100[LC] |
| D06_023 | d→h | ahi/cej;G | D05_072[RC] |
| D06_023 | i→f | adf/cej;G | D05_074[LC] |
| D06_023 | i→h | adh/cej;G | D03_103[LC] |
| D06_024 | a→b | bdi/cfj;G | W1 fj⇒b |
| D06_024 | a→e | dei/cfj;G | W1 cf⇒i |
| D06_024 | ad→be | bei/cfj;G | W1 fj⇒b |
| D06_024 | ad→eh | ehi/cfj;G | W1 cf⇒i |
| D06_024 | d→e | aei/cfj;G | W1 cf⇒i |
| D06_024 | d→h | ahi/cfj;G | W1 cf⇒i |
| D06_024 | i→e | ade/cfj;G | D03_060[LC] |
| D06_024 | i→h | adh/cfj;G | D05_052[LC] |
| D06_025 | a→b | bdi/egh;G | W1 eh⇒b |
| D06_025 | i→f | adf/egh;G | D05_050[HC] |
| D06_025 | i→j | adj/egh;G | D03_058[HC] |
| D06_026 | a→b | bdj/ceg;G | D05_034[LC] |
| D06_026 | d→h | ahj/ceg;G | D03_041[LC] |
| D06_026 | j→f | adf/ceg;G | D05_038[LC] |
| D06_026 | j→i | adi/ceg;G | D03_038[LC] |
| D06_027 | a→b | bdj/cei;G | D05_076[LC] |
| D06_027 | d→h | ahj/cei;G | W1 ei⇒a |
| D06_027 | j→f | adf/cei;G | W1 ei⇒a |
| D06_027 | j→g | adg/cei;G | W1 ei⇒a |
| D06_028 | a→b | bdj/chi;G | W1 hi⇒j |
| D06_028 | a→e | dej/chi;G | W1 hi⇒j |
| D06_028 | ad→be | bej/chi;G | W1 hi⇒j |
| D06_028 | d→e | aej/chi;G | W1 hi⇒j |
| D06_028 | j→f | adf/chi;G | D05_009[HC] |
| D06_028 | j→g | adg/chi;G | D03_023[HC] |
| D06_029 | a→b | bdj/egh;G | W1 eh⇒b |
| D06_029 | j→f | adf/egh;G | D05_050[HC] |
| D06_029 | j→i | adi/egh;G | D03_057[HC] |
| D06_030 | a→b | bdj/ghi;G | W1 hi⇒j |
| D06_030 | a→e | dej/ghi;G | W1 hi⇒j |
| D06_030 | ad→be | bej/ghi;G | W1 hi⇒j |
| D06_030 | d→e | aej/ghi;G | W1 hi⇒j |
| D06_030 | j→f | adf/ghi;G | D05_004[HC] |
| D06_031 | a→b | beh/cfj;G | W1 fj⇒b |
| D06_031 | a→d | deh/cfj;G | D03_060[RC] |
| D06_031 | ae→ei | ehi/cfj;G | W1 cf⇒i |
| D06_031 | e→b | abh/cfj;G | W1 fj⇒b |
| D06_031 | e→d | adh/cfj;G | D05_052[LC] |
| D06_031 | e→i | ahi/cfj;G | W1 cf⇒i |
| D06_031 | eh→be | abe/cfj;G | W1 fj⇒b |
| D06_031 | h→d | ade/cfj;G | D03_060[LC] |
| D06_031 | h→i | aei/cfj;G | W1 cf⇒i |
| D06_032 | a→b | bei/cfg;G | W1 cf⇒i |
| D06_032 | a→d | dei/cfg;G | W1 cf⇒i |
| D06_032 | ae→dh | dhi/cfg;G | W1 cf⇒i |
| D06_032 | e→b | abi/cfg;G | W1 cf⇒i |
| D06_032 | e→d | adi/cfg;G | W1 cf⇒i |
| D06_032 | e→h | ahi/cfg;G | W1 cf⇒i |
| D06_032 | ei→dh | adh/cfg;G | D03_033[LC] |
| D06_032 | i→h | aeh/cfg;G | D03_032[LC] |
| D06_032 | i→j | aej/cfg;G | D05_027[LC] |
| D06_033 | a→b | bfi/dej;G | D03_083[RC] |
| D06_033 | f→b | abi/dej;G | D05_065[RC] |
| D06_033 | f→c | aci/dej;G | D05_064[RC] |
| D06_033 | f→g | agi/dej;G | D05_061[RC] |
| D06_033 | fi→cf | acf/dej;G | D03_092[RC] |
| D06_033 | i→h | afh/dej;G | D05_067[RC] |
| D06_034 | a→d | dgh/bej;G | W1 be⇒h |
| D06_034 | g→c | ach/bej;G | W1 be⇒h |
| D06_034 | g→f | afh/bej;G | W1 be⇒h |
| D06_034 | h→d | adg/bej;G | D03_109[RC] |
| D06_034 | h→i | agi/bej;G | D05_075[RC] |
| D06_035 | a→b | bgh/cde;G | D05_061[LC] |
| D06_035 | g→f | afh/cde;G | D05_067[LC] |
| D06_035 | g→j | ahj/cde;G | D05_069[LC] |
| D06_035 | h→i | agi/cde;G | D03_085[LC] |
| D06_036 | a→b | bgh/def;G | W1 ef⇒g |
| D06_036 | g→c | ach/def;G | D05_098[IC] |
| D06_036 | g→j | ahj/def;G | D05_098[HC] |
| D06_036 | h→i | agi/def;G | W1 ef⇒g |
| D06_037 | a→d | dgi/bef;G | W1 ef⇒d |
| D06_037 | g→c | aci/bef;G | D05_094[IC] |
| D06_037 | g→j | aij/bef;G | W1 bf⇒j |
| D06_037 | i→h | agh/bef;G | W1 be⇒h |
| D06_037 | i→j | agj/bef;G | W1 bf⇒j |
| D06_038 | b→a | adi/efg;G | W1 ef⇒d |
| D06_038 | b→c | cdi/efg;G | W1 ef⇒d |
| D06_038 | d→a | abi/efg;G | D05_100[LC] |
| D06_038 | d→h | bhi/efg;G | D05_100[RC] |
| D06_038 | i→h | bdh/efg;G | W1 ef⇒d |
| D06_038 | i→j | bdj/efg;G | W1 ef⇒d |

이 문서는 대표 38개와 그 모든 합법 수 195개를 포함한다.
