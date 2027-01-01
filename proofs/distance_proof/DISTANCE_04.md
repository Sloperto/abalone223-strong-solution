# 정확한 거리 4 ply의 경우표

[거리 정리와 읽는 방법](../EXACT_DISTANCE.md)을 먼저 적용한다. 아래 대표는 모두 흑 차례다. 선택 수는 W에서 가장 빠른 강제 승리 수, L에서 가장 긴 저항 수다. 도착의 W/L/D는 **그 도착에서 둘 선수**의 관점이다.

## 대표와 선택 수

| 번호 | 흑/회색 | 값 | 최적 수 |
|---|---|---|---|
| D04_001 | abc/dfi | L | c→g |
| D04_002 | abc/eij | L | a→d |
| D04_003 | abd/efg | L | d→h |
| D04_004 | abd/egi | L | ab→bc |
| D04_005 | abd/ehj | L | b→c |
| D04_006 | abd/eij | L | ab→bc |
| D04_007 | abf/dei | L | ab→bc |
| D04_008 | abg/dei | L | ab→bc |
| D04_009 | abg/eij | L | a→d |
| D04_010 | abh/dei | L | ab→bc |
| D04_011 | abh/efj | L | b→c |
| D04_012 | abh/egi | L | a→d |
| D04_013 | abh/fgi | L | a→d |
| D04_014 | abi/efh | L | b→c |
| D04_015 | abi/efj | L | b→c |
| D04_016 | abj/dei | L | ab→bc |
| D04_017 | abj/dhi | L | j→f |
| D04_018 | abj/efh | L | b→c |
| D04_019 | abj/fhi | L | j→g |
| D04_020 | acd/beg | L | c→f |
| D04_021 | acd/beh | L | c→f |
| D04_022 | acd/bej | L | c→f |
| D04_023 | acd/bfi | L | c→g |
| D04_024 | acd/efg | L | d→h |
| D04_025 | acd/efj | L | d→h |
| D04_026 | acd/egi | L | a→b |
| D04_027 | acd/ehj | L | c→f |
| D04_028 | acd/eij | L | a→b |
| D04_029 | acd/fgi | L | c→b |
| D04_030 | acd/fhi | L | c→b |
| D04_031 | acd/fij | L | c→g |
| D04_032 | ach/bde | L | h→i |
| D04_033 | ach/beg | L | h→d |
| D04_034 | ach/bej | L | h→d |
| D04_035 | ach/bfg | L | a→d |
| D04_036 | ach/bfi | L | c→g |
| D04_037 | ach/dei | L | a→b |
| D04_038 | ach/dfi | L | c→b |
| D04_039 | ach/efj | L | h→i |
| D04_040 | ach/egi | L | a→b |
| D04_041 | ach/fgi | L | c→b |
| D04_042 | aci/efh | L | i→j |
| D04_043 | adf/beg | L | f→c |
| D04_044 | adf/beh | L | f→c |
| D04_045 | adf/bej | L | f→c |
| D04_046 | adf/ceh | L | f→g |
| D04_047 | adf/egh | L | f→c |
| D04_048 | adf/ehj | L | f→c |
| D04_049 | adg/beh | L | g→c |
| D04_050 | adg/bej | L | g→c |
| D04_051 | adg/ceh | L | g→f |
| D04_052 | adg/cei | L | a→b |
| D04_053 | adg/ehj | L | g→c |
| D04_054 | adg/eij | L | a→b |
| D04_055 | adh/beg | L | h→i |
| D04_056 | adh/bej | L | h→i |
| D04_057 | adh/ceg | L | a→b |
| D04_058 | adh/cej | L | a→b |
| D04_059 | adi/beg | L | i→f |
| D04_060 | adi/beh | L | i→f |
| D04_061 | adi/bej | L | i→f |
| D04_062 | adi/ceh | L | i→f |
| D04_063 | adi/efg | L | d→h |
| D04_064 | adi/efj | L | d→h |
| D04_065 | adi/ehj | L | i→f |
| D04_066 | adj/beg | L | j→f |
| D04_067 | adj/beh | L | j→f |
| D04_068 | adj/bfg | L | j→i |
| D04_069 | adj/bfh | L | j→g |
| D04_070 | adj/bfi | L | j→g |
| D04_071 | adj/bhi | L | j→f |
| D04_072 | adj/cef | L | d→h |
| D04_073 | adj/ceh | L | j→f |
| D04_074 | adj/efg | L | d→h |
| D04_075 | adj/fhi | L | j→g |
| D04_076 | aej/bfg | L | j→i |
| D04_077 | agh/cef | L | g→j |
| D04_078 | agi/bce | L | a→d |
| D04_079 | agi/efh | L | g→c |
| D04_080 | agi/efj | L | g→c |

## 모든 합법 수와 도착의 근거

`D`는 기존 전체 승무패 정리의 무승부, `W1 쌍⇒칸`은 그 자리의 즉시 퇴장이다. `Dnn_kkk[gC]`는 실제 도착에 해당 대칭을 적용하여 다른 거리 문서의 대표를 얻는다는 뜻이다. `pass`는 합법 구슬 이동이 없는 경우의 유일한 강제 패스다.

| 번호 | 수 | 실제 도착 | 도착의 근거 |
|---|---|---|---|
| D04_001 | a→e | bce/dfi;G | W1 fi⇒c |
| D04_001 | b→e | ace/dfi;G | W1 fi⇒c |
| D04_001 | c→g | abg/dfi;G | D03_136[HC] |
| D04_002 | a→d | bcd/eij;G | D03_014[RC] |
| D04_002 | b→f | acf/eij;G | W1 ei⇒a |
| D04_002 | bc→fg | afg/eij;G | W1 ei⇒a |
| D04_002 | c→f | abf/eij;G | W1 ei⇒a |
| D04_002 | c→g | abg/eij;G | W1 ei⇒a |
| D04_003 | ab→bc | bcd/efg;G | W1 ef⇒d |
| D04_003 | b→c | acd/efg;G | W1 ef⇒d |
| D04_003 | d→h | abh/efg;G | D03_147[LC] |
| D04_004 | ab→bc | bcd/egi;G | D03_136[RC] |
| D04_004 | b→c | acd/egi;G | W1 ei⇒a |
| D04_004 | b→f | adf/egi;G | W1 ei⇒a |
| D04_004 | d→h | abh/egi;G | W1 ei⇒a |
| D04_005 | ab→bc | bcd/ehj;G | W1 eh⇒b |
| D04_005 | b→c | acd/ehj;G | D03_030[HC] |
| D04_005 | b→f | adf/ehj;G | D03_027[HC] |
| D04_006 | ab→bc | bcd/eij;G | D03_014[RC] |
| D04_006 | b→c | acd/eij;G | W1 ei⇒a |
| D04_006 | b→f | adf/eij;G | W1 ei⇒a |
| D04_006 | d→h | abh/eij;G | W1 ij⇒h |
| D04_007 | ab→bc | bcf/dei;G | D03_125[HC] |
| D04_007 | b→c | acf/dei;G | W1 ei⇒a |
| D04_007 | bf→cg | acg/dei;G | W1 ei⇒a |
| D04_007 | bf→fj | afj/dei;G | W1 ei⇒a |
| D04_007 | f→c | abc/dei;G | W1 ei⇒a |
| D04_007 | f→g | abg/dei;G | W1 ei⇒a |
| D04_007 | f→j | abj/dei;G | W1 ei⇒a |
| D04_008 | ab→bc | bcg/dei;G | D03_126[HC] |
| D04_008 | b→c | acg/dei;G | W1 ei⇒a |
| D04_008 | b→f | afg/dei;G | W1 ei⇒a |
| D04_008 | g→c | abc/dei;G | W1 ei⇒a |
| D04_008 | g→f | abf/dei;G | W1 ei⇒a |
| D04_008 | g→j | abj/dei;G | W1 ei⇒a |
| D04_009 | a→d | bdg/eij;G | D03_012[RC] |
| D04_009 | ab→bc | bcg/eij;G | D03_013[RC] |
| D04_009 | b→c | acg/eij;G | W1 ei⇒a |
| D04_009 | b→f | afg/eij;G | W1 ei⇒a |
| D04_009 | g→c | abc/eij;G | W1 ei⇒a |
| D04_009 | g→f | abf/eij;G | W1 ei⇒a |
| D04_010 | ab→bc | bch/dei;G | D03_118[HC] |
| D04_010 | b→c | ach/dei;G | W1 ei⇒a |
| D04_010 | b→f | afh/dei;G | W1 ei⇒a |
| D04_011 | a→d | bdh/efj;G | W1 fj⇒b |
| D04_011 | ab→bc | bch/efj;G | W1 fj⇒b |
| D04_011 | b→c | ach/efj;G | D03_056[RC] |
| D04_011 | h→d | abd/efj;G | W1 fj⇒b |
| D04_011 | h→i | abi/efj;G | W1 fj⇒b |
| D04_012 | a→d | bdh/egi;G | D03_134[RC] |
| D04_012 | ab→bc | bch/egi;G | D03_135[RC] |
| D04_012 | b→c | ach/egi;G | W1 ei⇒a |
| D04_012 | b→f | afh/egi;G | W1 ei⇒a |
| D04_012 | h→d | abd/egi;G | W1 ei⇒a |
| D04_013 | a→d | bdh/fgi;G | D03_122[RC] |
| D04_013 | a→e | beh/fgi;G | D03_120[RC] |
| D04_013 | ab→bc | bch/fgi;G | W1 fi⇒c |
| D04_013 | ab→de | deh/fgi;G | D03_119[RC] |
| D04_013 | b→c | ach/fgi;G | W1 fi⇒c |
| D04_013 | b→e | aeh/fgi;G | D03_121[RC] |
| D04_013 | h→d | abd/fgi;G | D03_126[RC] |
| D04_013 | h→e | abe/fgi;G | D03_125[RC] |
| D04_014 | a→d | bdi/efh;G | W1 eh⇒b |
| D04_014 | ab→bc | bci/efh;G | W1 eh⇒b |
| D04_014 | b→c | aci/efh;G | D03_055[HC] |
| D04_014 | i→j | abj/efh;G | W1 eh⇒b |
| D04_015 | a→d | bdi/efj;G | W1 fj⇒b |
| D04_015 | ab→bc | bci/efj;G | W1 fj⇒b |
| D04_015 | b→c | aci/efj;G | D03_055[RC] |
| D04_015 | i→h | abh/efj;G | W1 fj⇒b |
| D04_016 | ab→bc | bcj/dei;G | D03_124[HC] |
| D04_016 | b→c | acj/dei;G | W1 ei⇒a |
| D04_016 | b→f | afj/dei;G | W1 ei⇒a |
| D04_016 | j→f | abf/dei;G | W1 ei⇒a |
| D04_016 | j→g | abg/dei;G | W1 ei⇒a |
| D04_017 | a→e | bej/dhi;G | W1 hi⇒j |
| D04_017 | ab→bc | bcj/dhi;G | W1 hi⇒j |
| D04_017 | ab→ef | efj/dhi;G | W1 hi⇒j |
| D04_017 | b→c | acj/dhi;G | W1 hi⇒j |
| D04_017 | b→e | aej/dhi;G | W1 hi⇒j |
| D04_017 | b→f | afj/dhi;G | W1 hi⇒j |
| D04_017 | j→f | abf/dhi;G | D03_007[HC] |
| D04_017 | j→g | abg/dhi;G | D03_008[HC] |
| D04_018 | a→d | bdj/efh;G | W1 eh⇒b |
| D04_018 | ab→bc | bcj/efh;G | W1 eh⇒b |
| D04_018 | b→c | acj/efh;G | D03_056[HC] |
| D04_018 | j→g | abg/efh;G | W1 eh⇒b |
| D04_018 | j→i | abi/efh;G | W1 eh⇒b |
| D04_019 | a→d | bdj/fhi;G | W1 hi⇒j |
| D04_019 | a→e | bej/fhi;G | W1 hi⇒j |
| D04_019 | ab→bc | bcj/fhi;G | W1 hi⇒j |
| D04_019 | ab→de | dej/fhi;G | W1 hi⇒j |
| D04_019 | b→c | acj/fhi;G | W1 hi⇒j |
| D04_019 | b→e | aej/fhi;G | W1 hi⇒j |
| D04_019 | j→g | abg/fhi;G | D03_014[HC] |
| D04_020 | c→f | adf/beg;G | D03_132[LC] |
| D04_020 | d→h | ach/beg;G | W1 be⇒h |
| D04_021 | c→f | adf/beh;G | D03_069[HC] |
| D04_021 | c→g | adg/beh;G | D03_070[HC] |
| D04_022 | c→f | adf/bej;G | D03_111[RC] |
| D04_022 | c→g | adg/bej;G | D03_109[RC] |
| D04_022 | d→h | ach/bej;G | W1 be⇒h |
| D04_023 | a→e | cde/bfi;G | W1 fi⇒c |
| D04_023 | ad→eh | ceh/bfi;G | W1 fi⇒c |
| D04_023 | c→g | adg/bfi;G | D03_141[LC] |
| D04_023 | d→e | ace/bfi;G | W1 fi⇒c |
| D04_023 | d→h | ach/bfi;G | W1 fi⇒c |
| D04_024 | a→b | bcd/efg;G | W1 ef⇒d |
| D04_024 | c→b | abd/efg;G | W1 ef⇒d |
| D04_024 | d→h | ach/efg;G | D03_146[LC] |
| D04_025 | a→b | bcd/efj;G | W1 fj⇒b |
| D04_025 | c→b | abd/efj;G | W1 fj⇒b |
| D04_025 | c→g | adg/efj;G | W1 ef⇒d |
| D04_025 | d→h | ach/efj;G | D03_056[RC] |
| D04_026 | a→b | bcd/egi;G | D03_136[RC] |
| D04_026 | c→b | abd/egi;G | W1 ei⇒a |
| D04_026 | c→f | adf/egi;G | W1 ei⇒a |
| D04_026 | d→h | ach/egi;G | W1 ei⇒a |
| D04_027 | a→b | bcd/ehj;G | W1 eh⇒b |
| D04_027 | c→b | abd/ehj;G | W1 eh⇒b |
| D04_027 | c→f | adf/ehj;G | D03_027[HC] |
| D04_027 | c→g | adg/ehj;G | D03_028[HC] |
| D04_028 | a→b | bcd/eij;G | D03_014[RC] |
| D04_028 | c→b | abd/eij;G | W1 ei⇒a |
| D04_028 | c→f | adf/eij;G | W1 ei⇒a |
| D04_028 | c→g | adg/eij;G | W1 ei⇒a |
| D04_028 | d→h | ach/eij;G | W1 ij⇒h |
| D04_029 | a→b | bcd/fgi;G | W1 fi⇒c |
| D04_029 | a→e | cde/fgi;G | W1 fi⇒c |
| D04_029 | ad→be | bce/fgi;G | W1 fi⇒c |
| D04_029 | ad→eh | ceh/fgi;G | W1 fi⇒c |
| D04_029 | c→b | abd/fgi;G | D03_126[RC] |
| D04_029 | d→e | ace/fgi;G | W1 fi⇒c |
| D04_029 | d→h | ach/fgi;G | W1 fi⇒c |
| D04_030 | a→b | bcd/fhi;G | W1 fi⇒c |
| D04_030 | a→e | cde/fhi;G | W1 fi⇒c |
| D04_030 | ad→be | bce/fhi;G | W1 fi⇒c |
| D04_030 | c→b | abd/fhi;G | D03_013[HC] |
| D04_030 | c→g | adg/fhi;G | D03_011[HC] |
| D04_030 | d→e | ace/fhi;G | W1 fi⇒c |
| D04_031 | a→b | bcd/fij;G | W1 fi⇒c |
| D04_031 | a→e | cde/fij;G | W1 fi⇒c |
| D04_031 | ad→be | bce/fij;G | W1 fi⇒c |
| D04_031 | ad→eh | ceh/fij;G | W1 ij⇒h |
| D04_031 | c→b | abd/fij;G | W1 fj⇒b |
| D04_031 | c→g | adg/fij;G | D03_010[RC] |
| D04_031 | d→e | ace/fij;G | W1 fi⇒c |
| D04_031 | d→h | ach/fij;G | W1 ij⇒h |
| D04_032 | c→f | afh/bde;G | W1 be⇒h |
| D04_032 | c→g | agh/bde;G | W1 be⇒h |
| D04_032 | h→i | aci/bde;G | D03_115[IC] |
| D04_033 | a→d | cdh/beg;G | W1 be⇒h |
| D04_033 | c→f | afh/beg;G | W1 be⇒h |
| D04_033 | h→d | acd/beg;G | D03_127[LC] |
| D04_033 | h→i | aci/beg;G | D03_128[LC] |
| D04_034 | a→d | cdh/bej;G | W1 be⇒h |
| D04_034 | c→f | afh/bej;G | W1 be⇒h |
| D04_034 | c→g | agh/bej;G | W1 be⇒h |
| D04_034 | h→d | acd/bej;G | D03_112[RC] |
| D04_034 | h→i | aci/bej;G | D03_107[RC] |
| D04_035 | a→d | cdh/bfg;G | D03_117[LC] |
| D04_035 | a→e | ceh/bfg;G | D03_116[LC] |
| D04_035 | h→d | acd/bfg;G | D03_114[LC] |
| D04_035 | h→e | ace/bfg;G | D03_113[LC] |
| D04_035 | h→i | aci/bfg;G | D03_115[LC] |
| D04_036 | a→d | cdh/bfi;G | W1 fi⇒c |
| D04_036 | a→e | ceh/bfi;G | W1 fi⇒c |
| D04_036 | c→g | agh/bfi;G | D03_142[LC] |
| D04_036 | h→d | acd/bfi;G | W1 fi⇒c |
| D04_036 | h→e | ace/bfi;G | W1 fi⇒c |
| D04_037 | a→b | bch/dei;G | D03_118[HC] |
| D04_037 | c→b | abh/dei;G | W1 ei⇒a |
| D04_037 | c→f | afh/dei;G | W1 ei⇒a |
| D04_037 | c→g | agh/dei;G | W1 ei⇒a |
| D04_038 | a→b | bch/dfi;G | W1 fi⇒c |
| D04_038 | a→e | ceh/dfi;G | W1 fi⇒c |
| D04_038 | c→b | abh/dfi;G | D03_131[HC] |
| D04_038 | c→g | agh/dfi;G | D03_130[HC] |
| D04_038 | h→e | ace/dfi;G | W1 fi⇒c |
| D04_039 | a→b | bch/efj;G | W1 fj⇒b |
| D04_039 | a→d | cdh/efj;G | W1 ef⇒d |
| D04_039 | c→b | abh/efj;G | W1 fj⇒b |
| D04_039 | c→g | agh/efj;G | W1 ef⇒g |
| D04_039 | h→d | acd/efj;G | W1 ef⇒d |
| D04_039 | h→i | aci/efj;G | D03_055[RC] |
| D04_040 | a→b | bch/egi;G | D03_135[RC] |
| D04_040 | a→d | cdh/egi;G | D03_133[RC] |
| D04_040 | c→b | abh/egi;G | W1 ei⇒a |
| D04_040 | c→f | afh/egi;G | W1 ei⇒a |
| D04_040 | h→d | acd/egi;G | W1 ei⇒a |
| D04_041 | a→b | bch/fgi;G | W1 fi⇒c |
| D04_041 | a→d | cdh/fgi;G | W1 fi⇒c |
| D04_041 | a→e | ceh/fgi;G | W1 fi⇒c |
| D04_041 | c→b | abh/fgi;G | D03_124[RC] |
| D04_041 | h→d | acd/fgi;G | W1 fi⇒c |
| D04_041 | h→e | ace/fgi;G | W1 fi⇒c |
| D04_042 | a→b | bci/efh;G | W1 eh⇒b |
| D04_042 | a→d | cdi/efh;G | W1 ef⇒d |
| D04_042 | c→b | abi/efh;G | W1 eh⇒b |
| D04_042 | c→g | agi/efh;G | W1 ef⇒g |
| D04_042 | i→j | acj/efh;G | D03_056[HC] |
| D04_043 | d→h | afh/beg;G | W1 be⇒h |
| D04_043 | f→c | acd/beg;G | D03_127[LC] |
| D04_043 | f→i | adi/beg;G | D03_134[LC] |
| D04_043 | f→j | adj/beg;G | D03_133[LC] |
| D04_044 | f→c | acd/beh;G | D03_072[HC] |
| D04_044 | f→g | adg/beh;G | D03_070[HC] |
| D04_044 | f→i | adi/beh;G | D03_062[HC] |
| D04_044 | f→j | adj/beh;G | D03_064[HC] |
| D04_045 | d→h | afh/bej;G | W1 be⇒h |
| D04_045 | f→c | acd/bej;G | D03_112[RC] |
| D04_045 | f→g | adg/bej;G | D03_109[RC] |
| D04_045 | f→i | adi/bej;G | D03_106[RC] |
| D04_046 | a→b | bdf/ceh;G | W1 eh⇒b |
| D04_046 | f→b | abd/ceh;G | W1 eh⇒b |
| D04_046 | f→g | adg/ceh;G | D03_079[HC] |
| D04_046 | f→i | adi/ceh;G | D03_075[HC] |
| D04_046 | f→j | adj/ceh;G | D03_077[HC] |
| D04_047 | a→b | bdf/egh;G | W1 eh⇒b |
| D04_047 | f→b | abd/egh;G | W1 eh⇒b |
| D04_047 | f→c | acd/egh;G | D03_059[HC] |
| D04_047 | f→i | adi/egh;G | D03_057[HC] |
| D04_047 | f→j | adj/egh;G | D03_058[HC] |
| D04_048 | a→b | bdf/ehj;G | W1 eh⇒b |
| D04_048 | f→b | abd/ehj;G | W1 eh⇒b |
| D04_048 | f→c | acd/ehj;G | D03_030[HC] |
| D04_048 | f→g | adg/ehj;G | D03_028[HC] |
| D04_048 | f→i | adi/ehj;G | D03_026[HC] |
| D04_049 | g→c | acd/beh;G | D03_072[HC] |
| D04_049 | g→f | adf/beh;G | D03_069[HC] |
| D04_049 | g→j | adj/beh;G | D03_064[HC] |
| D04_050 | d→h | agh/bej;G | W1 be⇒h |
| D04_050 | g→c | acd/bej;G | D03_112[RC] |
| D04_050 | g→f | adf/bej;G | D03_111[RC] |
| D04_051 | a→b | bdg/ceh;G | W1 eh⇒b |
| D04_051 | g→f | adf/ceh;G | D03_078[HC] |
| D04_051 | g→j | adj/ceh;G | D03_077[HC] |
| D04_052 | a→b | bdg/cei;G | D03_104[LC] |
| D04_052 | d→h | agh/cei;G | W1 ei⇒a |
| D04_052 | g→f | adf/cei;G | W1 ei⇒a |
| D04_052 | g→j | adj/cei;G | W1 ei⇒a |
| D04_053 | a→b | bdg/ehj;G | W1 eh⇒b |
| D04_053 | g→c | acd/ehj;G | D03_030[HC] |
| D04_053 | g→f | adf/ehj;G | D03_027[HC] |
| D04_054 | a→b | bdg/eij;G | D03_012[RC] |
| D04_054 | d→h | agh/eij;G | W1 ij⇒h |
| D04_054 | g→c | acd/eij;G | W1 ei⇒a |
| D04_054 | g→f | adf/eij;G | W1 ei⇒a |
| D04_055 | h→i | adi/beg;G | D03_134[LC] |
| D04_056 | h→i | adi/bej;G | D03_106[RC] |
| D04_057 | a→b | bdh/ceg;G | D03_036[LC] |
| D04_057 | h→i | adi/ceg;G | D03_038[LC] |
| D04_058 | a→b | bdh/cej;G | D03_101[LC] |
| D04_058 | h→i | adi/cej;G | D03_101[RC] |
| D04_059 | d→h | ahi/beg;G | W1 be⇒h |
| D04_059 | i→f | adf/beg;G | D03_132[LC] |
| D04_059 | i→h | adh/beg;G | W1 be⇒h |
| D04_059 | i→j | adj/beg;G | D03_133[LC] |
| D04_060 | i→f | adf/beh;G | D03_069[HC] |
| D04_060 | i→j | adj/beh;G | D03_064[HC] |
| D04_061 | d→h | ahi/bej;G | W1 be⇒h |
| D04_061 | i→f | adf/bej;G | D03_111[RC] |
| D04_061 | i→h | adh/bej;G | W1 be⇒h |
| D04_062 | a→b | bdi/ceh;G | W1 eh⇒b |
| D04_062 | i→f | adf/ceh;G | D03_078[HC] |
| D04_062 | i→j | adj/ceh;G | D03_077[HC] |
| D04_063 | a→b | bdi/efg;G | W1 ef⇒d |
| D04_063 | d→h | ahi/efg;G | D03_147[RC] |
| D04_063 | i→h | adh/efg;G | W1 ef⇒d |
| D04_063 | i→j | adj/efg;G | W1 ef⇒d |
| D04_064 | a→b | bdi/efj;G | W1 fj⇒b |
| D04_064 | d→h | ahi/efj;G | D03_054[RC] |
| D04_064 | i→h | adh/efj;G | W1 ef⇒d |
| D04_065 | a→b | bdi/ehj;G | W1 eh⇒b |
| D04_065 | i→f | adf/ehj;G | D03_027[HC] |
| D04_066 | d→h | ahj/beg;G | W1 be⇒h |
| D04_066 | j→f | adf/beg;G | D03_132[LC] |
| D04_066 | j→i | adi/beg;G | D03_134[LC] |
| D04_067 | j→f | adf/beh;G | D03_069[HC] |
| D04_067 | j→g | adg/beh;G | D03_070[HC] |
| D04_067 | j→i | adi/beh;G | D03_062[HC] |
| D04_068 | a→e | dej/bfg;G | W1 bf⇒j |
| D04_068 | ad→eh | ehj/bfg;G | W1 bf⇒j |
| D04_068 | d→e | aej/bfg;G | W1 bf⇒j |
| D04_068 | d→h | ahj/bfg;G | W1 bf⇒j |
| D04_068 | j→i | adi/bfg;G | D03_122[LC] |
| D04_069 | a→e | dej/bfh;G | W1 bf⇒j |
| D04_069 | d→e | aej/bfh;G | W1 bf⇒j |
| D04_069 | j→g | adg/bfh;G | D03_108[HC] |
| D04_069 | j→i | adi/bfh;G | D03_105[HC] |
| D04_070 | a→e | dej/bfi;G | W1 bf⇒j |
| D04_070 | ad→eh | ehj/bfi;G | W1 bf⇒j |
| D04_070 | d→e | aej/bfi;G | W1 bf⇒j |
| D04_070 | d→h | ahj/bfi;G | W1 bf⇒j |
| D04_070 | j→g | adg/bfi;G | D03_141[LC] |
| D04_071 | a→e | dej/bhi;G | W1 hi⇒j |
| D04_071 | d→e | aej/bhi;G | W1 hi⇒j |
| D04_071 | j→f | adf/bhi;G | D03_018[HC] |
| D04_071 | j→g | adg/bhi;G | D03_019[HC] |
| D04_072 | a→b | bdj/cef;G | W1 ef⇒d |
| D04_072 | d→h | ahj/cef;G | D03_056[LC] |
| D04_072 | j→g | adg/cef;G | W1 ef⇒d |
| D04_072 | j→i | adi/cef;G | W1 cf⇒i |
| D04_073 | a→b | bdj/ceh;G | W1 eh⇒b |
| D04_073 | j→f | adf/ceh;G | D03_078[HC] |
| D04_073 | j→g | adg/ceh;G | D03_079[HC] |
| D04_073 | j→i | adi/ceh;G | D03_075[HC] |
| D04_074 | a→b | bdj/efg;G | W1 ef⇒d |
| D04_074 | d→h | ahj/efg;G | D03_146[RC] |
| D04_074 | j→i | adi/efg;G | W1 ef⇒d |
| D04_075 | a→b | bdj/fhi;G | W1 hi⇒j |
| D04_075 | a→e | dej/fhi;G | W1 hi⇒j |
| D04_075 | ad→be | bej/fhi;G | W1 hi⇒j |
| D04_075 | d→e | aej/fhi;G | W1 hi⇒j |
| D04_075 | j→g | adg/fhi;G | D03_011[HC] |
| D04_076 | a→d | dej/bfg;G | W1 bf⇒j |
| D04_076 | ae→dh | dhj/bfg;G | W1 bf⇒j |
| D04_076 | ae→ei | eij/bfg;G | W1 bf⇒j |
| D04_076 | e→d | adj/bfg;G | W1 bf⇒j |
| D04_076 | e→h | ahj/bfg;G | W1 bf⇒j |
| D04_076 | e→i | aij/bfg;G | W1 bf⇒j |
| D04_076 | j→i | aei/bfg;G | D03_120[LC] |
| D04_077 | a→b | bgh/cef;G | W1 ef⇒g |
| D04_077 | a→d | dgh/cef;G | W1 ef⇒d |
| D04_077 | g→j | ahj/cef;G | D03_056[LC] |
| D04_077 | h→d | adg/cef;G | W1 ef⇒d |
| D04_077 | h→i | agi/cef;G | W1 cf⇒i |
| D04_078 | a→d | dgi/bce;G | D03_012[LC] |
| D04_078 | g→f | afi/bce;G | W1 bc⇒a |
| D04_078 | g→j | aij/bce;G | W1 bc⇒a |
| D04_078 | i→f | afg/bce;G | W1 bc⇒a |
| D04_078 | i→h | agh/bce;G | W1 bc⇒a |
| D04_078 | i→j | agj/bce;G | W1 bc⇒a |
| D04_079 | a→b | bgi/efh;G | W1 eh⇒b |
| D04_079 | a→d | dgi/efh;G | W1 ef⇒d |
| D04_079 | g→c | aci/efh;G | D03_055[HC] |
| D04_079 | g→j | aij/efh;G | D03_053[HC] |
| D04_079 | i→j | agj/efh;G | W1 ef⇒g |
| D04_080 | a→b | bgi/efj;G | W1 fj⇒b |
| D04_080 | a→d | dgi/efj;G | W1 ef⇒d |
| D04_080 | g→c | aci/efj;G | D03_055[RC] |
| D04_080 | i→h | agh/efj;G | W1 ef⇒g |

이 문서는 대표 80개와 그 모든 합법 수 342개를 포함한다.
