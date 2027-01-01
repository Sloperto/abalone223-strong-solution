# 정확한 거리 2 ply의 경우표

[거리 정리와 읽는 방법](../EXACT_DISTANCE.md)을 먼저 적용한다. 아래 대표는 모두 흑 차례다. 선택 수는 W에서 가장 빠른 강제 승리 수, L에서 가장 긴 저항 수다. 도착의 W/L/D는 **그 도착에서 둘 선수**의 관점이다.

## 대표와 선택 수

| 번호 | 흑/회색 | 값 | 최적 수 |
|---|---|---|---|
| D02_001 | abc/def | L | c→g |
| D02_002 | abc/dei | L | b→f |
| D02_003 | abc/efh | L | a→d |
| D02_004 | abc/efi | L | a→d |
| D02_005 | abc/ehi | L | a→d |
| D02_006 | abd/efh | L | ab→bc |
| D02_007 | abd/efi | L | ab→bc |
| D02_008 | abd/efj | L | ab→bc |
| D02_009 | abd/ehi | L | ab→bc |
| D02_010 | abf/ehi | L | a→d |
| D02_011 | abg/efh | L | a→d |
| D02_012 | abg/efi | L | a→d |
| D02_013 | abg/efj | L | a→d |
| D02_014 | abg/ehi | L | a→d |
| D02_015 | abh/efi | L | a→d |
| D02_016 | abh/eij | L | a→d |
| D02_017 | abh/fij | L | a→d |
| D02_018 | abj/efi | L | a→d |
| D02_019 | abj/ehi | L | a→d |
| D02_020 | acd/bef | L | c→g |
| D02_021 | acd/bei | L | c→f |
| D02_022 | acd/efh | L | a→b |
| D02_023 | acd/efi | L | a→b |
| D02_024 | acd/ehi | L | a→b |
| D02_025 | ach/bei | L | a→d |
| D02_026 | ach/efi | L | a→b |
| D02_027 | ach/eij | L | a→b |
| D02_028 | ach/fij | L | a→b |
| D02_029 | aci/bef | L | a→d |
| D02_030 | ade/bcf | L | ae→ei |
| D02_031 | adf/bce | L | d→h |
| D02_032 | adf/bei | L | d→h |
| D02_033 | adf/ehi | L | a→b |
| D02_034 | adg/bce | L | d→h |
| D02_035 | adg/bef | L | d→h |
| D02_036 | adg/bei | L | d→h |
| D02_037 | adg/cef | L | a→b |
| D02_038 | adg/efh | L | a→b |
| D02_039 | adg/efi | L | a→b |
| D02_040 | adg/efj | L | a→b |
| D02_041 | adg/ehi | L | a→b |
| D02_042 | adh/bce | L | h→i |
| D02_043 | adh/bef | L | h→i |
| D02_044 | adh/bei | L | pass |
| D02_045 | adh/cef | L | a→b |
| D02_046 | adh/efg | L | a→b |
| D02_047 | adi/bce | L | d→h |
| D02_048 | adi/bcf | L | a→e |
| D02_049 | adi/bef | L | d→h |
| D02_050 | adi/cef | L | a→b |
| D02_051 | adi/efh | L | a→b |
| D02_052 | adj/bce | L | d→h |
| D02_053 | adj/bcf | L | a→e |
| D02_054 | adj/bef | L | d→h |
| D02_055 | adj/bei | L | d→h |
| D02_056 | adj/efh | L | a→b |
| D02_057 | adj/efi | L | a→b |
| D02_058 | adj/ehi | L | a→b |
| D02_059 | aei/bcd | L | e→f |
| D02_060 | aei/bcf | L | a→d |
| D02_061 | aej/bcf | L | a→d |
| D02_062 | afh/bce | L | a→d |
| D02_063 | afh/bei | L | a→d |
| D02_064 | agh/bce | L | a→d |
| D02_065 | agh/bef | L | a→d |
| D02_066 | agh/bei | L | a→d |
| D02_067 | agi/bcf | L | a→d |
| D02_068 | agi/cef | L | a→b |
| D02_069 | bdg/aef | L | b→c |
| D02_070 | bdg/efh | L | b→a |
| D02_071 | bdg/efi | L | b→a |
| D02_072 | bdi/aef | L | b→c |
| D02_073 | bdi/aeh | L | b→c |
| D02_074 | bdi/cef | L | b→a |
| D02_075 | bdi/cfj | L | b→a |
| D02_076 | bei/cfj | L | b→a |

## 모든 합법 수와 도착의 근거

`D`는 기존 전체 승무패 정리의 무승부, `W1 쌍⇒칸`은 그 자리의 즉시 퇴장이다. `Dnn_kkk[gC]`는 실제 도착에 해당 대칭을 적용하여 다른 거리 문서의 대표를 얻는다는 뜻이다. `pass`는 합법 구슬 이동이 없는 경우의 유일한 강제 패스다.

| 번호 | 수 | 실제 도착 | 도착의 근거 |
|---|---|---|---|
| D02_001 | c→g | abg/def;G | W1 ef⇒g |
| D02_002 | b→f | acf/dei;G | W1 ei⇒a |
| D02_002 | bc→fg | afg/dei;G | W1 ei⇒a |
| D02_002 | c→f | abf/dei;G | W1 ei⇒a |
| D02_002 | c→g | abg/dei;G | W1 ei⇒a |
| D02_003 | a→d | bcd/efh;G | W1 eh⇒b |
| D02_003 | c→g | abg/efh;G | W1 eh⇒b |
| D02_004 | a→d | bcd/efi;G | W1 ef⇒d |
| D02_004 | c→g | abg/efi;G | W1 ei⇒a |
| D02_005 | a→d | bcd/ehi;G | W1 eh⇒b |
| D02_005 | b→f | acf/ehi;G | W1 ei⇒a |
| D02_005 | bc→fg | afg/ehi;G | W1 ei⇒a |
| D02_005 | c→f | abf/ehi;G | W1 eh⇒b |
| D02_005 | c→g | abg/ehi;G | W1 eh⇒b |
| D02_006 | ab→bc | bcd/efh;G | W1 eh⇒b |
| D02_006 | b→c | acd/efh;G | W1 ef⇒d |
| D02_007 | ab→bc | bcd/efi;G | W1 ef⇒d |
| D02_007 | b→c | acd/efi;G | W1 ei⇒a |
| D02_007 | d→h | abh/efi;G | W1 ei⇒a |
| D02_008 | ab→bc | bcd/efj;G | W1 fj⇒b |
| D02_008 | b→c | acd/efj;G | W1 ef⇒d |
| D02_008 | d→h | abh/efj;G | W1 fj⇒b |
| D02_009 | ab→bc | bcd/ehi;G | W1 eh⇒b |
| D02_009 | b→c | acd/ehi;G | W1 ei⇒a |
| D02_009 | b→f | adf/ehi;G | W1 ei⇒a |
| D02_010 | a→d | bdf/ehi;G | W1 eh⇒b |
| D02_010 | ab→bc | bcf/ehi;G | W1 eh⇒b |
| D02_010 | b→c | acf/ehi;G | W1 ei⇒a |
| D02_010 | bf→cg | acg/ehi;G | W1 ei⇒a |
| D02_010 | bf→fj | afj/ehi;G | W1 hi⇒j |
| D02_010 | f→c | abc/ehi;G | W1 eh⇒b |
| D02_010 | f→g | abg/ehi;G | W1 eh⇒b |
| D02_010 | f→j | abj/ehi;G | W1 hi⇒j |
| D02_011 | a→d | bdg/efh;G | W1 eh⇒b |
| D02_011 | ab→bc | bcg/efh;G | W1 eh⇒b |
| D02_011 | b→c | acg/efh;G | W1 ef⇒g |
| D02_011 | g→c | abc/efh;G | W1 eh⇒b |
| D02_011 | g→j | abj/efh;G | W1 eh⇒b |
| D02_012 | a→d | bdg/efi;G | W1 ef⇒d |
| D02_012 | ab→bc | bcg/efi;G | W1 ef⇒g |
| D02_012 | b→c | acg/efi;G | W1 ei⇒a |
| D02_012 | g→c | abc/efi;G | W1 ei⇒a |
| D02_012 | g→j | abj/efi;G | W1 ei⇒a |
| D02_013 | a→d | bdg/efj;G | W1 fj⇒b |
| D02_013 | ab→bc | bcg/efj;G | W1 fj⇒b |
| D02_013 | b→c | acg/efj;G | W1 ef⇒g |
| D02_013 | g→c | abc/efj;G | W1 fj⇒b |
| D02_014 | a→d | bdg/ehi;G | W1 eh⇒b |
| D02_014 | ab→bc | bcg/ehi;G | W1 eh⇒b |
| D02_014 | b→c | acg/ehi;G | W1 ei⇒a |
| D02_014 | b→f | afg/ehi;G | W1 ei⇒a |
| D02_014 | g→c | abc/ehi;G | W1 eh⇒b |
| D02_014 | g→f | abf/ehi;G | W1 eh⇒b |
| D02_014 | g→j | abj/ehi;G | W1 hi⇒j |
| D02_015 | a→d | bdh/efi;G | W1 ef⇒d |
| D02_015 | ab→bc | bch/efi;G | W1 fi⇒c |
| D02_015 | b→c | ach/efi;G | W1 ei⇒a |
| D02_015 | h→d | abd/efi;G | W1 ei⇒a |
| D02_016 | a→d | bdh/eij;G | W1 ij⇒h |
| D02_016 | ab→bc | bch/eij;G | W1 ij⇒h |
| D02_016 | b→c | ach/eij;G | W1 ij⇒h |
| D02_016 | b→f | afh/eij;G | W1 ij⇒h |
| D02_016 | h→d | abd/eij;G | W1 ei⇒a |
| D02_017 | a→d | bdh/fij;G | W1 ij⇒h |
| D02_017 | a→e | beh/fij;G | W1 ij⇒h |
| D02_017 | ab→bc | bch/fij;G | W1 ij⇒h |
| D02_017 | ab→de | deh/fij;G | W1 ij⇒h |
| D02_017 | b→c | ach/fij;G | W1 ij⇒h |
| D02_017 | b→e | aeh/fij;G | W1 ij⇒h |
| D02_017 | h→d | abd/fij;G | W1 fj⇒b |
| D02_017 | h→e | abe/fij;G | W1 fj⇒b |
| D02_018 | a→d | bdj/efi;G | W1 ef⇒d |
| D02_018 | ab→bc | bcj/efi;G | W1 fi⇒c |
| D02_018 | b→c | acj/efi;G | W1 ei⇒a |
| D02_018 | j→g | abg/efi;G | W1 ei⇒a |
| D02_019 | a→d | bdj/ehi;G | W1 hi⇒j |
| D02_019 | ab→bc | bcj/ehi;G | W1 hi⇒j |
| D02_019 | b→c | acj/ehi;G | W1 hi⇒j |
| D02_019 | b→f | afj/ehi;G | W1 hi⇒j |
| D02_019 | j→f | abf/ehi;G | W1 eh⇒b |
| D02_019 | j→g | abg/ehi;G | W1 eh⇒b |
| D02_020 | c→g | adg/bef;G | W1 ef⇒d |
| D02_020 | d→h | ach/bef;G | W1 be⇒h |
| D02_021 | c→f | adf/bei;G | W1 ei⇒a |
| D02_021 | c→g | adg/bei;G | W1 ei⇒a |
| D02_021 | d→h | ach/bei;G | W1 ei⇒a |
| D02_022 | a→b | bcd/efh;G | W1 eh⇒b |
| D02_022 | c→b | abd/efh;G | W1 eh⇒b |
| D02_022 | c→g | adg/efh;G | W1 ef⇒d |
| D02_023 | a→b | bcd/efi;G | W1 ef⇒d |
| D02_023 | c→b | abd/efi;G | W1 ei⇒a |
| D02_023 | c→g | adg/efi;G | W1 ei⇒a |
| D02_023 | d→h | ach/efi;G | W1 ei⇒a |
| D02_024 | a→b | bcd/ehi;G | W1 eh⇒b |
| D02_024 | c→b | abd/ehi;G | W1 eh⇒b |
| D02_024 | c→f | adf/ehi;G | W1 ei⇒a |
| D02_024 | c→g | adg/ehi;G | W1 ei⇒a |
| D02_025 | a→d | cdh/bei;G | W1 be⇒h |
| D02_025 | c→f | afh/bei;G | W1 ei⇒a |
| D02_025 | c→g | agh/bei;G | W1 ei⇒a |
| D02_025 | h→d | acd/bei;G | W1 ei⇒a |
| D02_026 | a→b | bch/efi;G | W1 fi⇒c |
| D02_026 | a→d | cdh/efi;G | W1 ef⇒d |
| D02_026 | c→b | abh/efi;G | W1 ei⇒a |
| D02_026 | c→g | agh/efi;G | W1 ei⇒a |
| D02_026 | h→d | acd/efi;G | W1 ei⇒a |
| D02_027 | a→b | bch/eij;G | W1 ij⇒h |
| D02_027 | a→d | cdh/eij;G | W1 ij⇒h |
| D02_027 | c→b | abh/eij;G | W1 ij⇒h |
| D02_027 | c→f | afh/eij;G | W1 ij⇒h |
| D02_027 | c→g | agh/eij;G | W1 ij⇒h |
| D02_027 | h→d | acd/eij;G | W1 ei⇒a |
| D02_028 | a→b | bch/fij;G | W1 ij⇒h |
| D02_028 | a→d | cdh/fij;G | W1 ij⇒h |
| D02_028 | a→e | ceh/fij;G | W1 ij⇒h |
| D02_028 | c→b | abh/fij;G | W1 ij⇒h |
| D02_028 | c→g | agh/fij;G | W1 ij⇒h |
| D02_028 | h→d | acd/fij;G | W1 fi⇒c |
| D02_028 | h→e | ace/fij;G | W1 fi⇒c |
| D02_029 | a→d | cdi/bef;G | W1 ef⇒d |
| D02_029 | c→g | agi/bef;G | W1 ef⇒g |
| D02_029 | i→h | ach/bef;G | W1 be⇒h |
| D02_029 | i→j | acj/bef;G | W1 bf⇒j |
| D02_030 | ae→ei | dei/bcf;G | W1 cf⇒i |
| D02_030 | d→h | aeh/bcf;G | W1 bc⇒a |
| D02_030 | de→ef | aef/bcg;G | W1 bc⇒a |
| D02_030 | de→hi | ahi/bcf;G | W1 bc⇒a |
| D02_030 | e→h | adh/bcf;G | W1 bc⇒a |
| D02_030 | e→i | adi/bcf;G | W1 bc⇒a |
| D02_031 | d→h | afh/bce;G | W1 bc⇒a |
| D02_031 | f→g | adg/bce;G | W1 bc⇒a |
| D02_031 | f→i | adi/bce;G | W1 bc⇒a |
| D02_031 | f→j | adj/bce;G | W1 bc⇒a |
| D02_032 | d→h | afh/bei;G | W1 ei⇒a |
| D02_032 | f→c | acd/bei;G | W1 ei⇒a |
| D02_032 | f→g | adg/bei;G | W1 ei⇒a |
| D02_032 | f→j | adj/bei;G | W1 ei⇒a |
| D02_033 | a→b | bdf/ehi;G | W1 eh⇒b |
| D02_033 | f→b | abd/ehi;G | W1 eh⇒b |
| D02_033 | f→c | acd/ehi;G | W1 ei⇒a |
| D02_033 | f→g | adg/ehi;G | W1 ei⇒a |
| D02_033 | f→j | adj/ehi;G | W1 hi⇒j |
| D02_034 | d→h | agh/bce;G | W1 bc⇒a |
| D02_034 | g→f | adf/bce;G | W1 bc⇒a |
| D02_034 | g→j | adj/bce;G | W1 bc⇒a |
| D02_035 | d→h | agh/bef;G | W1 be⇒h |
| D02_035 | g→c | acd/bef;G | W1 ef⇒d |
| D02_035 | g→j | adj/bef;G | W1 bf⇒j |
| D02_036 | d→h | agh/bei;G | W1 ei⇒a |
| D02_036 | g→c | acd/bei;G | W1 ei⇒a |
| D02_036 | g→f | adf/bei;G | W1 ei⇒a |
| D02_036 | g→j | adj/bei;G | W1 ei⇒a |
| D02_037 | a→b | bdg/cef;G | W1 ef⇒d |
| D02_037 | d→h | agh/cef;G | W1 ef⇒g |
| D02_037 | g→j | adj/cef;G | W1 ef⇒d |
| D02_038 | a→b | bdg/efh;G | W1 eh⇒b |
| D02_038 | g→c | acd/efh;G | W1 ef⇒d |
| D02_038 | g→j | adj/efh;G | W1 ef⇒d |
| D02_039 | a→b | bdg/efi;G | W1 ef⇒d |
| D02_039 | d→h | agh/efi;G | W1 ei⇒a |
| D02_039 | g→c | acd/efi;G | W1 ei⇒a |
| D02_039 | g→j | adj/efi;G | W1 ei⇒a |
| D02_040 | a→b | bdg/efj;G | W1 fj⇒b |
| D02_040 | d→h | agh/efj;G | W1 ef⇒g |
| D02_040 | g→c | acd/efj;G | W1 ef⇒d |
| D02_041 | a→b | bdg/ehi;G | W1 eh⇒b |
| D02_041 | g→c | acd/ehi;G | W1 ei⇒a |
| D02_041 | g→f | adf/ehi;G | W1 ei⇒a |
| D02_041 | g→j | adj/ehi;G | W1 hi⇒j |
| D02_042 | h→i | adi/bce;G | W1 bc⇒a |
| D02_043 | h→i | adi/bef;G | W1 ef⇒d |
| D02_044 | pass | adh/bei;G | W1 ei⇒a |
| D02_045 | a→b | bdh/cef;G | W1 ef⇒d |
| D02_045 | h→i | adi/cef;G | W1 cf⇒i |
| D02_046 | a→b | bdh/efg;G | W1 ef⇒d |
| D02_046 | h→i | adi/efg;G | W1 ef⇒d |
| D02_047 | d→h | ahi/bce;G | W1 bc⇒a |
| D02_047 | i→f | adf/bce;G | W1 bc⇒a |
| D02_047 | i→h | adh/bce;G | W1 bc⇒a |
| D02_047 | i→j | adj/bce;G | W1 bc⇒a |
| D02_048 | a→e | dei/bcf;G | W1 cf⇒i |
| D02_048 | ad→eh | ehi/bcf;G | W1 cf⇒i |
| D02_048 | d→e | aei/bcf;G | W1 bc⇒a |
| D02_048 | d→h | ahi/bcf;G | W1 bc⇒a |
| D02_048 | i→e | ade/bcf;G | W1 bc⇒a |
| D02_048 | i→h | adh/bcf;G | W1 bc⇒a |
| D02_048 | i→j | adj/bcf;G | W1 bc⇒a |
| D02_049 | d→h | ahi/bef;G | W1 be⇒h |
| D02_049 | i→h | adh/bef;G | W1 be⇒h |
| D02_049 | i→j | adj/bef;G | W1 bf⇒j |
| D02_050 | a→b | bdi/cef;G | W1 cf⇒i |
| D02_050 | d→h | ahi/cef;G | W1 cf⇒i |
| D02_050 | i→h | adh/cef;G | W1 ef⇒d |
| D02_050 | i→j | adj/cef;G | W1 ef⇒d |
| D02_051 | a→b | bdi/efh;G | W1 eh⇒b |
| D02_051 | i→j | adj/efh;G | W1 ef⇒d |
| D02_052 | d→h | ahj/bce;G | W1 bc⇒a |
| D02_052 | j→f | adf/bce;G | W1 bc⇒a |
| D02_052 | j→g | adg/bce;G | W1 bc⇒a |
| D02_052 | j→i | adi/bce;G | W1 bc⇒a |
| D02_053 | a→e | dej/bcf;G | W1 bf⇒j |
| D02_053 | ad→eh | ehj/bcf;G | W1 bf⇒j |
| D02_053 | d→e | aej/bcf;G | W1 bc⇒a |
| D02_053 | d→h | ahj/bcf;G | W1 bc⇒a |
| D02_053 | j→g | adg/bcf;G | W1 bc⇒a |
| D02_053 | j→i | adi/bcf;G | W1 bc⇒a |
| D02_054 | d→h | ahj/bef;G | W1 bf⇒j |
| D02_054 | j→g | adg/bef;G | W1 ef⇒d |
| D02_054 | j→i | adi/bef;G | W1 ef⇒d |
| D02_055 | d→h | ahj/bei;G | W1 ei⇒a |
| D02_055 | j→f | adf/bei;G | W1 ei⇒a |
| D02_055 | j→g | adg/bei;G | W1 ei⇒a |
| D02_056 | a→b | bdj/efh;G | W1 eh⇒b |
| D02_056 | j→g | adg/efh;G | W1 ef⇒d |
| D02_056 | j→i | adi/efh;G | W1 ef⇒d |
| D02_057 | a→b | bdj/efi;G | W1 ef⇒d |
| D02_057 | d→h | ahj/efi;G | W1 ei⇒a |
| D02_057 | j→g | adg/efi;G | W1 ei⇒a |
| D02_058 | a→b | bdj/ehi;G | W1 hi⇒j |
| D02_058 | j→f | adf/ehi;G | W1 ei⇒a |
| D02_058 | j→g | adg/ehi;G | W1 ei⇒a |
| D02_059 | e→f | afi/bcd;G | W1 bc⇒a |
| D02_059 | e→h | ahi/bcd;G | W1 bc⇒a |
| D02_059 | ei→fj | afj/bcd;G | W1 bc⇒a |
| D02_059 | i→f | aef/bcd;G | W1 bc⇒a |
| D02_059 | i→h | aeh/bcd;G | W1 bc⇒a |
| D02_059 | i→j | aej/bcd;G | W1 bc⇒a |
| D02_060 | a→d | dei/bcf;G | W1 cf⇒i |
| D02_060 | ae→dh | dhi/bcf;G | W1 cf⇒i |
| D02_060 | e→d | adi/bcf;G | W1 bc⇒a |
| D02_060 | e→h | ahi/bcf;G | W1 bc⇒a |
| D02_060 | ei→dh | adh/bcf;G | W1 bc⇒a |
| D02_060 | i→h | aeh/bcf;G | W1 bc⇒a |
| D02_060 | i→j | aej/bcf;G | W1 bc⇒a |
| D02_061 | a→d | dej/bcf;G | W1 bf⇒j |
| D02_061 | ae→dh | dhj/bcf;G | W1 bf⇒j |
| D02_061 | ae→ei | eij/bcf;G | W1 bf⇒j |
| D02_061 | e→d | adj/bcf;G | W1 bc⇒a |
| D02_061 | e→h | ahj/bcf;G | W1 bc⇒a |
| D02_061 | e→i | aij/bcf;G | W1 bc⇒a |
| D02_061 | j→g | aeg/bcf;G | W1 bc⇒a |
| D02_061 | j→i | aei/bcf;G | W1 bc⇒a |
| D02_062 | a→d | dfh/bce;G | W1 be⇒h |
| D02_062 | f→g | agh/bce;G | W1 bc⇒a |
| D02_062 | f→i | ahi/bce;G | W1 bc⇒a |
| D02_062 | f→j | ahj/bce;G | W1 bc⇒a |
| D02_062 | h→d | adf/bce;G | W1 bc⇒a |
| D02_062 | h→i | afi/bce;G | W1 bc⇒a |
| D02_063 | a→d | dfh/bei;G | W1 be⇒h |
| D02_063 | f→c | ach/bei;G | W1 ei⇒a |
| D02_063 | f→g | agh/bei;G | W1 ei⇒a |
| D02_063 | f→j | ahj/bei;G | W1 ei⇒a |
| D02_063 | h→d | adf/bei;G | W1 ei⇒a |
| D02_064 | a→d | dgh/bce;G | W1 be⇒h |
| D02_064 | g→f | afh/bce;G | W1 bc⇒a |
| D02_064 | g→j | ahj/bce;G | W1 bc⇒a |
| D02_064 | h→d | adg/bce;G | W1 bc⇒a |
| D02_064 | h→i | agi/bce;G | W1 bc⇒a |
| D02_065 | a→d | dgh/bef;G | W1 be⇒h |
| D02_065 | g→c | ach/bef;G | W1 be⇒h |
| D02_065 | g→j | ahj/bef;G | W1 bf⇒j |
| D02_065 | h→d | adg/bef;G | W1 ef⇒d |
| D02_065 | h→i | agi/bef;G | W1 ef⇒g |
| D02_066 | a→d | dgh/bei;G | W1 be⇒h |
| D02_066 | g→c | ach/bei;G | W1 ei⇒a |
| D02_066 | g→f | afh/bei;G | W1 ei⇒a |
| D02_066 | g→j | ahj/bei;G | W1 ei⇒a |
| D02_066 | h→d | adg/bei;G | W1 ei⇒a |
| D02_067 | a→d | dgi/bcf;G | W1 cf⇒i |
| D02_067 | a→e | egi/bcf;G | W1 cf⇒i |
| D02_067 | g→j | aij/bcf;G | W1 bc⇒a |
| D02_067 | i→e | aeg/bcf;G | W1 bc⇒a |
| D02_067 | i→h | agh/bcf;G | W1 bc⇒a |
| D02_067 | i→j | agj/bcf;G | W1 bc⇒a |
| D02_068 | a→b | bgi/cef;G | W1 cf⇒i |
| D02_068 | a→d | dgi/cef;G | W1 cf⇒i |
| D02_068 | g→j | aij/cef;G | W1 cf⇒i |
| D02_068 | i→h | agh/cef;G | W1 ef⇒g |
| D02_068 | i→j | agj/cef;G | W1 ef⇒g |
| D02_069 | b→c | cdg/aef;G | W1 ef⇒d |
| D02_069 | d→h | bgh/aef;G | W1 ef⇒g |
| D02_069 | g→c | bcd/aef;G | W1 ef⇒d |
| D02_069 | g→j | bdj/aef;G | W1 ef⇒d |
| D02_070 | b→a | adg/efh;G | W1 ef⇒d |
| D02_070 | b→c | cdg/efh;G | W1 ef⇒d |
| D02_070 | d→a | abg/efh;G | W1 eh⇒b |
| D02_070 | g→c | bcd/efh;G | W1 eh⇒b |
| D02_070 | g→j | bdj/efh;G | W1 eh⇒b |
| D02_071 | b→a | adg/efi;G | W1 ei⇒a |
| D02_071 | b→c | cdg/efi;G | W1 ef⇒d |
| D02_071 | d→a | abg/efi;G | W1 ei⇒a |
| D02_071 | d→h | bgh/efi;G | W1 ef⇒g |
| D02_071 | g→c | bcd/efi;G | W1 ef⇒d |
| D02_071 | g→j | bdj/efi;G | W1 ef⇒d |
| D02_072 | b→c | cdi/aef;G | W1 ae⇒i |
| D02_072 | d→h | bhi/aef;G | W1 ae⇒i |
| D02_072 | i→h | bdh/aef;G | W1 ef⇒d |
| D02_072 | i→j | bdj/aef;G | W1 ef⇒d |
| D02_073 | b→c | cdi/aeh;G | W1 ae⇒i |
| D02_073 | b→f | dfi/aeh;G | W1 ae⇒i |
| D02_073 | i→f | bdf/aeh;G | W1 eh⇒b |
| D02_073 | i→j | bdj/aeh;G | W1 eh⇒b |
| D02_074 | b→a | adi/cef;G | W1 cf⇒i |
| D02_074 | d→a | abi/cef;G | W1 cf⇒i |
| D02_074 | d→h | bhi/cef;G | W1 cf⇒i |
| D02_074 | i→h | bdh/cef;G | W1 ef⇒d |
| D02_074 | i→j | bdj/cef;G | W1 ef⇒d |
| D02_075 | b→a | adi/cfj;G | W1 cf⇒i |
| D02_075 | b→e | dei/cfj;G | W1 cf⇒i |
| D02_075 | d→a | abi/cfj;G | W1 fj⇒b |
| D02_075 | d→e | bei/cfj;G | W1 fj⇒b |
| D02_075 | d→h | bhi/cfj;G | W1 fj⇒b |
| D02_075 | i→e | bde/cfj;G | W1 fj⇒b |
| D02_075 | i→h | bdh/cfj;G | W1 fj⇒b |
| D02_076 | b→a | aei/cfj;G | W1 cf⇒i |
| D02_076 | be→ad | adi/cfj;G | W1 cf⇒i |
| D02_076 | be→eh | ehi/cfj;G | W1 cf⇒i |
| D02_076 | e→a | abi/cfj;G | W1 fj⇒b |
| D02_076 | e→d | bdi/cfj;G | W1 fj⇒b |
| D02_076 | e→h | bhi/cfj;G | W1 fj⇒b |
| D02_076 | ei→ae | abe/cfj;G | W1 fj⇒b |
| D02_076 | ei→dh | bdh/cfj;G | W1 fj⇒b |
| D02_076 | i→h | beh/cfj;G | W1 fj⇒b |

이 문서는 대표 76개와 그 모든 합법 수 323개를 포함한다.
