# 정확한 거리 7 ply의 경우표

[거리 정리와 읽는 방법](../EXACT_DISTANCE.md)을 먼저 적용한다. 아래 대표는 모두 흑 차례다. 선택 수는 W에서 가장 빠른 강제 승리 수, L에서 가장 긴 저항 수다. 도착의 W/L/D는 **그 도착에서 둘 선수**의 관점이다.

## 대표와 선택 수

| 번호 | 흑/회색 | 값 | 최적 수 |
|---|---|---|---|
| D07_001 | abd/fij | W | b→e |
| D07_002 | acd/bfh | W | a→e |
| D07_003 | acd/bhi | W | a→e |
| D07_004 | acd/bhj | W | a→e |
| D07_005 | ace/bfh | W | a→d |
| D07_006 | ach/bgj | W | c→f |
| D07_007 | ach/dgj | W | c→f |
| D07_008 | adf/bch | W | a→e |
| D07_009 | adh/bcf | W | a→e |
| D07_010 | adh/bfj | W | a→e |
| D07_011 | adh/bgj | W | d→e |
| D07_012 | adh/cfj | W | d→e |
| D07_013 | adi/bhj | W | i→e |
| D07_014 | adj/cgi | W | j→f |
| D07_015 | aeh/cdj | W | ae→bf |
| D07_016 | aei/cfj | W | i→h |
| D07_017 | afg/bcd | W | a→e |
| D07_018 | afg/bch | W | a→e |
| D07_019 | afg/bci | W | a→e |
| D07_020 | agi/bej | W | i→f |
| D07_021 | agi/bhj | W | i→f |
| D07_022 | agi/cdj | W | g→f |
| D07_023 | bde/afi | W | de→ef |
| D07_024 | bde/agi | W | de→ef |
| D07_025 | bdf/agi | W | d→e |
| D07_026 | def/aij | W | def→efg |
| D07_027 | deg/abh | W | de→ef |
| D07_028 | deg/abi | W | g→f |
| D07_029 | deg/abj | W | de→ef |
| D07_030 | deg/ach | W | de→ef |
| D07_031 | deg/aci | W | de→ef |
| D07_032 | deg/acj | W | g→f |
| D07_033 | deg/afi | W | g→j |
| D07_034 | deg/aij | W | de→ef |
| D07_035 | deg/bci | W | de→ef |
| D07_036 | deg/bcj | W | g→f |

## 모든 합법 수와 도착의 근거

`D`는 기존 전체 승무패 정리의 무승부, `W1 쌍⇒칸`은 그 자리의 즉시 퇴장이다. `Dnn_kkk[gC]`는 실제 도착에 해당 대칭을 적용하여 다른 거리 문서의 대표를 얻는다는 뜻이다. `pass`는 합법 구슬 이동이 없는 경우의 유일한 강제 패스다.

| 번호 | 수 | 실제 도착 | 도착의 근거 |
|---|---|---|---|
| D07_001 | a→e | bde/fij;G | W1 fj⇒b |
| D07_001 | ab→bc | bcd/fij;G | W1 fi⇒c |
| D07_001 | ad→eh | beh/fij;G | W1 ij⇒h |
| D07_001 | b→c | acd/fij;G | W1 fi⇒c |
| D07_001 | b→e | ade/fij;G | D06_002[RC] |
| D07_001 | d→e | abe/fij;G | W1 fj⇒b |
| D07_001 | d→h | abh/fij;G | W1 ij⇒h |
| D07_002 | a→e | cde/bfh;G | D06_033[HC] |
| D07_002 | c→g | adg/bfh;G | D03_108[HC] |
| D07_002 | d→e | ace/bfh;G | D |
| D07_003 | a→e | cde/bhi;G | D06_009[HC] |
| D07_003 | c→f | adf/bhi;G | D03_018[HC] |
| D07_003 | c→g | adg/bhi;G | D03_019[HC] |
| D07_003 | d→e | ace/bhi;G | D08_004[HC] |
| D07_004 | a→e | cde/bhj;G | D06_020[HC] |
| D07_004 | c→f | adf/bhj;G | D05_018[HC] |
| D07_004 | c→g | adg/bhj;G | D05_019[HC] |
| D07_004 | d→e | ace/bhj;G | D |
| D07_005 | a→d | cde/bfh;G | D06_033[HC] |
| D07_005 | ae→ei | cei/bfh;G | D |
| D07_005 | c→g | aeg/bfh;G | D |
| D07_005 | e→d | acd/bfh;G | D03_110[HC] |
| D07_005 | e→i | aci/bfh;G | D03_107[HC] |
| D07_006 | a→d | cdh/bgj;G | D05_041[RC] |
| D07_006 | a→e | ceh/bgj;G | D |
| D07_006 | c→f | afh/bgj;G | D06_023[RC] |
| D07_006 | h→d | acd/bgj;G | D05_044[RC] |
| D07_006 | h→e | ace/bgj;G | D11_002[RC] |
| D07_006 | h→i | aci/bgj;G | D07_013[RC] |
| D07_007 | a→b | bch/dgj;G | D09_003[RC] |
| D07_007 | a→e | ceh/dgj;G | D |
| D07_007 | c→b | abh/dgj;G | D |
| D07_007 | c→f | afh/dgj;G | D06_021[RC] |
| D07_007 | h→e | ace/dgj;G | D |
| D07_007 | h→i | aci/dgj;G | D |
| D07_008 | a→e | def/bch;G | D06_012[LC] |
| D07_008 | d→e | aef/bch;G | W1 bc⇒a |
| D07_008 | f→e | ade/bch;G | W1 bc⇒a |
| D07_008 | f→g | adg/bch;G | W1 bc⇒a |
| D07_008 | f→i | adi/bch;G | W1 bc⇒a |
| D07_008 | f→j | adj/bch;G | W1 bc⇒a |
| D07_009 | a→e | deh/bcf;G | D06_002[LC] |
| D07_009 | d→e | aeh/bcf;G | W1 bc⇒a |
| D07_009 | dh→ei | aei/bcf;G | W1 bc⇒a |
| D07_009 | h→e | ade/bcf;G | W1 bc⇒a |
| D07_009 | h→i | adi/bcf;G | W1 bc⇒a |
| D07_010 | a→e | deh/bfj;G | D06_032[RC] |
| D07_010 | d→e | aeh/bfj;G | D07_016[RC] |
| D07_010 | dh→ei | aei/bfj;G | D |
| D07_010 | h→e | ade/bfj;G | D |
| D07_010 | h→i | adi/bfj;G | D05_056[RC] |
| D07_011 | a→e | deh/bgj;G | D |
| D07_011 | d→e | aeh/bgj;G | D06_024[RC] |
| D07_011 | dh→ei | aei/bgj;G | D03_050[RC] |
| D07_011 | h→e | ade/bgj;G | D03_052[RC] |
| D07_011 | h→i | adi/bgj;G | D03_051[RC] |
| D07_012 | a→b | bdh/cfj;G | W1 fj⇒b |
| D07_012 | a→e | deh/cfj;G | D03_060[RC] |
| D07_012 | ad→be | beh/cfj;G | W1 fj⇒b |
| D07_012 | d→e | aeh/cfj;G | D06_031[LC] |
| D07_012 | dh→ei | aei/cfj;G | W1 cf⇒i |
| D07_012 | h→e | ade/cfj;G | D03_060[LC] |
| D07_012 | h→i | adi/cfj;G | W1 cf⇒i |
| D07_013 | a→e | dei/bhj;G | D08_007[HC] |
| D07_013 | d→e | aei/bhj;G | D |
| D07_013 | i→e | ade/bhj;G | D06_019[HC] |
| D07_013 | i→f | adf/bhj;G | D05_018[HC] |
| D07_014 | a→b | bdj/cgi;G | D |
| D07_014 | a→e | dej/cgi;G | D09_005[LC] |
| D07_014 | ad→be | bej/cgi;G | D09_004[LC] |
| D07_014 | ad→eh | ehj/cgi;G | D11_002[LC] |
| D07_014 | d→e | aej/cgi;G | D |
| D07_014 | d→h | ahj/cgi;G | D05_043[LC] |
| D07_014 | j→f | adf/cgi;G | D06_022[LC] |
| D07_015 | a→b | beh/cdj;G | D |
| D07_015 | ae→bf | bfh/cdj;G | D06_034[LC] |
| D07_015 | ae→ei | ehi/cdj;G | D |
| D07_015 | e→b | abh/cdj;G | D |
| D07_015 | e→f | afh/cdj;G | D |
| D07_015 | e→i | ahi/cdj;G | D |
| D07_015 | eh→be | abe/cdj;G | D |
| D07_015 | eh→fi | afi/cdj;G | D06_034[RC] |
| D07_015 | h→i | aei/cdj;G | D |
| D07_016 | a→b | bei/cfj;G | W1 fj⇒b |
| D07_016 | a→d | dei/cfj;G | W1 cf⇒i |
| D07_016 | ae→dh | dhi/cfj;G | W1 cf⇒i |
| D07_016 | e→b | abi/cfj;G | W1 fj⇒b |
| D07_016 | e→d | adi/cfj;G | W1 cf⇒i |
| D07_016 | e→h | ahi/cfj;G | W1 cf⇒i |
| D07_016 | ei→dh | adh/cfj;G | D05_052[LC] |
| D07_016 | i→h | aeh/cfj;G | D06_031[LC] |
| D07_017 | a→e | efg/bcd;G | D06_004[LC] |
| D07_017 | f→e | aeg/bcd;G | W1 bc⇒a |
| D07_017 | f→i | agi/bcd;G | W1 bc⇒a |
| D07_017 | f→j | agj/bcd;G | W1 bc⇒a |
| D07_017 | fg→ef | aef/bcd;G | W1 bc⇒a |
| D07_017 | fg→ij | aij/bcd;G | W1 bc⇒a |
| D07_017 | g→j | afj/bcd;G | W1 bc⇒a |
| D07_018 | a→d | dfg/bch;G | D |
| D07_018 | a→e | efg/bch;G | D06_010[LC] |
| D07_018 | f→e | aeg/bch;G | W1 bc⇒a |
| D07_018 | f→i | agi/bch;G | W1 bc⇒a |
| D07_018 | f→j | agj/bch;G | W1 bc⇒a |
| D07_018 | fg→ef | aef/bch;G | W1 bc⇒a |
| D07_018 | fg→ij | aij/bch;G | W1 bc⇒a |
| D07_018 | g→j | afj/bch;G | W1 bc⇒a |
| D07_019 | a→d | dfg/bci;G | D |
| D07_019 | a→e | efg/bci;G | D06_007[LC] |
| D07_019 | f→e | aeg/bci;G | W1 bc⇒a |
| D07_019 | f→j | agj/bci;G | W1 bc⇒a |
| D07_019 | fg→ef | aef/bci;G | W1 bc⇒a |
| D07_019 | g→j | afj/bci;G | W1 bc⇒a |
| D07_020 | a→d | dgi/bej;G | D03_104[RC] |
| D07_020 | g→c | aci/bej;G | D03_107[RC] |
| D07_020 | g→f | afi/bej;G | D |
| D07_020 | i→f | afg/bej;G | D06_033[RC] |
| D07_020 | i→h | agh/bej;G | W1 be⇒h |
| D07_021 | a→d | dgi/bhj;G | D |
| D07_021 | a→e | egi/bhj;G | D |
| D07_021 | g→c | aci/bhj;G | D |
| D07_021 | g→f | afi/bhj;G | D |
| D07_021 | i→e | aeg/bhj;G | D |
| D07_021 | i→f | afg/bhj;G | D06_020[RC] |
| D07_022 | a→b | bgi/cdj;G | D |
| D07_022 | a→e | egi/cdj;G | D |
| D07_022 | g→f | afi/cdj;G | D06_034[RC] |
| D07_022 | i→e | aeg/cdj;G | D |
| D07_022 | i→f | afg/cdj;G | D06_035[LC] |
| D07_022 | i→h | agh/cdj;G | D |
| D07_023 | b→c | cde/afi;G | W1 fi⇒c |
| D07_023 | be→eh | deh/afi;G | D |
| D07_023 | d→h | beh/afi;G | D |
| D07_023 | de→ef | bef/agi;G | D06_037[IC] |
| D07_023 | e→h | bdh/afi;G | D03_105[IC] |
| D07_024 | b→c | cde/agi;G | D10_009[IC] |
| D07_024 | b→f | def/agi;G | D08_014[IC] |
| D07_024 | be→cf | cdf/agi;G | D |
| D07_024 | be→eh | deh/agi;G | D |
| D07_024 | d→h | beh/agi;G | D |
| D07_024 | de→ef | bef/agi;G | D06_037[IC] |
| D07_024 | e→f | bdf/agi;G | D |
| D07_024 | e→h | bdh/agi;G | D05_077[IC] |
| D07_025 | b→c | cdf/agi;G | D |
| D07_025 | b→e | def/agi;G | D08_014[IC] |
| D07_025 | bf→fj | dfj/agi;G | D |
| D07_025 | d→e | bef/agi;G | D06_037[IC] |
| D07_025 | d→h | bfh/agi;G | D |
| D07_025 | f→c | bcd/agi;G | D |
| D07_025 | f→e | bde/agi;G | D |
| D07_025 | f→j | bdj/agi;G | D |
| D07_026 | d→h | efh/aij;G | W1 ij⇒h |
| D07_026 | def→efg | efg/aij;G | D06_010[RC] |
| D07_026 | e→b | bdf/aij;G | D08_005[RC] |
| D07_026 | e→h | dfh/aij;G | W1 ij⇒h |
| D07_026 | ef→bc | bcd/aij;G | D |
| D07_026 | ef→fg | dfg/aij;G | D |
| D07_026 | f→b | bde/aij;G | D |
| D07_026 | f→c | cde/aij;G | D10_003[RC] |
| D07_026 | f→g | deg/aij;G | D |
| D07_027 | de→ef | efg/abh;G | D06_006[IC] |
| D07_027 | e→f | dfg/abh;G | D |
| D07_027 | e→i | dgi/abh;G | D03_016[IC] |
| D07_027 | g→c | cde/abh;G | W1 ab⇒c |
| D07_027 | g→f | def/abh;G | D08_001[IC] |
| D07_027 | g→j | dej/abh;G | D06_005[IC] |
| D07_028 | d→h | egh/abi;G | D |
| D07_028 | de→ef | efg/abi;G | D08_003[IC] |
| D07_028 | e→f | dfg/abi;G | D |
| D07_028 | e→h | dgh/abi;G | D03_019[IC] |
| D07_028 | g→c | cde/abi;G | W1 ab⇒c |
| D07_028 | g→f | def/abi;G | D06_007[IC] |
| D07_028 | g→j | dej/abi;G | D06_009[IC] |
| D07_029 | d→h | egh/abj;G | D |
| D07_029 | de→ef | efg/abj;G | D06_012[IC] |
| D07_029 | de→hi | ghi/abj;G | D |
| D07_029 | e→f | dfg/abj;G | D |
| D07_029 | e→h | dgh/abj;G | D03_023[IC] |
| D07_029 | e→i | dgi/abj;G | D03_024[IC] |
| D07_029 | g→c | cde/abj;G | W1 ab⇒c |
| D07_029 | g→f | def/abj;G | D06_010[IC] |
| D07_030 | de→ef | efg/ach;G | D06_016[IC] |
| D07_030 | e→b | bdg/ach;G | D |
| D07_030 | e→f | dfg/ach;G | D |
| D07_030 | e→i | dgi/ach;G | D |
| D07_030 | g→f | def/ach;G | D08_006[IC] |
| D07_030 | g→j | dej/ach;G | D06_015[IC] |
| D07_031 | d→h | egh/aci;G | D |
| D07_031 | de→ef | efg/aci;G | D06_018[LC] |
| D07_031 | e→b | bdg/aci;G | D |
| D07_031 | e→f | dfg/aci;G | D |
| D07_031 | e→h | dgh/aci;G | D05_019[IC] |
| D07_031 | g→f | def/aci;G | D06_018[IC] |
| D07_031 | g→j | dej/aci;G | D06_020[IC] |
| D07_032 | d→h | egh/acj;G | D |
| D07_032 | de→ef | efg/acj;G | D08_006[LC] |
| D07_032 | de→hi | ghi/acj;G | D |
| D07_032 | e→b | bdg/acj;G | D |
| D07_032 | e→f | dfg/acj;G | D12_002[LC] |
| D07_032 | e→h | dgh/acj;G | D07_007[LC] |
| D07_032 | e→i | dgi/acj;G | D |
| D07_032 | g→f | def/acj;G | D06_016[LC] |
| D07_033 | d→h | egh/afi;G | D |
| D07_033 | e→b | bdg/afi;G | D03_104[IC] |
| D07_033 | e→h | dgh/afi;G | D03_108[IC] |
| D07_033 | g→c | cde/afi;G | W1 fi⇒c |
| D07_033 | g→j | dej/afi;G | D06_033[IC] |
| D07_034 | d→h | egh/aij;G | W1 ij⇒h |
| D07_034 | de→ef | efg/aij;G | D06_010[RC] |
| D07_034 | e→b | bdg/aij;G | D03_024[RC] |
| D07_034 | e→f | dfg/aij;G | D |
| D07_034 | e→h | dgh/aij;G | W1 ij⇒h |
| D07_034 | g→c | cde/aij;G | D10_003[RC] |
| D07_034 | g→f | def/aij;G | D06_012[RC] |
| D07_035 | d→a | aeg/bci;G | W1 bc⇒a |
| D07_035 | d→h | egh/bci;G | D |
| D07_035 | de→ef | efg/bci;G | D06_007[LC] |
| D07_035 | e→a | adg/bci;G | W1 bc⇒a |
| D07_035 | e→f | dfg/bci;G | D |
| D07_035 | e→h | dgh/bci;G | D03_020[LC] |
| D07_035 | g→f | def/bci;G | D08_003[LC] |
| D07_035 | g→j | dej/bci;G | D09_001[LC] |
| D07_036 | d→a | aeg/bcj;G | W1 bc⇒a |
| D07_036 | d→h | egh/bcj;G | D |
| D07_036 | de→ef | efg/bcj;G | D08_001[LC] |
| D07_036 | de→hi | ghi/bcj;G | D |
| D07_036 | e→a | adg/bcj;G | W1 bc⇒a |
| D07_036 | e→f | dfg/bcj;G | D12_001[LC] |
| D07_036 | e→h | dgh/bcj;G | D03_017[LC] |
| D07_036 | e→i | dgi/bcj;G | D03_016[LC] |
| D07_036 | g→f | def/bcj;G | D06_006[LC] |

이 문서는 대표 36개와 그 모든 합법 수 230개를 포함한다.
