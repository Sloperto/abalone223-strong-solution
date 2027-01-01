# 정확한 거리 10 ply의 경우표

[거리 정리와 읽는 방법](../EXACT_DISTANCE.md)을 먼저 적용한다. 아래 대표는 모두 흑 차례다. 선택 수는 W에서 가장 빠른 강제 승리 수, L에서 가장 긴 저항 수다. 도착의 W/L/D는 **그 도착에서 둘 선수**의 관점이다.

## 대표와 선택 수

| 번호 | 흑/회색 | 값 | 최적 수 |
|---|---|---|---|
| D10_001 | abc/deh | L | bc→fg |
| D10_002 | abg/deh | L | b→f |
| D10_003 | abj/fgh | L | ab→de |
| D10_004 | acd/fgj | L | a→e |
| D10_005 | ace/fgj | L | a→d |
| D10_006 | adj/cfg | L | a→e |
| D10_007 | adj/fgh | L | a→e |
| D10_008 | afh/cde | L | f→b |
| D10_009 | agi/cde | L | i→f |

## 모든 합법 수와 도착의 근거

`D`는 기존 전체 승무패 정리의 무승부, `W1 쌍⇒칸`은 그 자리의 즉시 퇴장이다. `Dnn_kkk[gC]`는 실제 도착에 해당 대칭을 적용하여 다른 거리 문서의 대표를 얻는다는 뜻이다. `pass`는 합법 구슬 이동이 없는 경우의 유일한 강제 패스다.

| 번호 | 수 | 실제 도착 | 도착의 근거 |
|---|---|---|---|
| D10_001 | b→f | acf/deh;G | D05_030[HC] |
| D10_001 | bc→fg | afg/deh;G | D09_002[HC] |
| D10_001 | c→f | abf/deh;G | W1 eh⇒b |
| D10_001 | c→g | abg/deh;G | W1 eh⇒b |
| D10_002 | ab→bc | bcg/deh;G | W1 eh⇒b |
| D10_002 | b→c | acg/deh;G | D05_031[HC] |
| D10_002 | b→f | afg/deh;G | D09_002[HC] |
| D10_002 | g→c | abc/deh;G | W1 eh⇒b |
| D10_002 | g→f | abf/deh;G | W1 eh⇒b |
| D10_002 | g→j | abj/deh;G | W1 eh⇒b |
| D10_003 | a→d | bdj/fgh;G | D03_085[HC] |
| D10_003 | a→e | bej/fgh;G | D03_087[HC] |
| D10_003 | ab→bc | bcj/fgh;G | D05_070[HC] |
| D10_003 | ab→de | dej/fgh;G | D09_009[HC] |
| D10_003 | b→c | acj/fgh;G | D05_069[HC] |
| D10_003 | b→e | aej/fgh;G | D03_086[HC] |
| D10_003 | j→i | abi/fgh;G | D05_063[HC] |
| D10_004 | a→b | bcd/fgj;G | W1 fj⇒b |
| D10_004 | a→e | cde/fgj;G | D09_002[RC] |
| D10_004 | ad→be | bce/fgj;G | W1 fj⇒b |
| D10_004 | ad→eh | ceh/fgj;G | D05_027[RC] |
| D10_004 | c→b | abd/fgj;G | W1 fj⇒b |
| D10_004 | d→e | ace/fgj;G | D05_030[RC] |
| D10_004 | d→h | ach/fgj;G | D05_029[RC] |
| D10_005 | a→b | bce/fgj;G | W1 fj⇒b |
| D10_005 | a→d | cde/fgj;G | D09_002[RC] |
| D10_005 | ae→dh | cdh/fgj;G | D05_028[RC] |
| D10_005 | ae→ei | cei/fgj;G | D05_022[RC] |
| D10_005 | c→b | abe/fgj;G | W1 fj⇒b |
| D10_005 | e→b | abc/fgj;G | W1 fj⇒b |
| D10_005 | e→d | acd/fgj;G | D05_031[RC] |
| D10_005 | e→h | ach/fgj;G | D05_029[RC] |
| D10_005 | e→i | aci/fgj;G | D05_026[RC] |
| D10_006 | a→b | bdj/cfg;G | D05_024[LC] |
| D10_006 | a→e | dej/cfg;G | D09_002[LC] |
| D10_006 | ad→be | bej/cfg;G | D05_022[LC] |
| D10_006 | ad→eh | ehj/cfg;G | D05_030[LC] |
| D10_006 | d→e | aej/cfg;G | D05_027[LC] |
| D10_006 | d→h | ahj/cfg;G | D05_029[LC] |
| D10_006 | j→i | adi/cfg;G | W1 cf⇒i |
| D10_007 | a→b | bdj/fgh;G | D03_085[HC] |
| D10_007 | a→e | dej/fgh;G | D09_009[HC] |
| D10_007 | ad→be | bej/fgh;G | D03_087[HC] |
| D10_007 | d→e | aej/fgh;G | D03_086[HC] |
| D10_007 | j→i | adi/fgh;G | D03_080[HC] |
| D10_008 | a→b | bfh/cde;G | D05_062[LC] |
| D10_008 | f→b | abh/cde;G | D09_008[LC] |
| D10_008 | f→g | agh/cde;G | D05_066[LC] |
| D10_008 | f→i | ahi/cde;G | D05_070[LC] |
| D10_008 | f→j | ahj/cde;G | D05_069[LC] |
| D10_008 | h→i | afi/cde;G | D03_087[LC] |
| D10_009 | a→b | bgi/cde;G | D03_081[LC] |
| D10_009 | g→f | afi/cde;G | D03_087[LC] |
| D10_009 | g→j | aij/cde;G | D05_068[LC] |
| D10_009 | i→f | afg/cde;G | D09_009[LC] |
| D10_009 | i→h | agh/cde;G | D05_066[LC] |
| D10_009 | i→j | agj/cde;G | D03_084[LC] |

이 문서는 대표 9개와 그 모든 합법 수 57개를 포함한다.
