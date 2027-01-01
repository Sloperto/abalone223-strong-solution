# 정확한 거리 9 ply의 경우표

[거리 정리와 읽는 방법](../EXACT_DISTANCE.md)을 먼저 적용한다. 아래 대표는 모두 흑 차례다. 선택 수는 W에서 가장 빠른 강제 승리 수, L에서 가장 긴 저항 수다. 도착의 W/L/D는 **그 도착에서 둘 선수**의 관점이다.

## 대표와 선택 수

| 번호 | 흑/회색 | 값 | 최적 수 |
|---|---|---|---|
| D09_001 | abi/fgh | W | ab→de |
| D09_002 | ade/fgh | W | ae→ei |
| D09_003 | adg/chi | W | ad→be |
| D09_004 | adi/bfh | W | a→e |
| D09_005 | adi/fgh | W | a→e |
| D09_006 | aei/bfh | W | a→d |
| D09_007 | aei/fgh | W | a→d |
| D09_008 | afg/bcj | W | a→e |
| D09_009 | afg/cde | W | a→b |
| D09_010 | bdg/afh | W | b→e |
| D09_011 | bdg/aij | W | g→f |
| D09_012 | bdi/afg | W | i→e |

## 모든 합법 수와 도착의 근거

`D`는 기존 전체 승무패 정리의 무승부, `W1 쌍⇒칸`은 그 자리의 즉시 퇴장이다. `Dnn_kkk[gC]`는 실제 도착에 해당 대칭을 적용하여 다른 거리 문서의 대표를 얻는다는 뜻이다. `pass`는 합법 구슬 이동이 없는 경우의 유일한 강제 패스다.

| 번호 | 수 | 실제 도착 | 도착의 근거 |
|---|---|---|---|
| D09_001 | a→d | bdi/fgh;G | D03_081[HC] |
| D09_001 | a→e | bei/fgh;G | D03_083[HC] |
| D09_001 | ab→bc | bci/fgh;G | D05_065[HC] |
| D09_001 | ab→de | dei/fgh;G | D08_009[HC] |
| D09_001 | b→c | aci/fgh;G | D05_064[HC] |
| D09_001 | b→e | aei/fgh;G | D03_082[HC] |
| D09_001 | i→e | abe/fgh;G | D03_091[HC] |
| D09_001 | i→j | abj/fgh;G | D05_068[HC] |
| D09_002 | a→b | bde/fgh;G | D |
| D09_002 | ae→ei | dei/fgh;G | D08_009[HC] |
| D09_002 | e→b | abd/fgh;G | D03_088[HC] |
| D09_002 | e→i | adi/fgh;G | D03_080[HC] |
| D09_003 | a→b | bdg/chi;G | D03_024[HC] |
| D09_003 | a→e | deg/chi;G | D |
| D09_003 | ad→be | beg/chi;G | D08_005[HC] |
| D09_003 | d→e | aeg/chi;G | D |
| D09_003 | g→f | adf/chi;G | D05_009[HC] |
| D09_003 | g→j | adj/chi;G | W1 hi⇒j |
| D09_004 | a→e | dei/bfh;G | D08_012[HC] |
| D09_004 | d→e | aei/bfh;G | D |
| D09_004 | i→e | ade/bfh;G | D |
| D09_004 | i→j | adj/bfh;G | W1 bf⇒j |
| D09_005 | a→b | bdi/fgh;G | D03_081[HC] |
| D09_005 | a→e | dei/fgh;G | D08_009[HC] |
| D09_005 | ad→be | bei/fgh;G | D03_083[HC] |
| D09_005 | d→e | aei/fgh;G | D03_082[HC] |
| D09_005 | i→e | ade/fgh;G | D |
| D09_005 | i→j | adj/fgh;G | D03_084[HC] |
| D09_006 | a→d | dei/bfh;G | D08_012[HC] |
| D09_006 | e→d | adi/bfh;G | D03_105[HC] |
| D09_006 | i→j | aej/bfh;G | W1 bf⇒j |
| D09_007 | a→b | bei/fgh;G | D03_083[HC] |
| D09_007 | a→d | dei/fgh;G | D08_009[HC] |
| D09_007 | e→b | abi/fgh;G | D05_063[HC] |
| D09_007 | e→d | adi/fgh;G | D03_080[HC] |
| D09_007 | i→j | aej/fgh;G | D03_086[HC] |
| D09_008 | a→d | dfg/bcj;G | D12_001[LC] |
| D09_008 | a→e | efg/bcj;G | D08_001[LC] |
| D09_008 | f→e | aeg/bcj;G | W1 bc⇒a |
| D09_008 | f→i | agi/bcj;G | W1 bc⇒a |
| D09_008 | fg→ef | aef/bcj;G | W1 bc⇒a |
| D09_009 | a→b | bfg/cde;G | D08_009[LC] |
| D09_009 | f→b | abg/cde;G | D07_017[LC] |
| D09_009 | f→i | agi/cde;G | D03_085[LC] |
| D09_009 | f→j | agj/cde;G | D03_084[LC] |
| D09_009 | fg→ij | aij/cde;G | D05_068[LC] |
| D09_009 | g→j | afj/cde;G | D03_086[LC] |
| D09_010 | b→c | cdg/afh;G | D03_102[IC] |
| D09_010 | b→e | deg/afh;G | D08_011[IC] |
| D09_010 | d→e | beg/afh;G | D |
| D09_010 | g→c | bcd/afh;G | D03_095[IC] |
| D09_010 | g→j | bdj/afh;G | D03_099[IC] |
| D09_011 | b→c | cdg/aij;G | D03_023[RC] |
| D09_011 | b→e | deg/aij;G | D |
| D09_011 | b→f | dfg/aij;G | D |
| D09_011 | d→e | beg/aij;G | D |
| D09_011 | d→h | bgh/aij;G | W1 ij⇒h |
| D09_011 | g→c | bcd/aij;G | D |
| D09_011 | g→f | bdf/aij;G | D08_005[RC] |
| D09_012 | b→c | cdi/afg;G | D03_085[IC] |
| D09_012 | b→e | dei/afg;G | D |
| D09_012 | d→e | bei/afg;G | D03_083[IC] |
| D09_012 | d→h | bhi/afg;G | D05_063[IC] |
| D09_012 | i→e | bde/afg;G | D08_009[IC] |
| D09_012 | i→h | bdh/afg;G | D03_080[IC] |
| D09_012 | i→j | bdj/afg;G | D05_061[IC] |

이 문서는 대표 12개와 그 모든 합법 수 66개를 포함한다.
