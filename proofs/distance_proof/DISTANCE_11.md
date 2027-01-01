# 정확한 거리 11 ply의 경우표

[거리 정리와 읽는 방법](../EXACT_DISTANCE.md)을 먼저 적용한다. 아래 대표는 모두 흑 차례다. 선택 수는 W에서 가장 빠른 강제 승리 수, L에서 가장 긴 저항 수다. 도착의 W/L/D는 **그 도착에서 둘 선수**의 관점이다.

## 대표와 선택 수

| 번호 | 흑/회색 | 값 | 최적 수 |
|---|---|---|---|
| D11_001 | abd/fhj | W | b→e |
| D11_002 | adi/fhj | W | i→e |
| D11_003 | adj/bch | W | a→e |
| D11_004 | adj/bgh | W | a→e |
| D11_005 | agi/cej | W | i→f |
| D11_006 | deg/afh | W | g→c |

## 모든 합법 수와 도착의 근거

`D`는 기존 전체 승무패 정리의 무승부, `W1 쌍⇒칸`은 그 자리의 즉시 퇴장이다. `Dnn_kkk[gC]`는 실제 도착에 해당 대칭을 적용하여 다른 거리 문서의 대표를 얻는다는 뜻이다. `pass`는 합법 구슬 이동이 없는 경우의 유일한 강제 패스다.

| 번호 | 수 | 실제 도착 | 도착의 근거 |
|---|---|---|---|
| D11_001 | a→e | bde/fhj;G | W1 fj⇒b |
| D11_001 | ab→bc | bcd/fhj;G | W1 fj⇒b |
| D11_001 | b→c | acd/fhj;G | D03_031[RC] |
| D11_001 | b→e | ade/fhj;G | D10_005[RC] |
| D11_001 | d→e | abe/fhj;G | W1 fj⇒b |
| D11_002 | a→b | bdi/fhj;G | W1 fj⇒b |
| D11_002 | a→e | dei/fhj;G | D |
| D11_002 | ad→be | bei/fhj;G | W1 fj⇒b |
| D11_002 | d→e | aei/fhj;G | D |
| D11_002 | i→e | ade/fhj;G | D10_005[RC] |
| D11_003 | a→e | dej/bch;G | D10_003[LC] |
| D11_003 | d→e | aej/bch;G | W1 bc⇒a |
| D11_003 | j→f | adf/bch;G | W1 bc⇒a |
| D11_003 | j→g | adg/bch;G | W1 bc⇒a |
| D11_003 | j→i | adi/bch;G | W1 bc⇒a |
| D11_004 | a→e | dej/bgh;G | D10_009[HC] |
| D11_004 | d→e | aej/bgh;G | D |
| D11_004 | j→f | adf/bgh;G | D05_080[HC] |
| D11_004 | j→i | adi/bgh;G | D05_077[HC] |
| D11_005 | a→b | bgi/cej;G | D03_098[LC] |
| D11_005 | a→d | dgi/cej;G | D03_097[RC] |
| D11_005 | g→f | afi/cej;G | D |
| D11_005 | i→f | afg/cej;G | D10_008[LC] |
| D11_005 | i→h | agh/cej;G | D05_073[LC] |
| D11_006 | e→b | bdg/afh;G | D03_097[IC] |
| D11_006 | e→i | dgi/afh;G | D03_097[HC] |
| D11_006 | g→c | cde/afh;G | D10_008[IC] |
| D11_006 | g→j | dej/afh;G | D10_008[HC] |

이 문서는 대표 6개와 그 모든 합법 수 28개를 포함한다.
