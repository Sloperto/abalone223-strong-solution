# 중앙 분할의 무승부 영역과 완전 분류

이 문서는 중앙 e,f를 서로 다른 색이 하나씩 갖는 S 부류를 해결한다. 먼저 기존 정리로 처리되는 U 유형을 명시하고, 남은 Q 유형에서는 안전한 수와 모든 이탈 수를 제시한다. 마지막의 기하학적 경우표가 S의 모든 배치를 덮는다.

기본 규칙은 [PROOFS.md](PROOFS.md), A·B·S의 뜻은 [CENTER_REDUCTION.md](CENTER_REDUCTION.md)를 따른다. A·B는 이미 완전히 분류되었고, F 유형의 유한 승패 전략은 [SPLIT_TACTICS.md](SPLIT_TACTICS.md)에서 증명했다. 여기의 경우표는 계산된 승무패 값을 증명 근거로 사용하지 않는다.

## 1. 표기와 이미 증명한 U 유형

I,L,H,R은 항등·좌우 반사·상하 반사·180도 회전이다. C는 색과 차례를 동시에 교환한다. `Q03[LC]`는 표시된 실제 국면에 L과 C를 적용하면 Q03이 된다는 뜻이다. 아래 대표의 차례는 모두 흑이다.

다음 U 유형은 [K·J 영역](ANCHOR_REGION.md)의 무승부 또는 [P 조건](DEFENDER_REGION.md)의 양쪽 비패로 처리된다. P를 참조할 때 흑 보호에는 C가 없고 회색 보호에는 C가 있다. 따라서 동일한 원래 국면에서 각각 다른 선수를 보호한다. K·J 참조는 그 자체로 양쪽 비패를 보장한다.

| 이름 | 흑/회색 | 흑의 비패 근거 | 회색의 비패 근거 |
|---|---|---|---|
| U01 | abe/dfj | P06[I] | P34[HC] |
| U02 | abf/egh | P16[L] | P40[RC] |
| U03 | ace/dfg | P09[I] | P43[LC] |
| U04 | ace/dfj | P10[I] | P39[HC] |
| U05 | ade/bfg | K2[I] | K2[I] |
| U06 | ade/cfg | K3[I] | K3[I] |
| U07 | ade/fgj | K4[I] | K4[I] |
| U08 | aeg/dfj | P30[L] | P31[HC] |
| U09 | aeg/fhj | P38[L] | P11[RC] |
| U10 | afg/deh | J3[L] | J3[L] |
| U11 | afg/dei | J2[L] | J2[L] |
| U12 | bde/afg | J6[LC] | J6[LC] |
| U13 | bde/fgi | K5[I] | K5[I] |
| U14 | bde/fgj | K6[I] | K6[I] |
| U15 | bdf/egh | P18[I] | P33[RC] |
| U16 | deg/afj | P48[H] | P62[LC] |
| U17 | deg/bcf | P44[I] | P04[LC] |

## 2. 새 영역 Q의 위치 조건

Q는 다음 좌표·차례와 그 기하 대칭 및 색·차례 교환 사본으로 정의한다. 임의의 차례 교환은 포함하지 않는다. 이 정의에는 승무패 값이 들어 있지 않다.

| 이름 | 흑/회색 |
|---|---|
| Q01 | abe/dfg |
| Q02 | abf/deg |
| Q03 | abf/egi |
| Q04 | ace/bdf |
| Q05 | ace/bfg |
| Q06 | ace/bfj |
| Q07 | ace/fgh |
| Q08 | ace/fhj |
| Q09 | adf/cei |
| Q10 | adf/cej |
| Q11 | adf/egi |
| Q12 | adf/egj |
| Q13 | adf/eij |
| Q14 | aeg/bcf |
| Q15 | aeg/bdf |
| Q16 | aeg/bfh |
| Q17 | aeg/bfj |
| Q18 | aeg/cdf |
| Q19 | aeg/cfh |
| Q20 | aeg/cfj |
| Q21 | aeh/cdf |
| Q22 | aeh/dfg |
| Q23 | aei/bdf |
| Q24 | aei/bfg |
| Q25 | aei/bfj |
| Q26 | aei/cdf |
| Q27 | aei/cfh |
| Q28 | aei/dfg |
| Q29 | aei/dfj |
| Q30 | aei/fgj |
| Q31 | aei/fhj |
| Q32 | aej/bdf |
| Q33 | aej/bfh |
| Q34 | aej/cdf |
| Q35 | aej/cfg |
| Q36 | aej/cfh |
| Q37 | aej/dfg |
| Q38 | aej/fgh |
| Q39 | afg/bce |
| Q40 | afg/dej |
| Q41 | afh/beg |
| Q42 | afh/bej |
| Q43 | afh/cej |
| Q44 | afi/beg |
| Q45 | afi/beh |
| Q46 | afi/bej |
| Q47 | afi/deg |
| Q48 | afi/deh |
| Q49 | afi/egh |
| Q50 | afi/ehj |
| Q51 | bdf/ace |
| Q52 | bdf/aeg |
| Q53 | bdf/aeh |
| Q54 | bdf/ceh |
| Q55 | bdf/cei |
| Q56 | bdf/egi |
| Q57 | bdf/ehi |
| Q58 | bei/cdf |
| Q59 | bei/dfg |
| Q60 | deg/abf |
| Q61 | deg/acf |
| Q62 | deg/bfi |
| Q63 | deg/cfj |

## 3. Q에서 가능한 모든 수

각 대표의 모든 합법 수를 적었다. 선택 열의 수는 하나만 따라도 된다. 그것은 Q, U 또는 이미 증명한 B의 D로 간다. 나머지 수도 빠뜨리지 않고 적었으며, 도착의 현재 선수에게 W 또는 D를 준다.

`즉시 쌍⇒칸`은 도착 국면의 현재 선수가 바로 퇴장시킬 수 있다는 뜻이다. `A:W`, `B:W`, `B:D`는 이미 해결한 부류의 값을 가리킨다. 그 부류의 값은 중앙 점유 정리와 기본 정리 11의 16개 예외 표에서 직접 확인한다. F 참조는 앞서 증명한 유한 승리다. Q 참조는 아직 증명할 영역의 유지이며, 이를 유한 승리로 해석하지 않는다.

| 이름 | 현재 선수의 수 | 실제 도착 국면 | 도착의 근거 | 안전한 선택 |
|---|---|---|---|---|
| Q01 | ab→bc | bce/dfg;G | Q60[LC] |  |
| Q01 | ae→ei | bei/dfg;G | Q62[LC] |  |
| Q01 | b→c | ace/dfg;G | Q61[LC] | 선택 |
| Q01 | be→eh | aeh/dfg;G | Q63[LC] |  |
| Q01 | e→h | abh/dfg;G | B:W |  |
| Q01 | e→i | abi/dfg;G | B:W |  |
| Q02 | ab→bc | bcf/deg;G | U17[IC] |  |
| Q02 | b→c | acf/deg;G | Q61[IC] | 선택 |
| Q02 | bf→fj | afj/deg;G | U16[IC] |  |
| Q02 | f→c | abc/deg;G | B:W |  |
| Q02 | f→i | abi/deg;G | B:W |  |
| Q02 | f→j | abj/deg;G | B:W |  |
| Q03 | a→d | bdf/egi;G | Q56[RC] | 선택 |
| Q03 | ab→bc | bcf/egi;G | Q57[RC] |  |
| Q03 | b→c | acf/egi;G | 즉시 ei⇒a |  |
| Q03 | bf→fj | afj/egi;G | 즉시 ei⇒a |  |
| Q03 | f→c | abc/egi;G | B:W |  |
| Q03 | f→j | abj/egi;G | B:W |  |
| Q04 | ae→ei | cei/bdf;G | Q55[IC] |  |
| Q04 | c→g | aeg/bdf;G | Q52[IC] | 선택 |
| Q04 | e→h | ach/bdf;G | B:W |  |
| Q04 | e→i | aci/bdf;G | B:W |  |
| Q05 | a→d | cde/bfg;G | U12[LC] | 선택 |
| Q05 | ae→dh | cdh/bfg;G | B:W |  |
| Q05 | ae→ei | cei/bfg;G | F32[LC] |  |
| Q05 | e→d | acd/bfg;G | B:W |  |
| Q05 | e→h | ach/bfg;G | B:W |  |
| Q05 | e→i | aci/bfg;G | B:W |  |
| Q06 | a→d | cde/bfj;G | F64[RC] |  |
| Q06 | ae→dh | cdh/bfj;G | B:W |  |
| Q06 | ae→ei | cei/bfj;G | F63[RC] |  |
| Q06 | c→g | aeg/bfj;G | Q29[RC] | 선택 |
| Q06 | e→d | acd/bfj;G | B:W |  |
| Q06 | e→h | ach/bfj;G | B:W |  |
| Q06 | e→i | aci/bfj;G | B:W |  |
| Q07 | a→b | bce/fgh;G | F30[HC] |  |
| Q07 | a→d | cde/fgh;G | Q40[HC] | 선택 |
| Q07 | ae→ei | cei/fgh;G | F24[HC] |  |
| Q07 | c→b | abe/fgh;G | F28[HC] |  |
| Q07 | e→b | abc/fgh;G | B:W |  |
| Q07 | e→d | acd/fgh;G | B:W |  |
| Q07 | e→i | aci/fgh;G | B:W |  |
| Q08 | a→b | bce/fhj;G | 즉시 fj⇒b |  |
| Q08 | a→d | cde/fhj;G | Q07[RC] | 선택 |
| Q08 | ae→ei | cei/fhj;G | F61[RC] |  |
| Q08 | c→b | abe/fhj;G | 즉시 fj⇒b |  |
| Q08 | c→g | aeg/fhj;G | U04[RC] |  |
| Q08 | e→b | abc/fhj;G | B:W |  |
| Q08 | e→d | acd/fhj;G | B:W |  |
| Q08 | e→i | aci/fhj;G | B:W |  |
| Q09 | a→b | bdf/cei;G | Q44[LC] | 선택 |
| Q09 | d→h | afh/cei;G | 즉시 ei⇒a |  |
| Q09 | f→b | abd/cei;G | B:W |  |
| Q09 | f→g | adg/cei;G | B:W |  |
| Q09 | f→j | adj/cei;G | B:W |  |
| Q10 | a→b | bdf/cej;G | Q41[LC] | 선택 |
| Q10 | d→h | afh/cej;G | Q43[LC] |  |
| Q10 | f→b | abd/cej;G | B:W |  |
| Q10 | f→g | adg/cej;G | B:W |  |
| Q10 | f→i | adi/cej;G | B:W |  |
| Q11 | a→b | bdf/egi;G | Q56[RC] | 선택 |
| Q11 | d→h | afh/egi;G | 즉시 ei⇒a |  |
| Q11 | f→b | abd/egi;G | B:W |  |
| Q11 | f→c | acd/egi;G | B:W |  |
| Q11 | f→j | adj/egi;G | B:W |  |
| Q12 | a→b | bdf/egj;G | Q11[RC] | 선택 |
| Q12 | d→h | afh/egj;G | Q10[RC] |  |
| Q12 | f→b | abd/egj;G | B:W |  |
| Q12 | f→c | acd/egj;G | B:W |  |
| Q12 | f→i | adi/egj;G | B:W |  |
| Q13 | a→b | bdf/eij;G | Q03[RC] | 선택 |
| Q13 | d→h | afh/eij;G | 즉시 ij⇒h |  |
| Q13 | f→b | abd/eij;G | B:W |  |
| Q13 | f→c | acd/eij;G | B:W |  |
| Q13 | f→g | adg/eij;G | B:W |  |
| Q14 | a→d | deg/bcf;G | Q01[LC] | 선택 |
| Q14 | ae→dh | dgh/bcf;G | B:W |  |
| Q14 | ae→ei | egi/bcf;G | 즉시 cf⇒i |  |
| Q14 | e→d | adg/bcf;G | B:W |  |
| Q14 | e→h | agh/bcf;G | B:W |  |
| Q14 | e→i | agi/bcf;G | B:W |  |
| Q14 | g→j | aej/bcf;G | 즉시 bc⇒a |  |
| Q15 | ae→ei | egi/bdf;G | Q56[IC] |  |
| Q15 | e→h | agh/bdf;G | B:W |  |
| Q15 | e→i | agi/bdf;G | B:W |  |
| Q15 | g→c | ace/bdf;G | Q51[IC] | 선택 |
| Q15 | g→j | aej/bdf;G | 즉시 bf⇒j |  |
| Q16 | a→d | deg/bfh;G | Q47[HC] | 선택 |
| Q16 | ae→ei | egi/bfh;G | Q44[HC] |  |
| Q16 | e→d | adg/bfh;G | B:W |  |
| Q16 | e→i | agi/bfh;G | B:W |  |
| Q16 | g→c | ace/bfh;G | Q50[HC] |  |
| Q16 | g→j | aej/bfh;G | 즉시 bf⇒j |  |
| Q17 | a→d | deg/bfj;G | Q28[RC] | 선택 |
| Q17 | ae→dh | dgh/bfj;G | B:W |  |
| Q17 | ae→ei | egi/bfj;G | Q23[RC] |  |
| Q17 | e→d | adg/bfj;G | B:W |  |
| Q17 | e→h | agh/bfj;G | B:W |  |
| Q17 | e→i | agi/bfj;G | B:W |  |
| Q17 | g→c | ace/bfj;G | Q31[RC] |  |
| Q18 | a→b | beg/cdf;G | Q15[LC] | 선택 |
| Q18 | ae→ei | egi/cdf;G | 즉시 cf⇒i |  |
| Q18 | e→b | abg/cdf;G | B:D |  |
| Q18 | e→h | agh/cdf;G | B:W |  |
| Q18 | e→i | agi/cdf;G | B:W |  |
| Q18 | g→j | aej/cdf;G | Q19[LC] |  |
| Q19 | a→b | beg/cfh;G | Q32[LC] | 선택 |
| Q19 | a→d | deg/cfh;G | Q37[LC] |  |
| Q19 | ae→ei | egi/cfh;G | 즉시 cf⇒i |  |
| Q19 | e→b | abg/cfh;G | B:D |  |
| Q19 | e→d | adg/cfh;G | B:W |  |
| Q19 | e→i | agi/cfh;G | B:W |  |
| Q19 | g→j | aej/cfh;G | Q36[LC] |  |
| Q20 | a→b | beg/cfj;G | 즉시 fj⇒b |  |
| Q20 | a→d | deg/cfj;G | Q22[LC] | 선택 |
| Q20 | ae→dh | dgh/cfj;G | B:W |  |
| Q20 | ae→ei | egi/cfj;G | 즉시 cf⇒i |  |
| Q20 | e→b | abg/cfj;G | B:W |  |
| Q20 | e→d | adg/cfj;G | B:W |  |
| Q20 | e→h | agh/cfj;G | B:W |  |
| Q20 | e→i | agi/cfj;G | B:W |  |
| Q21 | a→b | beh/cdf;G | Q17[LC] | 선택 |
| Q21 | ae→ei | ehi/cdf;G | 즉시 cf⇒i |  |
| Q21 | e→b | abh/cdf;G | B:D |  |
| Q21 | e→i | ahi/cdf;G | B:W |  |
| Q21 | eh→be | abe/cdf;G | Q14[LC] |  |
| Q21 | h→i | aei/cdf;G | 즉시 cf⇒i |  |
| Q22 | a→b | beh/dfg;G | F38[LC] |  |
| Q22 | ae→ei | ehi/dfg;G | U17[RC] | 선택 |
| Q22 | e→b | abh/dfg;G | B:W |  |
| Q22 | e→i | ahi/dfg;G | B:W |  |
| Q22 | eh→be | abe/dfg;G | U17[LC] |  |
| Q22 | h→i | aei/dfg;G | F38[RC] |  |
| Q23 | e→h | ahi/bdf;G | B:W |  |
| Q23 | i→h | aeh/bdf;G | Q53[IC] | 선택 |
| Q23 | i→j | aej/bdf;G | 즉시 bf⇒j |  |
| Q24 | a→d | dei/bfg;G | U13[LC] | 선택 |
| Q24 | ae→dh | dhi/bfg;G | B:W |  |
| Q24 | e→d | adi/bfg;G | B:W |  |
| Q24 | e→h | ahi/bfg;G | B:W |  |
| Q24 | ei→dh | adh/bfg;G | B:W |  |
| Q24 | i→h | aeh/bfg;G | F35[LC] |  |
| Q24 | i→j | aej/bfg;G | 즉시 bf⇒j |  |
| Q25 | a→d | dei/bfj;G | Q24[RC] | 선택 |
| Q25 | ae→dh | dhi/bfj;G | B:D |  |
| Q25 | e→d | adi/bfj;G | B:W |  |
| Q25 | e→h | ahi/bfj;G | B:W |  |
| Q25 | ei→dh | adh/bfj;G | B:W |  |
| Q25 | i→h | aeh/bfj;G | F70[RC] |  |
| Q26 | a→b | bei/cdf;G | 즉시 cf⇒i |  |
| Q26 | e→b | abi/cdf;G | B:W |  |
| Q26 | e→h | ahi/cdf;G | B:W |  |
| Q26 | i→h | aeh/cdf;G | Q20[LC] | 선택 |
| Q26 | i→j | aej/cdf;G | Q19[LC] |  |
| Q27 | a→b | bei/cfh;G | 즉시 cf⇒i |  |
| Q27 | a→d | dei/cfh;G | 즉시 cf⇒i |  |
| Q27 | e→b | abi/cfh;G | B:W |  |
| Q27 | e→d | adi/cfh;G | B:W |  |
| Q27 | i→j | aej/cfh;G | Q36[LC] | 선택 |
| Q28 | a→b | bei/dfg;G | Q62[LC] | 선택 |
| Q28 | e→b | abi/dfg;G | B:W |  |
| Q28 | e→h | ahi/dfg;G | B:W |  |
| Q28 | i→h | aeh/dfg;G | Q63[LC] |  |
| Q28 | i→j | aej/dfg;G | U16[RC] |  |
| Q29 | a→b | bei/dfj;G | 즉시 fj⇒b |  |
| Q29 | e→b | abi/dfj;G | B:W |  |
| Q29 | e→h | ahi/dfj;G | B:D | 선택 |
| Q29 | i→h | aeh/dfj;G | Q20[RC] |  |
| Q30 | a→b | bei/fgj;G | 즉시 fj⇒b |  |
| Q30 | a→d | dei/fgj;G | U05[RC] | 선택 |
| Q30 | ae→dh | dhi/fgj;G | B:D |  |
| Q30 | e→b | abi/fgj;G | B:W |  |
| Q30 | e→d | adi/fgj;G | B:W |  |
| Q30 | e→h | ahi/fgj;G | B:W |  |
| Q30 | ei→dh | adh/fgj;G | B:W |  |
| Q30 | i→h | aeh/fgj;G | F20[RC] |  |
| Q31 | a→b | bei/fhj;G | 즉시 fj⇒b |  |
| Q31 | a→d | dei/fhj;G | Q05[RC] | 선택 |
| Q31 | e→b | abi/fhj;G | B:W |  |
| Q31 | e→d | adi/fhj;G | B:W |  |
| Q32 | ae→ei | eij/bdf;G | 즉시 bf⇒j |  |
| Q32 | e→h | ahj/bdf;G | B:W |  |
| Q32 | e→i | aij/bdf;G | B:W |  |
| Q32 | j→g | aeg/bdf;G | Q52[IC] | 선택 |
| Q32 | j→i | aei/bdf;G | F37[IC] |  |
| Q33 | a→d | dej/bfh;G | 즉시 bf⇒j |  |
| Q33 | ae→ei | eij/bfh;G | 즉시 bf⇒j |  |
| Q33 | e→d | adj/bfh;G | B:W |  |
| Q33 | e→i | aij/bfh;G | B:W |  |
| Q33 | j→g | aeg/bfh;G | Q49[HC] | 선택 |
| Q33 | j→i | aei/bfh;G | Q45[HC] |  |
| Q34 | a→b | bej/cdf;G | Q16[LC] | 선택 |
| Q34 | ae→ei | eij/cdf;G | 즉시 cf⇒i |  |
| Q34 | e→b | abj/cdf;G | B:D |  |
| Q34 | e→h | ahj/cdf;G | B:W |  |
| Q34 | e→i | aij/cdf;G | B:W |  |
| Q34 | j→g | aeg/cdf;G | Q18[LC] |  |
| Q34 | j→i | aei/cdf;G | 즉시 cf⇒i |  |
| Q35 | a→b | bej/cfg;G | F17[LC] |  |
| Q35 | a→d | dej/cfg;G | F62[LC] |  |
| Q35 | ae→dh | dhj/cfg;G | B:W |  |
| Q35 | ae→ei | eij/cfg;G | 즉시 cf⇒i |  |
| Q35 | e→b | abj/cfg;G | B:D | 선택 |
| Q35 | e→d | adj/cfg;G | B:W |  |
| Q35 | e→h | ahj/cfg;G | B:W |  |
| Q35 | e→i | aij/cfg;G | B:W |  |
| Q35 | j→i | aei/cfg;G | 즉시 cf⇒i |  |
| Q36 | a→b | bej/cfh;G | Q33[LC] | 선택 |
| Q36 | a→d | dej/cfh;G | Q38[LC] |  |
| Q36 | ae→ei | eij/cfh;G | 즉시 cf⇒i |  |
| Q36 | e→b | abj/cfh;G | B:W |  |
| Q36 | e→d | adj/cfh;G | B:W |  |
| Q36 | e→i | aij/cfh;G | B:W |  |
| Q36 | j→g | aeg/cfh;G | Q34[LC] |  |
| Q36 | j→i | aei/cfh;G | 즉시 cf⇒i |  |
| Q37 | a→b | bej/dfg;G | F67[RC] |  |
| Q37 | ae→ei | eij/dfg;G | Q60[RC] | 선택 |
| Q37 | e→b | abj/dfg;G | B:W |  |
| Q37 | e→h | ahj/dfg;G | B:W |  |
| Q37 | e→i | aij/dfg;G | B:W |  |
| Q37 | j→i | aei/dfg;G | F38[RC] |  |
| Q38 | a→b | bej/fgh;G | F26[HC] |  |
| Q38 | a→d | dej/fgh;G | F65[HC] |  |
| Q38 | ae→ei | eij/fgh;G | Q39[HC] | 선택 |
| Q38 | e→b | abj/fgh;G | B:W |  |
| Q38 | e→d | adj/fgh;G | B:W |  |
| Q38 | e→i | aij/fgh;G | B:W |  |
| Q38 | j→i | aei/fgh;G | F22[HC] |  |
| Q39 | a→d | dfg/bce;G | Q02[LC] | 선택 |
| Q39 | f→i | agi/bce;G | B:W |  |
| Q39 | f→j | agj/bce;G | B:W |  |
| Q39 | fg→ef | aef/bcd;G | A:W |  |
| Q39 | fg→ij | aij/bce;G | B:W |  |
| Q39 | g→j | afj/bce;G | 즉시 bc⇒a |  |
| Q40 | a→b | bfg/dej;G | U11[RC] | 선택 |
| Q40 | f→b | abg/dej;G | B:W |  |
| Q40 | f→c | acg/dej;G | B:W |  |
| Q40 | f→i | agi/dej;G | B:W |  |
| Q40 | fg→bc | abc/dej;G | B:W |  |
| Q40 | g→c | acf/dej;G | F29[RC] |  |
| Q41 | a→d | dfh/beg;G | 즉시 be⇒h |  |
| Q41 | f→c | ach/beg;G | B:W |  |
| Q41 | f→i | ahi/beg;G | B:W |  |
| Q41 | f→j | ahj/beg;G | B:W |  |
| Q41 | h→d | adf/beg;G | F58[LC] |  |
| Q41 | h→i | afi/beg;G | Q55[LC] | 선택 |
| Q42 | a→d | dfh/bej;G | 즉시 be⇒h |  |
| Q42 | f→c | ach/bej;G | B:W |  |
| Q42 | f→g | agh/bej;G | B:W |  |
| Q42 | f→i | ahi/bej;G | B:W |  |
| Q42 | h→d | adf/bej;G | F56[RC] |  |
| Q42 | h→i | afi/bej;G | Q46[RC] | 선택 |
| Q43 | a→b | bfh/cej;G | Q42[LC] | 선택 |
| Q43 | a→d | dfh/cej;G | F55[RC] |  |
| Q43 | f→b | abh/cej;G | B:W |  |
| Q43 | f→g | agh/cej;G | B:W |  |
| Q43 | f→i | ahi/cej;G | B:W |  |
| Q43 | h→d | adf/cej;G | F55[LC] |  |
| Q43 | h→i | afi/cej;G | Q42[RC] |  |
| Q44 | a→d | dfi/beg;G | Q56[LC] | 선택 |
| Q44 | f→c | aci/beg;G | B:W |  |
| Q44 | f→j | aij/beg;G | B:W |  |
| Q44 | fi→cf | acf/beg;G | Q51[LC] |  |
| Q44 | i→h | afh/beg;G | 즉시 be⇒h |  |
| Q44 | i→j | afj/beg;G | Q54[LC] |  |
| Q45 | a→d | dfi/beh;G | Q23[HC] | 선택 |
| Q45 | f→c | aci/beh;G | B:W |  |
| Q45 | f→g | agi/beh;G | B:W |  |
| Q45 | f→j | aij/beh;G | B:D |  |
| Q45 | fi→cf | acf/beh;G | Q31[HC] |  |
| Q45 | fi→gj | agj/beh;G | B:W |  |
| Q45 | i→j | afj/beh;G | Q27[HC] |  |
| Q46 | a→d | dfi/bej;G | Q44[RC] | 선택 |
| Q46 | f→c | aci/bej;G | B:W |  |
| Q46 | f→g | agi/bej;G | B:W |  |
| Q46 | fi→cf | acf/bej;G | Q50[RC] |  |
| Q46 | i→h | afh/bej;G | 즉시 be⇒h |  |
| Q47 | a→b | bfi/deg;G | Q62[IC] | 선택 |
| Q47 | f→b | abi/deg;G | B:W |  |
| Q47 | f→c | aci/deg;G | B:W |  |
| Q47 | f→j | aij/deg;G | B:W |  |
| Q47 | fi→cf | acf/deg;G | Q61[IC] |  |
| Q47 | i→h | afh/deg;G | F66[IC] |  |
| Q47 | i→j | afj/deg;G | U16[IC] |  |
| Q48 | a→b | bfi/deh;G | 즉시 eh⇒b |  |
| Q48 | f→b | abi/deh;G | B:W |  |
| Q48 | f→c | aci/deh;G | B:W |  |
| Q48 | f→g | agi/deh;G | B:W |  |
| Q48 | f→j | aij/deh;G | B:D | 선택 |
| Q48 | fi→cf | acf/deh;G | F21[HC] |  |
| Q48 | fi→gj | agj/deh;G | B:W |  |
| Q48 | i→j | afj/deh;G | F19[HC] |  |
| Q49 | a→b | bfi/egh;G | 즉시 eh⇒b |  |
| Q49 | a→d | dfi/egh;G | Q15[HC] | 선택 |
| Q49 | f→b | abi/egh;G | B:W |  |
| Q49 | f→c | aci/egh;G | B:W |  |
| Q49 | f→j | aij/egh;G | B:D |  |
| Q49 | fi→cf | acf/egh;G | U09[HC] |  |
| Q49 | i→j | afj/egh;G | Q19[HC] |  |
| Q50 | a→b | bfi/ehj;G | 즉시 eh⇒b |  |
| Q50 | a→d | dfi/ehj;G | Q04[HC] | 선택 |
| Q50 | f→b | abi/ehj;G | B:W |  |
| Q50 | f→c | aci/ehj;G | B:W |  |
| Q50 | f→g | agi/ehj;G | B:W |  |
| Q50 | fi→cf | acf/ehj;G | Q08[HC] |  |
| Q51 | bf→fj | dfj/ace;G | U04[IC] | 선택 |
| Q51 | d→h | bfh/ace;G | F61[IC] |  |
| Q51 | f→g | bdg/ace;G | B:W |  |
| Q51 | f→i | bdi/ace;G | B:W |  |
| Q51 | f→j | bdj/ace;G | B:W |  |
| Q52 | b→c | cdf/aeg;G | Q18[IC] | 선택 |
| Q52 | bf→fj | dfj/aeg;G | U08[IC] |  |
| Q52 | d→h | bfh/aeg;G | Q16[IC] |  |
| Q52 | f→c | bcd/aeg;G | B:D |  |
| Q52 | f→i | bdi/aeg;G | B:W |  |
| Q52 | f→j | bdj/aeg;G | B:W |  |
| Q53 | b→c | cdf/aeh;G | Q21[IC] | 선택 |
| Q53 | bf→cg | cdg/aeh;G | B:W |  |
| Q53 | bf→fj | dfj/aeh;G | Q21[HC] |  |
| Q53 | f→c | bcd/aeh;G | B:W |  |
| Q53 | f→g | bdg/aeh;G | B:W |  |
| Q53 | f→i | bdi/aeh;G | B:W |  |
| Q53 | f→j | bdj/aeh;G | B:W |  |
| Q54 | b→a | adf/ceh;G | F54[HC] |  |
| Q54 | bf→fj | dfj/ceh;G | Q34[HC] | 선택 |
| Q54 | d→a | abf/ceh;G | 즉시 eh⇒b |  |
| Q54 | f→g | bdg/ceh;G | B:W |  |
| Q54 | f→i | bdi/ceh;G | B:W |  |
| Q54 | f→j | bdj/ceh;G | B:W |  |
| Q55 | b→a | adf/cei;G | 즉시 ei⇒a |  |
| Q55 | bf→fj | dfj/cei;G | Q49[LC] |  |
| Q55 | d→a | abf/cei;G | 즉시 ei⇒a |  |
| Q55 | d→h | bfh/cei;G | Q46[LC] | 선택 |
| Q55 | f→g | bdg/cei;G | B:W |  |
| Q55 | f→j | bdj/cei;G | B:W |  |
| Q56 | b→a | adf/egi;G | 즉시 ei⇒a |  |
| Q56 | b→c | cdf/egi;G | U15[RC] | 선택 |
| Q56 | bf→fj | dfj/egi;G | Q52[RC] |  |
| Q56 | d→a | abf/egi;G | 즉시 ei⇒a |  |
| Q56 | d→h | bfh/egi;G | Q55[RC] |  |
| Q56 | f→c | bcd/egi;G | B:W |  |
| Q56 | f→j | bdj/egi;G | B:W |  |
| Q57 | b→a | adf/ehi;G | 즉시 ei⇒a |  |
| Q57 | b→c | cdf/ehi;G | U01[HC] | 선택 |
| Q57 | bf→cg | cdg/ehi;G | B:W |  |
| Q57 | bf→fj | dfj/ehi;G | 즉시 hi⇒j |  |
| Q57 | d→a | abf/ehi;G | 즉시 ei⇒a |  |
| Q57 | f→c | bcd/ehi;G | B:W |  |
| Q57 | f→g | bdg/ehi;G | B:W |  |
| Q57 | f→j | bdj/ehi;G | B:W |  |
| Q58 | b→a | aei/cdf;G | 즉시 cf⇒i |  |
| Q58 | be→eh | ehi/cdf;G | 즉시 cf⇒i |  |
| Q58 | e→a | abi/cdf;G | B:W |  |
| Q58 | e→h | bhi/cdf;G | B:W |  |
| Q58 | ei→ae | abe/cdf;G | Q14[LC] |  |
| Q58 | i→h | beh/cdf;G | Q17[LC] | 선택 |
| Q58 | i→j | bej/cdf;G | Q16[LC] |  |
| Q59 | b→a | aei/dfg;G | F38[RC] |  |
| Q59 | b→c | cei/dfg;G | F67[LC] |  |
| Q59 | be→eh | ehi/dfg;G | U17[RC] | 선택 |
| Q59 | e→a | abi/dfg;G | B:W |  |
| Q59 | e→h | bhi/dfg;G | B:W |  |
| Q59 | ei→ae | abe/dfg;G | U17[LC] |  |
| Q59 | i→h | beh/dfg;G | F38[LC] |  |
| Q59 | i→j | bej/dfg;G | F67[RC] |  |
| Q60 | d→h | egh/abf;G | U02[IC] | 선택 |
| Q60 | de→hi | ghi/abf;G | B:W |  |
| Q60 | e→h | dgh/abf;G | B:W |  |
| Q60 | e→i | dgi/abf;G | B:W |  |
| Q60 | g→c | cde/abf;G | 즉시 ab⇒c |  |
| Q60 | g→j | dej/abf;G | 즉시 bf⇒j |  |
| Q61 | d→h | egh/acf;G | U04[LC] | 선택 |
| Q61 | de→hi | ghi/acf;G | B:W |  |
| Q61 | e→b | bdg/acf;G | B:W |  |
| Q61 | e→h | dgh/acf;G | B:W |  |
| Q61 | e→i | dgi/acf;G | B:W |  |
| Q61 | g→j | dej/acf;G | Q07[LC] |  |
| Q62 | d→a | aeg/bfi;G | Q58[LC] | 선택 |
| Q62 | d→h | egh/bfi;G | Q58[RC] |  |
| Q62 | e→a | adg/bfi;G | B:W |  |
| Q62 | e→h | dgh/bfi;G | B:W |  |
| Q62 | g→c | cde/bfi;G | 즉시 fi⇒c |  |
| Q62 | g→j | dej/bfi;G | 즉시 bf⇒j |  |
| Q63 | d→a | aeg/cfj;G | Q21[LC] | 선택 |
| Q63 | d→h | egh/cfj;G | Q21[RC] |  |
| Q63 | de→ab | abg/cfj;G | B:W |  |
| Q63 | de→hi | ghi/cfj;G | B:W |  |
| Q63 | e→a | adg/cfj;G | B:W |  |
| Q63 | e→b | bdg/cfj;G | B:W |  |
| Q63 | e→h | dgh/cfj;G | B:W |  |
| Q63 | e→i | dgi/cfj;G | B:W |  |

## 정리 30. U와 Q는 모두 무승부다

**증명.** U는 1절에 적힌 두 비패 근거로 무승부다. Q에서 보호할 선수를 하나 고정하자. 자기 차례에는 선택 열의 수를 둔다. Q로 가면 같은 방침을 계속하고, U 또는 B의 D로 가면 그곳의 비패 전략으로 전환한다.

상대 차례에는 3절의 모든 수를 고려한다. Q로 가면 보호 선수의 차례에 같은 방침을 계속한다. U 또는 B의 D라면 기존 비패 전략을 사용한다. 그 밖에는 보호 선수 차례의 증명된 W로 오므로 유한 승리 전략을 사용한다. 따라서 상대의 어떤 선택도 보호 선수의 패배를 강제하지 못한다.

영원히 Q 안에서만 움직이면 어느 수에서도 퇴장이 일어나지 않아 무승부다. Q에서 벗어난 경우에는 이미 증명한 비패 또는 유한 승리가 적용된다. 같은 논증을 어느 색을 보호할 때도 적용할 수 있으므로 Q의 값은 D다. ∎

## 4. 중앙 분할의 기하학적 완전성 표

현재 선수를 흑으로 만들고, 필요하면 좌우 반사하여 흑의 중앙을 e, 회색의 중앙을 f로 둔다. 두 선수는 바깥 여덟 칸 a,b,c,d,g,h,i,j 중 두 칸씩을 더 갖는다. 흑 바깥 쌍을 상하 반사한 쌍보다 사전식으로 작거나 같게 고르면 아래 16행이 전부다.

흑 쌍이 상하 반사에 고정되지 않으면, 남은 여섯 바깥 칸에서 회색 두 칸을 고르는 15가지가 모두 들어 있다. 흑 쌍이 고정되는 ah,bi,cj,dg의 네 행에서는 회색 쌍도 상하 반사한 쌍보다 작거나 같게 골라 9가지씩 남긴다. 이 네 경우 각각 남은 여섯 칸의 쌍 15개 중 반사에 고정된 쌍은 3개이므로 대표 수는 (15+3)/2=9다.

따라서 경우표의 항목은 12×15+4×9=216개이고 중복·누락이 없다. 각 항목은 회색의 바깥 쌍과 구체적인 증명 근거다. 예를 들어 `dg: Q01[I]`는 그 행의 흑과 회색 dfg의 국면을 지정한다. `즉시` 항목은 표시된 쌍과 대상 구슬만으로 확인한다. F,U,Q 항목은 좌표의 대칭 일치만 확인하면 된다.

| 흑 | 회색의 바깥 두 칸 : 증명 근거 | 항목 수 |
|---|---|---:|
| abe | cd: 즉시 ab⇒c; cg: 즉시 ab⇒c; ch: 즉시 ab⇒c; ci: 즉시 ab⇒c; cj: 즉시 ab⇒c; dg: Q01[I]; dh: 즉시 be⇒h; di: 즉시 ae⇒i; dj: U01[I]; gh: 즉시 be⇒h; gi: 즉시 ae⇒i; gj: F39[I]; hi: 즉시 ae⇒i; hj: 즉시 be⇒h; ij: 즉시 ae⇒i | 15 |
| ace | bd: Q04[I]; bg: Q05[I]; bh: F61[I]; bi: 즉시 ae⇒i; bj: Q06[I]; dg: U03[I]; dh: F49[I]; di: 즉시 ae⇒i; dj: U04[I]; gh: Q07[I]; gi: 즉시 ae⇒i; gj: F68[I]; hi: 즉시 ae⇒i; hj: Q08[I]; ij: 즉시 ae⇒i | 15 |
| ade | bc: F02[I]; bg: U05[I]; bh: F17[I]; bi: 즉시 ae⇒i; bj: F18[I]; cg: U06[I]; ch: F19[I]; ci: 즉시 ae⇒i; cj: F20[I]; gh: F62[I]; gi: 즉시 ae⇒i; gj: U07[I]; hi: 즉시 ae⇒i; hj: F21[I]; ij: 즉시 ae⇒i | 15 |
| aeg | bc: Q14[I]; bd: Q15[I]; bh: Q16[I]; bi: 즉시 ae⇒i; bj: Q17[I]; cd: Q18[I]; ch: Q19[I]; ci: 즉시 ae⇒i; cj: Q20[I]; dh: F51[I]; di: 즉시 ae⇒i; dj: U08[I]; hi: 즉시 ae⇒i; hj: U09[I]; ij: 즉시 ae⇒i | 15 |
| aeh | bc: 즉시 eh⇒b; bd: 즉시 eh⇒b; bg: 즉시 eh⇒b; bi: 즉시 ae⇒i; bj: 즉시 eh⇒b; cd: Q21[I]; cg: F52[I]; cj: F60[I]; dg: Q22[I] | 9 |
| aei | bc: F12[I]; bd: Q23[I]; bg: Q24[I]; bh: F63[I]; bj: Q25[I]; cd: Q26[I]; cg: F42[I]; ch: Q27[I]; cj: F70[I]; dg: Q28[I]; dh: F53[I]; dj: Q29[I]; gh: F64[I]; gj: Q30[I]; hj: Q31[I] | 15 |
| aej | bc: F13[I]; bd: Q32[I]; bg: F43[I]; bh: Q33[I]; bi: 즉시 ae⇒i; cd: Q34[I]; cg: Q35[I]; ch: Q36[I]; ci: 즉시 ae⇒i; dg: Q37[I]; dh: F54[I]; di: 즉시 ae⇒i; gh: Q38[I]; gi: 즉시 ae⇒i; hi: 즉시 ae⇒i | 15 |
| bce | ad: 즉시 bc⇒a; ag: 즉시 bc⇒a; ah: 즉시 bc⇒a; ai: 즉시 bc⇒a; aj: 즉시 bc⇒a; dg: Q02[L]; dh: 즉시 be⇒h; di: Q03[L]; dj: U02[L]; gh: 즉시 be⇒h; gi: F41[L]; gj: F40[L]; hi: 즉시 be⇒h; hj: 즉시 be⇒h; ij: F01[L] | 15 |
| bde | ac: F31[I]; ag: U12[I]; ah: 즉시 be⇒h; ai: F32[I]; aj: F33[I]; cg: F57[I]; ch: 즉시 be⇒h; ci: F34[I]; cj: F35[I]; gh: 즉시 be⇒h; gi: U13[I]; gj: U14[I]; hi: 즉시 be⇒h; hj: 즉시 be⇒h; ij: F36[I] | 15 |
| beg | ac: Q51[L]; ad: F58[L]; ah: 즉시 be⇒h; ai: Q55[L]; aj: Q54[L]; cd: Q52[L]; ch: 즉시 be⇒h; ci: F37[L]; cj: Q53[L]; dh: 즉시 be⇒h; di: Q56[L]; dj: U15[L]; hi: 즉시 be⇒h; hj: 즉시 be⇒h; ij: Q57[L] | 15 |
| bei | ac: 즉시 ei⇒a; ad: 즉시 ei⇒a; ag: 즉시 ei⇒a; ah: 즉시 ei⇒a; aj: 즉시 ei⇒a; cd: Q58[I]; cg: F59[I]; cj: F16[I]; dg: Q59[I] | 9 |
| bej | ac: Q50[R]; ad: F56[R]; ag: F48[R]; ah: 즉시 be⇒h; ai: Q46[R]; cd: Q49[R]; cg: Q48[R]; ch: 즉시 be⇒h; ci: Q45[R]; dg: Q47[R]; dh: 즉시 be⇒h; di: Q44[R]; gh: 즉시 be⇒h; gi: F47[R]; hi: 즉시 be⇒h | 15 |
| cde | ab: Q39[L]; ag: F65[L]; ah: F27[L]; ai: F26[L]; aj: F25[L]; bg: F44[L]; bh: F24[L]; bi: F23[L]; bj: F22[L]; gh: Q40[L]; gi: U11[L]; gj: U10[L]; hi: F30[L]; hj: F29[L]; ij: F28[L] | 15 |
| ceg | ab: F03[L]; ad: F50[L]; ah: Q10[L]; ai: Q09[L]; aj: F08[L]; bd: F04[L]; bh: F07[L]; bi: F06[L]; bj: F05[L]; dh: Q12[L]; di: Q11[L]; dj: F09[L]; hi: Q13[L]; hj: F11[L]; ij: F10[L] | 15 |
| cej | ab: F14[L]; ad: F55[L]; ag: F46[L]; ah: Q43[L]; ai: Q42[R]; bd: Q41[L]; bg: F45[L]; bi: F15[L]; dg: F69[L] | 9 |
| deg | ab: Q60[I]; ac: Q61[I]; ah: F66[I]; ai: F67[I]; aj: U16[I]; bc: U17[I]; bi: Q62[I]; bj: F38[I]; cj: Q63[I] | 9 |

## 정리 31. 중앙 분할 S의 강한 해결

S의 1,680개 국면은 W 844개, D 620개, L 216개다. 각 국면의 전략은 위 완전성 표가 가리키는 즉시 퇴장, F의 유한 전략, U의 기존 비패 전략 또는 Q의 선택 수다.

**증명.** 정리 30으로 U·Q의 무승부, 보조정리 29로 F의 유한 승패를 얻었다. 즉시 퇴장은 한 수 승리다. 4절의 각 행은 남은 칸의 두 칸 조합을 모두 나열하며, 모든 항목에 이들 중 하나의 근거가 있으므로 S의 모든 국면이 분류된다.

수를 세려면 각 항목의 전체 국면 사본이 8개인지 4개인지 확인한다. 정규화하기 전 현재 선수의 색 2가지와 그 선수가 점유한 중앙 2가지를 선택한 뒤, 상하 반사에 고정되지 않은 항목은 두 방향을 가지므로 8개다. 두 바깥 쌍 모두 상하 반사에 고정된 항목은 4개다. 이를 표의 증명된 값별로 더하면 위 개수를 얻는다. 이 합산은 이미 증명한 전략의 분류를 세는 것이며, 그 개수를 전략 존재의 근거로 사용하지 않는다.

W/L 전략의 유한 종료는 F의 엄격한 단계 감소와 A·B의 기존 증명에서 따른다. D 전략은 모든 상대 수에 대한 비패를 보장한다. 따라서 S에 대해서는 단순한 초깃값 판정이 아니라 모든 배치·차례의 전략을 갖춘 강한 해결이다. ∎

이 결과를 사용하여 [N의 한 수 환원](NONOWNER_SOLUTION.md)과 [E의 유한 환원](EMPTY_CENTER_SOLUTION.md)을 증명한다. 다섯 부류를 합친 전체 해결은 [COMPLETE_SOLUTION.md](COMPLETE_SOLUTION.md)에 있다.
