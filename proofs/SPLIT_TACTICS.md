# 중앙을 나누어 가진 경우의 유한 승패 전술

이 문서는 중앙 분할 S에서 즉시 퇴장 이외의 유한 승패 유형 70개를 증명한다. 무승부 유형과 S 전체의 포괄성은 [SPLIT_DRAW_REGION.md](SPLIT_DRAW_REGION.md)에서 이 결과를 사용하여 증명한다.

기본 규칙과 즉시 퇴장은 [기본 증명](PROOFS.md), A·B·S의 정의와 출구의 분류는 [중앙 점유별 환원](CENTER_REDUCTION.md)을 따른다. A의 값은 기본 정리 4, B의 값은 [따름정리 23](DEFENDER_REGION.md)으로 이미 증명했다. 여기서는 그 값들을 기초로 구체적 수와 모든 응수를 확인한다.

## 경우표의 의미

모든 대표의 차례는 흑이다. W 행에는 이기는 수 하나를 제시하고, L 행에는 흑의 모든 합법 수를 제시한다. L 행에서 어느 수를 두어도 도착 국면의 현재 선수인 회색이 이긴다.

`즉시 cf⇒i`는 도착 국면에서 회색이 표시된 쌍으로 상대 구슬을 퇴장시킨다는 뜻이다. `A:L`, `B:W`는 각각 도착이 이미 해결한 A, B 부류이고 그곳의 현재 선수 관점의 값이 L, W라는 뜻이다. B에서는 기본 정리 11의 16개 예외 표를 적용하고, 예외 밖은 W다.

`F03[HC]`는 실제 도착에 상하 반사 H와 색·차례 교환 C를 적용하면 F03이 된다는 뜻이다. I는 항등, L은 좌우 반사, R은 180도 회전이다. 이 참조는 반드시 더 작은 단계의 행으로 향한다. 단계는 증명의 의존 순서이며 최적 종료 거리로 주장하지 않는다.

## 대표 유형

| 이름 | 흑/회색 | 값 | 단계 |
|---|---|---|---:|
| F01 | abf/ehi | L | 1 |
| F02 | ade/bcf | L | 1 |
| F03 | adf/bce | L | 1 |
| F04 | adf/beg | L | 1 |
| F05 | adf/beh | L | 1 |
| F06 | adf/bei | L | 1 |
| F07 | adf/bej | L | 1 |
| F08 | adf/ceh | L | 1 |
| F09 | adf/egh | L | 1 |
| F10 | adf/ehi | L | 1 |
| F11 | adf/ehj | L | 1 |
| F12 | aei/bcf | L | 1 |
| F13 | aej/bcf | L | 1 |
| F14 | afh/bce | L | 1 |
| F15 | afh/bei | L | 1 |
| F16 | bei/cfj | L | 1 |
| F17 | ade/bfh | W | 1 |
| F18 | ade/bfj | W | 1 |
| F19 | ade/cfh | W | 1 |
| F20 | ade/cfj | W | 1 |
| F21 | ade/fhj | W | 1 |
| F22 | afg/beh | W | 1 |
| F23 | afg/bei | W | 1 |
| F24 | afg/bej | W | 1 |
| F25 | afg/ceh | W | 1 |
| F26 | afg/cei | W | 1 |
| F27 | afg/cej | W | 1 |
| F28 | afg/ehi | W | 1 |
| F29 | afg/ehj | W | 1 |
| F30 | afg/eij | W | 1 |
| F31 | bde/acf | W | 1 |
| F32 | bde/afi | W | 1 |
| F33 | bde/afj | W | 1 |
| F34 | bde/cfi | W | 1 |
| F35 | bde/cfj | W | 1 |
| F36 | bde/fij | W | 1 |
| F37 | bdf/aei | W | 1 |
| F38 | deg/bfj | W | 1 |
| F39 | abe/fgj | L | 2 |
| F40 | abf/deh | L | 2 |
| F41 | abf/dei | L | 2 |
| F42 | aei/cfg | L | 2 |
| F43 | aej/bfg | L | 2 |
| F44 | afg/bde | L | 2 |
| F45 | afh/bde | L | 2 |
| F46 | afh/cde | L | 2 |
| F47 | afi/bde | L | 2 |
| F48 | afi/dej | L | 2 |
| F49 | ace/dfh | W | 2 |
| F50 | adf/ceg | W | 2 |
| F51 | aeg/dfh | W | 2 |
| F52 | aeh/cfg | W | 2 |
| F53 | aei/dfh | W | 2 |
| F54 | aej/dfh | W | 2 |
| F55 | afh/ceg | W | 2 |
| F56 | afi/egj | W | 2 |
| F57 | bde/cfg | W | 2 |
| F58 | bdf/ceg | W | 2 |
| F59 | bei/cfg | W | 2 |
| F60 | aeh/cfj | L | 3 |
| F61 | ace/bfh | W | 3 |
| F62 | ade/fgh | W | 3 |
| F63 | aei/bfh | W | 3 |
| F64 | aei/fgh | W | 3 |
| F65 | afg/cde | W | 3 |
| F66 | deg/afh | W | 3 |
| F67 | deg/afi | W | 3 |
| F68 | ace/fgj | L | 4 |
| F69 | afh/deg | L | 4 |
| F70 | aei/cfj | W | 4 |

## 승리 수와 패배 국면의 모든 응수

같은 이름의 L 행을 합치면 그 대표에서 가능한 구슬 이동을 빠짐없이 얻는다. 단독 구슬, 인접한 직선 쌍·세 구슬을 여섯 방향으로 움직여 목록을 확인할 수 있다. 이 목록에 포함된 L 대표에는 모두 적어도 한 수가 있다.

| 이름 | 현재 선수의 수 | 실제 도착 국면 | 도착의 근거 |
|---|---|---|---|
| F01 | a→d | bdf/ehi;G | 즉시 eh⇒b |
| F01 | ab→bc | bcf/ehi;G | 즉시 eh⇒b |
| F01 | b→c | acf/ehi;G | 즉시 ei⇒a |
| F01 | bf→cg | acg/ehi;G | B:W |
| F01 | bf→fj | afj/ehi;G | 즉시 hi⇒j |
| F01 | f→c | abc/ehi;G | B:W |
| F01 | f→g | abg/ehi;G | B:W |
| F01 | f→j | abj/ehi;G | B:W |
| F02 | ae→ei | dei/bcf;G | 즉시 cf⇒i |
| F02 | d→h | aeh/bcf;G | 즉시 bc⇒a |
| F02 | de→ef | aef/bcg;G | A:W |
| F02 | de→hi | ahi/bcf;G | B:W |
| F02 | e→h | adh/bcf;G | B:W |
| F02 | e→i | adi/bcf;G | B:W |
| F03 | d→h | afh/bce;G | 즉시 bc⇒a |
| F03 | f→g | adg/bce;G | B:W |
| F03 | f→i | adi/bce;G | B:W |
| F03 | f→j | adj/bce;G | B:W |
| F04 | d→h | afh/beg;G | 즉시 be⇒h |
| F04 | f→c | acd/beg;G | B:W |
| F04 | f→i | adi/beg;G | B:W |
| F04 | f→j | adj/beg;G | B:W |
| F05 | f→c | acd/beh;G | B:W |
| F05 | f→g | adg/beh;G | B:W |
| F05 | f→i | adi/beh;G | B:W |
| F05 | f→j | adj/beh;G | B:W |
| F06 | d→h | afh/bei;G | 즉시 ei⇒a |
| F06 | f→c | acd/bei;G | B:W |
| F06 | f→g | adg/bei;G | B:W |
| F06 | f→j | adj/bei;G | B:W |
| F07 | d→h | afh/bej;G | 즉시 be⇒h |
| F07 | f→c | acd/bej;G | B:W |
| F07 | f→g | adg/bej;G | B:W |
| F07 | f→i | adi/bej;G | B:W |
| F08 | a→b | bdf/ceh;G | 즉시 eh⇒b |
| F08 | f→b | abd/ceh;G | B:W |
| F08 | f→g | adg/ceh;G | B:W |
| F08 | f→i | adi/ceh;G | B:W |
| F08 | f→j | adj/ceh;G | B:W |
| F09 | a→b | bdf/egh;G | 즉시 eh⇒b |
| F09 | f→b | abd/egh;G | B:W |
| F09 | f→c | acd/egh;G | B:W |
| F09 | f→i | adi/egh;G | B:W |
| F09 | f→j | adj/egh;G | B:W |
| F10 | a→b | bdf/ehi;G | 즉시 eh⇒b |
| F10 | f→b | abd/ehi;G | B:W |
| F10 | f→c | acd/ehi;G | B:W |
| F10 | f→g | adg/ehi;G | B:W |
| F10 | f→j | adj/ehi;G | B:W |
| F11 | a→b | bdf/ehj;G | 즉시 eh⇒b |
| F11 | f→b | abd/ehj;G | B:W |
| F11 | f→c | acd/ehj;G | B:W |
| F11 | f→g | adg/ehj;G | B:W |
| F11 | f→i | adi/ehj;G | B:W |
| F12 | a→d | dei/bcf;G | 즉시 cf⇒i |
| F12 | ae→dh | dhi/bcf;G | B:W |
| F12 | e→d | adi/bcf;G | B:W |
| F12 | e→h | ahi/bcf;G | B:W |
| F12 | ei→dh | adh/bcf;G | B:W |
| F12 | i→h | aeh/bcf;G | 즉시 bc⇒a |
| F12 | i→j | aej/bcf;G | 즉시 bc⇒a |
| F13 | a→d | dej/bcf;G | 즉시 bf⇒j |
| F13 | ae→dh | dhj/bcf;G | B:W |
| F13 | ae→ei | eij/bcf;G | 즉시 bf⇒j |
| F13 | e→d | adj/bcf;G | B:W |
| F13 | e→h | ahj/bcf;G | B:W |
| F13 | e→i | aij/bcf;G | B:W |
| F13 | j→g | aeg/bcf;G | 즉시 bc⇒a |
| F13 | j→i | aei/bcf;G | 즉시 bc⇒a |
| F14 | a→d | dfh/bce;G | 즉시 be⇒h |
| F14 | f→g | agh/bce;G | B:W |
| F14 | f→i | ahi/bce;G | B:W |
| F14 | f→j | ahj/bce;G | B:W |
| F14 | h→d | adf/bce;G | 즉시 bc⇒a |
| F14 | h→i | afi/bce;G | 즉시 bc⇒a |
| F15 | a→d | dfh/bei;G | 즉시 be⇒h |
| F15 | f→c | ach/bei;G | B:W |
| F15 | f→g | agh/bei;G | B:W |
| F15 | f→j | ahj/bei;G | B:W |
| F15 | h→d | adf/bei;G | 즉시 ei⇒a |
| F16 | b→a | aei/cfj;G | 즉시 cf⇒i |
| F16 | be→ad | adi/cfj;G | B:W |
| F16 | be→eh | ehi/cfj;G | 즉시 cf⇒i |
| F16 | e→a | abi/cfj;G | B:W |
| F16 | e→d | bdi/cfj;G | B:W |
| F16 | e→h | bhi/cfj;G | B:W |
| F16 | ei→ae | abe/cfj;G | 즉시 fj⇒b |
| F16 | ei→dh | bdh/cfj;G | B:W |
| F16 | i→h | beh/cfj;G | 즉시 fj⇒b |
| F17 | de→ef | aef/bgh;G | A:L |
| F18 | de→ef | aef/bgj;G | A:L |
| F19 | de→ef | aef/cgh;G | A:L |
| F20 | de→ef | aef/cgj;G | A:L |
| F21 | de→ef | aef/ghj;G | A:L |
| F22 | fg→ef | aef/bdh;G | A:L |
| F23 | fg→ef | aef/bdi;G | A:L |
| F24 | fg→ef | aef/bdj;G | A:L |
| F25 | fg→ef | aef/cdh;G | A:L |
| F26 | fg→ef | aef/cdi;G | A:L |
| F27 | fg→ef | aef/cdj;G | A:L |
| F28 | fg→ef | aef/dhi;G | A:L |
| F29 | fg→ef | aef/dhj;G | A:L |
| F30 | fg→ef | aef/dij;G | A:L |
| F31 | de→ef | bef/acg;G | A:L |
| F32 | de→ef | bef/agi;G | A:L |
| F33 | de→ef | bef/agj;G | A:L |
| F34 | de→ef | bef/cgi;G | A:L |
| F35 | de→ef | bef/cgj;G | A:L |
| F36 | de→ef | bef/gij;G | A:L |
| F37 | f→c | bcd/aei;G | B:L |
| F38 | de→hi | ghi/bfj;G | B:L |
| F39 | a→d | bde/fgj;G | 즉시 fj⇒b |
| F39 | ab→bc | bce/fgj;G | 즉시 fj⇒b |
| F39 | ae→dh | bdh/fgj;G | B:W |
| F39 | ae→ei | bei/fgj;G | 즉시 fj⇒b |
| F39 | b→c | ace/fgj;G | F21[RC] |
| F39 | be→eh | aeh/fgj;G | F20[RC] |
| F39 | e→d | abd/fgj;G | B:W |
| F39 | e→h | abh/fgj;G | B:W |
| F39 | e→i | abi/fgj;G | B:W |
| F40 | ab→bc | bcf/deh;G | 즉시 eh⇒b |
| F40 | b→c | acf/deh;G | F21[HC] |
| F40 | bf→cg | acg/deh;G | B:W |
| F40 | bf→fj | afj/deh;G | F19[HC] |
| F40 | f→c | abc/deh;G | B:W |
| F40 | f→g | abg/deh;G | B:W |
| F40 | f→i | abi/deh;G | B:W |
| F40 | f→j | abj/deh;G | B:W |
| F41 | ab→bc | bcf/dei;G | F36[HC] |
| F41 | b→c | acf/dei;G | 즉시 ei⇒a |
| F41 | bf→cg | acg/dei;G | B:W |
| F41 | bf→fj | afj/dei;G | 즉시 ei⇒a |
| F41 | f→c | abc/dei;G | B:W |
| F41 | f→g | abg/dei;G | B:W |
| F41 | f→j | abj/dei;G | B:W |
| F42 | a→b | bei/cfg;G | 즉시 cf⇒i |
| F42 | a→d | dei/cfg;G | 즉시 cf⇒i |
| F42 | ae→dh | dhi/cfg;G | B:W |
| F42 | e→b | abi/cfg;G | B:W |
| F42 | e→d | adi/cfg;G | B:W |
| F42 | e→h | ahi/cfg;G | B:W |
| F42 | ei→dh | adh/cfg;G | B:W |
| F42 | i→h | aeh/cfg;G | F20[LC] |
| F42 | i→j | aej/cfg;G | F19[LC] |
| F43 | a→d | dej/bfg;G | 즉시 bf⇒j |
| F43 | ae→dh | dhj/bfg;G | B:W |
| F43 | ae→ei | eij/bfg;G | 즉시 bf⇒j |
| F43 | e→d | adj/bfg;G | B:W |
| F43 | e→h | ahj/bfg;G | B:W |
| F43 | e→i | aij/bfg;G | B:W |
| F43 | j→i | aei/bfg;G | F34[LC] |
| F44 | f→c | acg/bde;G | B:W |
| F44 | f→i | agi/bde;G | B:W |
| F44 | f→j | agj/bde;G | B:W |
| F44 | fg→ij | aij/bde;G | B:W |
| F44 | g→c | acf/bde;G | F31[IC] |
| F44 | g→j | afj/bde;G | F33[IC] |
| F45 | f→c | ach/bde;G | B:W |
| F45 | f→g | agh/bde;G | B:W |
| F45 | f→i | ahi/bde;G | B:W |
| F45 | f→j | ahj/bde;G | B:W |
| F45 | h→i | afi/bde;G | F32[IC] |
| F46 | a→b | bfh/cde;G | F24[LC] |
| F46 | f→b | abh/cde;G | B:W |
| F46 | f→g | agh/cde;G | B:W |
| F46 | f→i | ahi/cde;G | B:W |
| F46 | f→j | ahj/cde;G | B:W |
| F46 | h→i | afi/cde;G | F26[LC] |
| F47 | f→c | aci/bde;G | B:W |
| F47 | f→g | agi/bde;G | B:W |
| F47 | f→j | aij/bde;G | B:W |
| F47 | fi→cf | acf/bde;G | F31[IC] |
| F47 | fi→gj | agj/bde;G | B:W |
| F47 | i→h | afh/bde;G | 즉시 be⇒h |
| F47 | i→j | afj/bde;G | F33[IC] |
| F48 | a→b | bfi/dej;G | F23[RC] |
| F48 | f→b | abi/dej;G | B:W |
| F48 | f→c | aci/dej;G | B:W |
| F48 | f→g | agi/dej;G | B:W |
| F48 | fi→cf | acf/dej;G | F29[RC] |
| F48 | i→h | afh/dej;G | F27[RC] |
| F49 | c→b | abe/dfh;G | F10[HC] |
| F50 | a→b | bdf/ceg;G | F04[LC] |
| F51 | g→c | ace/dfh;G | F11[HC] |
| F52 | eh→be | abe/cfg;G | F02[LC] |
| F53 | a→b | bei/dfh;G | F06[HC] |
| F54 | j→g | aeg/dfh;G | F09[HC] |
| F55 | a→b | bfh/ceg;G | F07[LC] |
| F56 | a→b | bfi/egj;G | F06[RC] |
| F57 | d→a | abe/cfg;G | F02[LC] |
| F58 | d→a | abf/ceg;G | F03[LC] |
| F59 | ei→ae | abe/cfg;G | F02[LC] |
| F60 | a→b | beh/cfj;G | 즉시 fj⇒b |
| F60 | a→d | deh/cfj;G | F52[RC] |
| F60 | ae→ei | ehi/cfj;G | 즉시 cf⇒i |
| F60 | e→b | abh/cfj;G | B:W |
| F60 | e→d | adh/cfj;G | B:W |
| F60 | e→i | ahi/cfj;G | B:W |
| F60 | eh→be | abe/cfj;G | 즉시 fj⇒b |
| F60 | h→d | ade/cfj;G | F52[LC] |
| F60 | h→i | aei/cfj;G | 즉시 cf⇒i |
| F61 | a→d | cde/bfh;G | F48[HC] |
| F62 | ae→ei | dei/fgh;G | F44[HC] |
| F63 | a→d | dei/bfh;G | F47[HC] |
| F64 | a→d | dei/fgh;G | F44[HC] |
| F65 | a→b | bfg/cde;G | F44[LC] |
| F66 | g→c | cde/afh;G | F46[IC] |
| F67 | g→j | dej/afi;G | F48[IC] |
| F68 | a→b | bce/fgj;G | 즉시 fj⇒b |
| F68 | a→d | cde/fgj;G | F62[RC] |
| F68 | ae→dh | cdh/fgj;G | B:W |
| F68 | ae→ei | cei/fgj;G | F17[RC] |
| F68 | c→b | abe/fgj;G | 즉시 fj⇒b |
| F68 | e→b | abc/fgj;G | B:W |
| F68 | e→d | acd/fgj;G | B:W |
| F68 | e→h | ach/fgj;G | B:W |
| F68 | e→i | aci/fgj;G | B:W |
| F69 | a→b | bfh/deg;G | F67[HC] |
| F69 | f→b | abh/deg;G | B:W |
| F69 | f→c | ach/deg;G | B:W |
| F69 | f→i | ahi/deg;G | B:W |
| F69 | f→j | ahj/deg;G | B:W |
| F69 | h→i | afi/deg;G | F67[IC] |
| F70 | i→h | aeh/cfj;G | F60[LC] |

## 보조정리 29. 위 70개 유형의 값

대표 유형 표의 W/L 값은 모든 기하 대칭과 색·차례 교환 사본에서도 성립한다.

**증명.** 단계를 따라 귀납한다. 첫 단계의 W 행은 이미 증명한 A 또는 B의 L 국면으로 간다. 첫 단계의 L 행의 모든 수는 즉시 퇴장을 허용하거나 이미 증명한 A 또는 B의 W 국면으로 간다.

그다음 단계도 W 행의 선택 수는 A·B의 L 또는 앞 단계에서 증명한 L로 가고, L 행의 모든 수는 즉시 퇴장·A·B의 W 또는 앞 단계의 W로 간다. 따라서 표의 판정이 성립한다.

승리를 실현하는 동안 F 참조를 따라갈 때마다 단계가 엄격히 작아진다. 기초에 도달하면 즉시 퇴장하거나 이미 증명한 A·B의 유한 승리 전략으로 전환한다. 따라서 순환을 유한 승리로 취급하지 않으며, 패배 국면에서 상대가 어느 수를 골라도 승리 선수의 전략은 유한하게 끝난다. ∎

이 표는 탐색에서 발견한 수순을 직접 검증할 수 있게 적은 것이다. 증명은 각 실제 도착과 더 작은 단계의 참조로 이루어지며, 탐색 프로그램의 승무패 판정이나 최대 거리 값을 전제로 삼지 않는다. 남은 S 국면에 D를 붙이는 결론은 이 보조정리만으로 나오지 않는다.
