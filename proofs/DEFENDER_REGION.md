# 열 가지 자기 구슬 형태를 이용한 비패 전략

이 문서는 보호할 선수를 흑으로 고정한다. 아래의 위치 조건을 만족하는 국면에서 **흑이 패배를 피할 수 있음**을 증명하고, 색을 교환해 같은 논증을 적용하여 남은 네 중앙 한 칸 예외의 무승부를 증명한다. 모든 국면에 곧바로 D를 붙이는 주장이 아니다.

P의 비패 증명에서 사용하는 선행 결과는 [기본 증명](PROOFS.md)의 즉시 퇴장 판정과 중앙 점유 정리, [여섯 승리 전술](DEFENDER_TACTICS.md)이다. 아래에는 필요한 위치 조건과 모든 대응 수가 적혀 있다. 탐색으로 조건을 발견했지만, 증명에는 계산표의 값이나 프로그램의 실행 결과를 사용하지 않는다.

## 1. 보호 조건의 정의

I는 항등, L은 좌우 반사, H는 상하 반사, R은 180도 회전이다. C는 색과 차례를 동시에 교환한다. 이 절의 **보호 조건 P에는 기하 대칭 I,L,H,R만 허용한다**. 색을 임의로 바꾸면 보호할 선수가 달라지므로 C를 P의 정의에 넣지 않는다.

흑의 세 구슬 형태와 회색의 배치·차례가 다음 표의 한 항목에 들어가면 P를 만족한다. 괄호 안 번호는 이후 경우표에서 사용할 이름이다. 빈 칸은 허용되는 배치가 없다는 뜻이다. 여기서 지정하지 않은 기하 대칭 사본도 P에 포함한다.

| 흑의 형태 | 흑 차례에 허용하는 회색 배치 | 회색 차례에 허용하는 회색 배치 |
|---|---|---|
| bcd | egi(P01), eij(P03) | aeg(P00), aej(P02) |
| abe | dfj(P06) | dfg(P04), dfi(P05) |
| ace | bdf(P07), dfg(P09), dfj(P10), fhj(P12) | bdf(P08), dfj(P11) |
| bce | dfg(P14), dfi(P15), dfj(P16) | afg(P13), dij(P17) |
| bdf | egh(P18), egi(P19) | ghi(P20) |
| cdf | abe(P21), abg(P22), aeg(P23), beg(P24), abh(P26), aeh(P27), beh(P29), egh(P30), abj(P35), aej(P36), bej(P37), ehj(P38) | beg(P25), aeh(P28), egh(P31), bei(P32), egi(P33), ehi(P34), ehj(P39), eij(P40) |
| deg | abf(P41), acf(P42), bcf(P44), cfh(P48), bfi(P49), cfj(P52) | acf(P43), bcf(P45), bch(P46), bfh(P47), cfi(P50), bcj(P51), cfj(P53) |
| abh | dfg(P55), dfi(P56) | cdf(P54) |
| bch | deg(P58), egi(P59) | aeg(P57) |
| ceh | afg(P61), dfj(P63), dij(P64) | bdf(P60), dfg(P62) |

구체적인 좌표와 차례를 한 행씩 읽고 싶으면 문서 끝의 65개 국면 표를 사용하면 된다. 둘은 같은 조건을 표현한다. 흑 차례 항목은 37개, 회색 차례 항목은 28개다.

## 2. 대응 표를 읽는 방법

- `P33[H]`는 실제 도착 국면에 H를 적용하면 P33이라는 뜻이다. I이면 변환할 필요가 없다. P로의 이동에는 C를 사용하지 않는다.
- `퇴장 bc⇒a`는 흑이 다음 수에 bc로 회색 a를 퇴장시킨다는 뜻이다.
- `중앙 de→ef`는 흑이 표시된 수로 e,f를 함께 점유하고 회색에게 즉시 퇴장을 허용하지 않음을 뜻한다. f에 회색이 있으면 빈 g로 미는 수이고, f가 비면 단순 이동이다. 다른 중앙 이동도 규칙대로 읽는다. 모서리의 즉시 반격 여부는 기본 정리 4의 네 예외로 확인한다.
- T1–T6는 아래 여섯 **흑 차례 승리 국면**이며 [따름정리 20](DEFENDER_TACTICS.md)으로 이미 증명했다. `T2[R]`는 실제 도착을 R로 바꾸면 T2라는 뜻이다.

| 이름 | 흑 | 회색 |
|---|---|---|
| T1 | ace | bfh |
| T2 | cdf | egj |
| T3 | deg | afh |
| T4 | deg | bfh |
| T5 | deg | cfi |
| T6 | ceh | adf |

## 3. 흑 차례의 선택 수

이 표에서는 흑의 모든 수를 열거할 필요가 없다. 각 위치에서 합법적인 비패 수 하나를 제공하면 된다. 모든 행이 P 안으로 이동한다.

| 국면 | 흑의 선택 수 | 실제 도착 국면 | 도착의 설명 |
|---|---|---|---|
| P01 | b→f | cdf/egi;G | P33[I] |
| P03 | b→f | cdf/eij;G | P40[I] |
| P06 | b→c | ace/dfj;G | P11[I] |
| P07 | c→g | aeg/bdf;G | P25[L] |
| P09 | c→b | abe/dfg;G | P04[I] |
| P10 | c→g | aeg/dfj;G | P31[L] |
| P12 | c→g | aeg/fhj;G | P39[L] |
| P14 | bc→ab | abe/dfg;G | P04[I] |
| P15 | bc→ab | abe/dfi;G | P05[I] |
| P16 | b→a | ace/dfj;G | P11[I] |
| P18 | b→c | cdf/egh;G | P31[I] |
| P19 | b→c | cdf/egi;G | P33[I] |
| P21 | c→g | dfg/abe;G | P45[L] |
| P22 | cf→fi | dfi/abg;G | P20[H] |
| P23 | f→b | bcd/aeg;G | P00[I] |
| P24 | d→a | acf/beg;G | P08[L] |
| P26 | c→g | dfg/abh;G | P51[L] |
| P27 | c→g | dfg/aeh;G | P53[L] |
| P29 | c→g | dfg/beh;G | P50[R] |
| P30 | d→a | acf/egh;G | P11[L] |
| P35 | c→g | dfg/abj;G | P46[L] |
| P36 | f→b | bcd/aej;G | P02[I] |
| P37 | c→g | dfg/bej;G | P47[L] |
| P38 | c→g | dfg/ehj;G | P43[R] |
| P41 | d→h | egh/abf;G | P40[R] |
| P42 | d→h | egh/acf;G | P39[R] |
| P44 | d→h | egh/bcf;G | P34[R] |
| P48 | de→ab | abg/cfh;G | P02[L] |
| P49 | d→h | egh/bfi;G | P32[R] |
| P52 | d→h | egh/cfj;G | P28[R] |
| P55 | h→e | abe/dfg;G | P04[I] |
| P56 | h→e | abe/dfi;G | P05[I] |
| P58 | b→f | cfh/deg;G | P62[R] |
| P59 | b→f | cfh/egi;G | P60[R] |
| P61 | eh→be | bce/afg;G | P13[I] |
| P63 | e→i | chi/dfj;G | P57[R] |
| P64 | eh→be | bce/dij;G | P17[I] |

## 4. 회색 차례의 모든 합법 수

이번에는 선택한 수만 적어서는 충분하지 않다. 같은 P 번호의 행을 모두 합치면 그 국면에서 회색이 둘 수 있는 수를 빠짐없이 얻는다. 합계는 180개다. 쉼표로 묶은 수는 동일한 설명으로 처리한다.

각 국면에서 회색의 단독 구슬·인접한 구슬 쌍·세 구슬 직선을 고르고 여섯 방향을 적용하면 목록의 완전성을 확인할 수 있다. 표의 이동은 한 칸 이동이며, 밀기는 인라인만 가능하다. 뒤에서 중앙을 확보할 때 원래 회색 구슬이 이동한 자리까지 반영해야 한다. P를 유지하는 수는 59개이고, 흑의 즉시 퇴장을 허용하는 수는 78개, 안전한 중앙 확보를 허용하는 수는 34개, T1–T6로 가는 수는 9개다.

| 국면 | 회색의 수 | 그 뒤 흑의 대응 또는 도착 |
|---|---|---|
| P00 | e→f, e→i, e→h, g→j, g→f | 퇴장 bc⇒a |
| P00 | ae→ei | P01[I] |
| P02 | e→f, e→i, e→h, j→i, j→f, j→g | 퇴장 bc⇒a |
| P02 | ae→ei | P03[I] |
| P04 | d→h | 퇴장 be⇒h |
| P04 | f→j | 중앙 b→f |
| P04 | f→i, fg→ij | 퇴장 ae⇒i |
| P04 | f→c, g→c | 퇴장 ab⇒c |
| P04 | g→j | P06[I] |
| P05 | d→h, f→g, f→j | 퇴장 ae⇒i |
| P05 | f→c, fi→cf | 퇴장 ab⇒c |
| P05 | i→j | P06[I] |
| P05 | i→h | 퇴장 be⇒h |
| P05 | fi→gj | 중앙 b→f |
| P08 | d→h | T1[I] |
| P08 | f→g, f→j | 중앙 c→f |
| P08 | f→i | 퇴장 ae⇒i |
| P08 | bf→fj | P10[I] |
| P11 | d→h | P12[I] |
| P11 | f→g, f→b | 중앙 c→f |
| P11 | f→i, j→i | 퇴장 ae⇒i |
| P11 | j→g | P09[I] |
| P11 | fj→bf | P07[I] |
| P13 | a→d | P14[I] |
| P13 | f→j, f→i, g→j, fg→ij, fg→ef | 퇴장 bc⇒a |
| P17 | d→h, i→h, ij→hi | 퇴장 be⇒h |
| P17 | d→a | 퇴장 bc⇒a |
| P17 | i→f | P16[I] |
| P17 | j→f | P15[I] |
| P17 | j→g | 중앙 b→f |
| P17 | ij→fg | P14[I] |
| P20 | g→j, i→j, hi→ij | 퇴장 bf⇒j |
| P20 | g→c | 중앙 b→e |
| P20 | h→e | P19[I] |
| P20 | i→e | P18[I] |
| P25 | b→a | P23[I] |
| P25 | e→i | 퇴장 cf⇒i |
| P25 | e→h | 중앙 d→e |
| P25 | e→a | P22[I] |
| P25 | g→j | P37[I] |
| P25 | be→eh | P30[I] |
| P28 | a→b | P29[I] |
| P28 | e→i, h→i, ae→ei | 퇴장 cf⇒i |
| P28 | e→b | P26[I] |
| P28 | eh→be | P21[I] |
| P31 | e→i, h→i | 퇴장 cf⇒i |
| P31 | e→a, e→b | 중앙 d→e |
| P31 | g→j | P38[I] |
| P31 | eh→be | P24[I] |
| P32 | b→a, e→h, e→a, be→eh | 퇴장 cf⇒i |
| P32 | i→j | P37[I] |
| P32 | i→h | P29[I] |
| P32 | ei→ae | P21[I] |
| P33 | e→h, e→a, e→b, g→j | 퇴장 cf⇒i |
| P33 | i→j | T2[I] |
| P33 | i→h | P30[I] |
| P33 | ei→ae | P23[I] |
| P34 | e→a, e→b, eh→be, hi→ij | 퇴장 cf⇒i |
| P34 | i→j | P38[I] |
| P34 | ei→ae | P27[I] |
| P39 | e→i, h→i, j→i | 퇴장 cf⇒i |
| P39 | e→a, e→b | 중앙 d→e |
| P39 | j→g | P30[I] |
| P39 | eh→be | P37[I] |
| P40 | e→h, e→a, e→b, j→g, ij→hi | 퇴장 cf⇒i |
| P40 | i→h | P38[I] |
| P40 | ei→ae | P36[I] |
| P43 | a→b | P44[I] |
| P43 | c→b | P41[I] |
| P43 | f→j, f→i, f→b | 중앙 g→f |
| P43 | cf→fi | T4[H] |
| P45 | b→a | P42[I] |
| P45 | f→j, f→i | 중앙 g→f |
| P45 | bc→ab | P41[I] |
| P45 | bf→fj | P52[I] |
| P45 | cf→fi | P49[I] |
| P46 | b→f | P48[I] |
| P46 | b→a, h→i, bc→ab | 중앙 g→f |
| P46 | c→f | T4[I] |
| P47 | b→c | P48[I] |
| P47 | b→a | T3[I] |
| P47 | f→j, f→i, f→c | 중앙 g→f |
| P47 | h→i | P49[I] |
| P47 | bf→fj | P42[H] |
| P50 | c→b | P49[I] |
| P50 | f→j, f→b | 중앙 g→f |
| P50 | i→j | P52[I] |
| P50 | i→h | P48[I] |
| P51 | b→f | P52[I] |
| P51 | b→a, j→i, bc→ab | 중앙 g→f |
| P51 | c→f | T5[H] |
| P51 | j→f | P44[I] |
| P53 | c→b | T5[H] |
| P53 | f→i, f→b | 중앙 g→f |
| P53 | j→i | T5[I] |
| P53 | cf→fi | P44[H] |
| P53 | fj→bf | P44[I] |
| P54 | c→g | P55[I] |
| P54 | d→e, f→g, f→j, f→i, f→e | 퇴장 ab⇒c |
| P54 | cf→gj | 중앙 ab→ef |
| P54 | cf→fi | P56[I] |
| P57 | a→d | P58[I] |
| P57 | e→f, e→i, e→d, g→j, g→f | 퇴장 bc⇒a |
| P57 | ae→ei | P59[I] |
| P60 | b→a | T6[I] |
| P60 | d→a, f→g, f→j, f→i | 퇴장 eh⇒b |
| P60 | bf→fj | P63[I] |
| P62 | d→a | P61[I] |
| P62 | f→j, f→i | 중앙 c→f |
| P62 | f→b | 퇴장 eh⇒b |
| P62 | g→j | P63[I] |
| P62 | fg→ij | P64[I] |

## 정리 21. P 조건에서 흑은 패배를 피할 수 있다

**증명.** 흑 차례이면 3절의 수를 선택한다. 실제 국면이 대표의 반사·회전 사본이면 그 수에도 같은 변환을 적용한다. 표에 의해 P가 유지된다.

회색 차례의 임의의 수는 4절에 있다. P로 가면 같은 전략을 계속한다. 다른 경우에는 표의 즉시 퇴장, 안전한 중앙 점유 또는 T1–T6의 유한 승리 전략으로 전환한다. 따라서 회색의 어떤 선택도 흑의 패배를 강제하지 못한다.

영원히 P 안에서만 두면 어느 행에서도 퇴장이 일어나지 않으므로 무승부다. 승리 전술로 전환한 경우에는 이미 증명한 유한 시간 안에 끝난다. P 내부의 순환을 유한 승리의 근거로 삼지 않는다. ∎

## 따름정리 22. 남은 네 중앙 한 칸 예외는 무승부다

다음 표에서 흑의 비패는 정리 21을 그대로 적용하고, 회색의 비패는 먼저 색·차례 교환 C를 한 뒤 정리 21을 적용한다. C 이후 P에서 보호되는 흑은 원래 국면의 회색이다.

| 원래 국면 | 흑의 비패 근거 | 회색의 비패 근거 |
|---|---|---|
| cdf/abg;B | P22[I] | 먼저 C, 이어 P00[L] |
| cdf/abh;B | P26[I] | 먼저 C, 이어 P54[I] |
| cdf/abj;B | P35[I] | 먼저 C, 이어 P57[L] |
| ceh/dij;B | P64[I] | 먼저 C, 이어 P02[H] |

같은 원래 국면에서 양쪽 모두 패배를 피할 수 있으므로 네 국면은 D다. 이들은 모두 원래 **흑 차례**인 국면을 말하며, 원래 배치에서 회색 차례도 D라는 뜻은 아니다. ∎

## 따름정리 23. 중앙 한 칸 점유자 차례의 완전 분류

기본 문서의 정리 11에 따라 즉시 퇴장 또는 안전한 중앙 확보로 처리되는 2,120개 국면과 16개 예외 유형만 보면 된다. 예외의 여섯 W 유형과 한 L 유형은 이미 증명되었고, 아홉 D 유형은 기본 문서, K·J 영역, 따름정리 22에서 모두 처리했다.

따라서 정확히 한 중앙 칸을 가진 사람이 움직이는 2,240개 국면의 분류는 W 2,160개, D 72개, L 8개다. 이 수는 유형의 대칭 사본을 세어 얻는다. 같은 배치에서 중앙이 없는 선수의 차례, 중앙 분할, 중앙 공백까지 합친 전체 해결은 [COMPLETE_SOLUTION.md](COMPLETE_SOLUTION.md)에 있다.

## 부록. P의 좌표와 차례

이 표는 1절의 조건을 번호 순서로 풀어 쓴 것이다. B는 흑 차례, G는 회색 차례다.

| 번호 | 흑 | 회색 | 차례 |
|---|---|---|---|
| P00 | bcd | aeg | G |
| P01 | bcd | egi | B |
| P02 | bcd | aej | G |
| P03 | bcd | eij | B |
| P04 | abe | dfg | G |
| P05 | abe | dfi | G |
| P06 | abe | dfj | B |
| P07 | ace | bdf | B |
| P08 | ace | bdf | G |
| P09 | ace | dfg | B |
| P10 | ace | dfj | B |
| P11 | ace | dfj | G |
| P12 | ace | fhj | B |
| P13 | bce | afg | G |
| P14 | bce | dfg | B |
| P15 | bce | dfi | B |
| P16 | bce | dfj | B |
| P17 | bce | dij | G |
| P18 | bdf | egh | B |
| P19 | bdf | egi | B |
| P20 | bdf | ghi | G |
| P21 | cdf | abe | B |
| P22 | cdf | abg | B |
| P23 | cdf | aeg | B |
| P24 | cdf | beg | B |
| P25 | cdf | beg | G |
| P26 | cdf | abh | B |
| P27 | cdf | aeh | B |
| P28 | cdf | aeh | G |
| P29 | cdf | beh | B |
| P30 | cdf | egh | B |
| P31 | cdf | egh | G |
| P32 | cdf | bei | G |
| P33 | cdf | egi | G |
| P34 | cdf | ehi | G |
| P35 | cdf | abj | B |
| P36 | cdf | aej | B |
| P37 | cdf | bej | B |
| P38 | cdf | ehj | B |
| P39 | cdf | ehj | G |
| P40 | cdf | eij | G |
| P41 | deg | abf | B |
| P42 | deg | acf | B |
| P43 | deg | acf | G |
| P44 | deg | bcf | B |
| P45 | deg | bcf | G |
| P46 | deg | bch | G |
| P47 | deg | bfh | G |
| P48 | deg | cfh | B |
| P49 | deg | bfi | B |
| P50 | deg | cfi | G |
| P51 | deg | bcj | G |
| P52 | deg | cfj | B |
| P53 | deg | cfj | G |
| P54 | abh | cdf | G |
| P55 | abh | dfg | B |
| P56 | abh | dfi | B |
| P57 | bch | aeg | G |
| P58 | bch | deg | B |
| P59 | bch | egi | B |
| P60 | ceh | bdf | G |
| P61 | ceh | afg | B |
| P62 | ceh | dfg | G |
| P63 | ceh | dfj | B |
| P64 | ceh | dij | B |
