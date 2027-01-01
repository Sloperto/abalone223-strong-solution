# R의 직접 불변영역: 유한 복귀 증명서

[본문](../LEMMA_R_INVARIANT.md)의 보조정리 RI2를 확인하는 부록이다.
보호 선수는 흑이다. I/L/H/R만 쓰며 색 교환은 쓰지 않는다.
즉시 안전한 중앙 확보가 없는 R 및 C1–C3의 국면을 대칭 대표로 전부 나열한다.
각 행은 본문의 최악 응수 여유 최대화 규칙으로 수를 선택하며 동률에서는 도착 국면을 사전식으로 고른다.
`WIN`은 즉시 퇴장 또는 중앙 두 칸 소유, `R무리(n)`은 남는 응수 n개인 R 국면,
`Ci[대칭]`은 본문의 세 연결 국면이다. 회색 응수 열은 모든 서로 다른 합법 도착을 적는다.
이 표는 승무패 정답을 읽어 만든 표가 아니라, 국소 기하 조건으로 선택하고 복귀를 검사한 증거다.
행의 포괄성과 모든 응수의 완전성은 별도 확인 의무다. 자연어 전체의 형식 검증을 주장하지 않는다.

| ID | 국면 | 흑의 선택 | 최소 여유 | 외길 수 | 회색 응수=도착@근거 |
|---|---|---|---|---|---|
| RI001 | abc/deg;B | c→f | 2 | 0 | g→c=abf/cde;B@W0 / g→j=abf/dej;B@W0 / e→h=abf/dgh;B@RⅤ(10) / e→i=abf/dgi;B@RⅤ(8) / d→h=abf/egh;B@RⅡ(2) / de→hi=abf/ghi;B@RⅤ(7) |
| RI002 | abc/dfh;B | b→e | 5 | 0 | f→b=ace/bdh;B@RⅤ(5) / h→i=ace/dfi;B@W0 / f→g=ace/dgh;B@RⅤ(8) / f→i=ace/dhi;B@W0 / f→j=ace/dhj;B@RⅤ(9) |
| RI003 | abc/ehj;B | bc→fg | 1 | 0 | eh→be=afg/bej;B@RⅤ(3) / e→b=afg/bhj;B@RⅤ(7) / h→d=afg/dej;B@RⅤ(1) / e→d=afg/dhj;B@RⅤ(9) / j→i=afg/ehi;B@RⅡ(2) / h→i=afg/eij;B@RⅡ(3) / e→i=afg/hij;B@RⅤ(6) |
| RI004 | abd/fgh;B | a→e | 2 | 0 | g→c=bde/cfh;B@W0 / f→c=bde/cgh;B@W0 / h→i=bde/fgi;B@RⅤ(2) / g→j=bde/fhj;B@W0 / f→i=bde/ghi;B@W0 / f→j=bde/ghj;B@W0 / fg→ij=bde/hij;B@W0 |
| RI005 | abd/fgi;B | b→e | 2 | 0 | fg→bc=ade/bci;B@W0 / f→b=ade/bgi;B@W0 / fi→cf=ade/cfg;B@RⅤ(2) / g→c=ade/cfi;B@W0 / f→c=ade/cgi;B@W0 / i→h=ade/fgh;B@RⅤ(2) / i→j=ade/fgj;B@RⅤ(2) / g→j=ade/fij;B@W0 / f→j=ade/gij;B@W0 |
| RI006 | abd/fhi;B | d→e | WIN | 0 | fi→cf=abe/cfh;B@W0 / f→c=abe/chi;B@W0 / h→d=abe/dfi;B@W0 / i→j=abe/fhj;B@W0 / hi→ij=abe/fij;B@W0 / f→g=abe/ghi;B@W0 / fi→gj=abe/ghj;B@W0 / f→j=abe/hij;B@W0 |
| RI007 | abe/dfg;B | be→eh | 3 | 0 | fg→bc=aeh/bcd;B@W0 / f→b=aeh/bdg;B@W0 / g→c=aeh/cdf;B@RⅤ(3) / f→c=aeh/cdg;B@RⅤ(9) / g→j=aeh/dfj;B@RⅤ(3) / f→i=aeh/dgi;B@W0 / f→j=aeh/dgj;B@RⅤ(9) / fg→ij=aeh/dij;B@W0 |
| RI008 | abe/dfj;B | be→eh | 4 | 0 | fj→bf=aeh/bdf;B@W0 / f→b=aeh/bdj;B@W0 / fj→cg=aeh/cdg;B@RⅤ(9) / f→c=aeh/cdj;B@RⅤ(9) / j→g=aeh/dfg;B@RⅤ(4) / j→i=aeh/dfi;B@W0 / f→g=aeh/dgj;B@RⅤ(9) / f→i=aeh/dij;B@W0 |
| RI009 | abf/deg;B | ab→bc | 2 | 0 | e→a=bcf/adg;B@W0 / d→a=bcf/aeg;B@W0 / g→j=bcf/dej;B@W0 / e→h=bcf/dgh;B@RⅤ(10) / e→i=bcf/dgi;B@W0 / d→h=bcf/egh;B@RⅡ(2) / de→hi=bcf/ghi;B@W0 |
| RI010 | abf/egh;B | b→c | 2 | 0 | eh→be=acf/beg;B@RⅤ(2) / e→b=acf/bgh;B@RⅤ(6) / h→d=acf/deg;B@RⅤ(3) / e→d=acf/dgh;B@RⅤ(9) / h→i=acf/egi;B@W0 / g→j=acf/ehj;B@RⅤ(3) / e→i=acf/ghi;B@W0 |
| RI011 | abf/egi;B | ab→bc | 2 | 0 | ei→ae=bcf/aeg;B@W0 / e→a=bcf/agi;B@W0 / ei→dh=bcf/dgh;B@RⅤ(10) / e→d=bcf/dgi;B@W0 / i→h=bcf/egh;B@RⅡ(2) / i→j=bcf/egj;B@W0 / g→j=bcf/eij;B@W0 / e→h=bcf/ghi;B@W0 |
| RI012 | abg/dfh;B | b→e | 6 | 0 | f→b=aeg/bdh;B@RⅤ(6) / f→c=aeg/cdh;B@RⅤ(8) / h→i=aeg/dfi;B@W0 / f→i=aeg/dhi;B@W0 / f→j=aeg/dhj;B@RⅤ(8) |
| RI013 | abg/dfi;B | b→e | 2 | 0 | f→b=aeg/bdi;B@W0 / fi→cf=aeg/cdf;B@RⅤ(3) / f→c=aeg/cdi;B@W0 / i→h=aeg/dfh;B@RⅤ(4) / i→j=aeg/dfj;B@RⅤ(2) / f→j=aeg/dij;B@W0 / d→h=aeg/fhi;B@W0 |
| RI014 | abg/fhi;B | b→e | 3 | 0 | f→b=aeg/bhi;B@W0 / fi→cf=aeg/cfh;B@RⅤ(4) / f→c=aeg/chi;B@W0 / h→d=aeg/dfi;B@W0 / i→j=aeg/fhj;B@RⅤ(3) / hi→ij=aeg/fij;B@W0 / f→j=aeg/hij;B@W0 |
| RI015 | abg/fhj;B | b→e | 2 | 0 | fj→bf=aeg/bfh;B@RⅤ(3) / f→b=aeg/bhj;B@RⅤ(7) / f→c=aeg/chj;B@RⅤ(9) / h→d=aeg/dfj;B@RⅤ(2) / j→i=aeg/fhi;B@W0 / h→i=aeg/fij;B@W0 / f→i=aeg/hij;B@W0 |
| RI016 | abg/fij;B | b→e | 3 | 0 | fj→bf=aeg/bfi;B@W0 / f→b=aeg/bij;B@W0 / fi→cf=aeg/cfj;B@RⅤ(4) / f→c=aeg/cij;B@W0 / ij→hi=aeg/fhi;B@W0 / i→h=aeg/fhj;B@RⅤ(3) |
| RI017 | abh/dfg;B | b→e | 3 | 0 | fg→bc=aeh/bcd;B@W0 / f→b=aeh/bdg;B@W0 / g→c=aeh/cdf;B@RⅤ(3) / f→c=aeh/cdg;B@RⅤ(9) / g→j=aeh/dfj;B@RⅤ(3) / f→i=aeh/dgi;B@W0 / f→j=aeh/dgj;B@RⅤ(9) / fg→ij=aeh/dij;B@W0 |
| RI018 | abh/dfi;B | b→e | 3 | 0 | f→b=aeh/bdi;B@W0 / fi→cf=aeh/cdf;B@RⅤ(3) / f→c=aeh/cdi;B@W0 / i→j=aeh/dfj;B@RⅤ(3) / f→g=aeh/dgi;B@W0 / fi→gj=aeh/dgj;B@RⅤ(9) / f→j=aeh/dij;B@W0 |
| RI019 | abi/deg;B | i→f | 2 | 0 | g→c=abf/cde;B@W0 / g→j=abf/dej;B@W0 / e→h=abf/dgh;B@RⅤ(10) / e→i=abf/dgi;B@RⅤ(8) / d→h=abf/egh;B@RⅡ(2) / de→hi=abf/ghi;B@RⅤ(7) |
| RI020 | abi/dfg;B | a→e | 3 | 0 | d→a=bei/afg;B@W0 / g→c=bei/cdf;B@RⅡ(3) / f→c=bei/cdg;B@RⅤ(11) / g→j=bei/dfj;B@RⅡ(3) / f→j=bei/dgj;B@RⅤ(11) / d→h=bei/fgh;B@W0 |
| RI021 | abi/dfh;B | i→e | WIN | 0 | f→c=abe/cdh;B@W0 / h→i=abe/dfi;B@W0 / f→g=abe/dgh;B@W0 / f→i=abe/dhi;B@W0 / f→j=abe/dhj;B@W0 |
| RI022 | abi/egj;B | b→f | 8 | 0 | e→b=afi/bgj;B@RⅤ(8) / g→c=afi/cej;B@W0 / e→d=afi/dgj;B@RⅤ(10) / e→h=afi/ghj;B@RⅤ(9) |
| RI023 | abi/fhj;B | ab→de | 2 | 0 | fj→bf=dei/bfh;B@RⅤ(3) / f→b=dei/bhj;B@RⅤ(6) / fj→cg=dei/cgh;B@RⅤ(11) / f→c=dei/chj;B@RⅤ(9) / j→g=dei/fgh;B@RⅤ(2) / f→g=dei/ghj;B@RⅤ(9) |
| RI024 | abj/deg;B | j→f | 2 | 0 | g→c=abf/cde;B@W0 / g→j=abf/dej;B@W0 / e→h=abf/dgh;B@RⅤ(10) / e→i=abf/dgi;B@RⅤ(8) / d→h=abf/egh;B@RⅡ(2) / de→hi=abf/ghi;B@RⅤ(7) |
| RI025 | abj/dfg;B | b→e | 1 | 0 | fg→bc=aej/bcd;B@RⅡ(1) / f→b=aej/bdg;B@RⅤ(6) / g→c=aej/cdf;B@RⅤ(3) / f→c=aej/cdg;B@RⅤ(9) / f→i=aej/dgi;B@W0 / d→h=aej/fgh;B@RⅣ(2) |
| RI026 | abj/dfh;B | b→e | 6 | 0 | f→b=aej/bdh;B@RⅤ(6) / f→c=aej/cdh;B@RⅤ(9) / h→i=aej/dfi;B@W0 / f→g=aej/dgh;B@RⅤ(8) / f→i=aej/dhi;B@W0 |
| RI027 | abj/dfi;B | b→e | 3 | 0 | f→b=aej/bdi;B@W0 / fi→cf=aej/cdf;B@RⅤ(3) / f→c=aej/cdi;B@W0 / i→h=aej/dfh;B@RⅤ(4) / f→g=aej/dgi;B@W0 / d→h=aej/fhi;B@W0 |
| RI028 | abj/fgi;B | ab→de | 1 | 0 | fg→bc=dej/bci;B@RⅤ(5) / f→b=dej/bgi;B@RⅤ(7) / fi→cf=dej/cfg;B@RⅤ(1) / g→c=dej/cfi;B@RⅤ(5) / f→c=dej/cgi;B@RⅤ(9) / i→h=dej/fgh;B@RⅤ(1) |
| RI029 | acd/bfh;B | d→e | 2 | 0 | h→d=ace/bdf;B@RⅤ(2) / h→i=ace/bfi;B@W0 / f→g=ace/bgh;B@RⅤ(6) / f→i=ace/bhi;B@W0 / f→j=ace/bhj;B@RⅤ(7) / bf→fj=ace/fhj;B@RⅤ(3) |
| RI030 | acd/bfj;B | ad→eh | 4 | 0 | b→a=ceh/afj;B@RⅤ(4) / j→g=ceh/bfg;B@W0 / j→i=ceh/bfi;B@W0 / f→g=ceh/bgj;B@W0 / f→i=ceh/bij;B@W0 |
| RI031 | acd/bgh;B | a→e | 1 | 0 | b→a=cde/agh;B@RⅤ(6) / g→f=cde/bfh;B@RⅤ(3) / h→i=cde/bgi;B@RⅤ(7) / g→j=cde/bhj;B@RⅤ(7) / b→f=cde/fgh;B@RⅤ(1) |
| RI032 | acd/bgi;B | d→e | 1 | 1 | i→f=ace/bfg;B@C1[I] / g→f=ace/bfi;B@W0 / i→h=ace/bgh;B@RⅤ(6) / i→j=ace/bgj;B@RⅤ(8) / g→j=ace/bij;B@W0 / b→f=ace/fgi;B@W0 |
| RI033 | acd/bgj;B | c→f | 2 | 0 | g→c=adf/bcj;B@RⅡ(2) / j→i=adf/bgi;B@RⅤ(7) / b→c=adf/cgj;B@RⅤ(9) / b→e=adf/egj;B@RⅤ(2) |
| RI034 | acd/bhi;B | d→e | 3 | 0 | h→d=ace/bdi;B@W0 / i→f=ace/bfh;B@RⅤ(3) / i→j=ace/bhj;B@RⅤ(7) / hi→ij=ace/bij;B@W0 / b→f=ace/fhi;B@W0 |
| RI035 | acd/bhj;B | d→e | 3 | 0 | h→d=ace/bdj;B@RⅤ(6) / j→f=ace/bfh;B@RⅤ(3) / j→g=ace/bgh;B@RⅤ(6) / j→i=ace/bhi;B@W0 / h→i=ace/bij;B@W0 / b→f=ace/fhj;B@RⅤ(3) |
| RI036 | acd/bij;B | d→e | 1 | 1 | ij→fg=ace/bfg;B@C1[I] / j→f=ace/bfi;B@W0 / i→f=ace/bfj;B@RⅤ(3) / j→g=ace/bgi;B@W0 / ij→hi=ace/bhi;B@W0 / i→h=ace/bhj;B@RⅤ(7) / b→f=ace/fij;B@W0 |
| RI037 | acd/fhj;B | a→e | 1 | 0 | fj→bf=cde/bfh;B@RⅤ(3) / f→b=cde/bhj;B@RⅤ(7) / j→g=cde/fgh;B@RⅤ(1) / j→i=cde/fhi;B@RⅡ(3) / h→i=cde/fij;B@RⅡ(2) / f→g=cde/ghj;B@RⅤ(9) / f→i=cde/hij;B@RⅤ(6) |
| RI038 | acd/ghi;B | ad→be | 5 | 0 | h→d=bce/dgi;B@RⅤ(8) / i→f=bce/fgh;B@W0 / g→f=bce/fhi;B@W0 / i→j=bce/ghj;B@W0 / hi→ij=bce/gij;B@RⅤ(5) / g→j=bce/hij;B@W0 |
| RI039 | acd/ghj;B | ad→be | 5 | 0 | h→d=bce/dgj;B@RⅤ(10) / j→f=bce/fgh;B@W0 / gj→fi=bce/fhi;B@W0 / g→f=bce/fhj;B@W0 / j→i=bce/ghi;B@W0 / h→i=bce/gij;B@RⅤ(5) |
| RI040 | acd/gij;B | c→f | 2 | 0 | g→c=adf/cij;B@RⅤ(6) / i→e=adf/egj;B@RⅤ(2) / ij→hi=adf/ghi;B@RⅤ(5) / i→h=adf/ghj;B@RⅤ(8) |
| RI041 | acd/hij;B | ad→be | 7 | 0 | h→d=bce/dij;B@RⅤ(7) / ij→fg=bce/fgh;B@W0 / j→f=bce/fhi;B@W0 / i→f=bce/fhj;B@W0 / j→g=bce/ghi;B@W0 |
| RI042 | ace/bdf;B | ae→ei | 2 | 0 | d→a=cei/abf;B@W0 / b→a=cei/adf;B@W0 / f→g=cei/bdg;B@RⅤ(9) / f→j=cei/bdj;B@RⅤ(8) / d→h=cei/bfh;B@RⅤ(2) / bf→fj=cei/dfj;B@RⅤ(4) |
| RI043 | ace/bfg;B | a→d | 1 | 0 | b→a=cde/afg;B@RⅤ(1) / g→j=cde/bfj;B@RⅤ(5) / f→i=cde/bgi;B@RⅤ(7) / f→j=cde/bgj;B@RⅤ(9) / fg→ij=cde/bij;B@RⅤ(5) / bf→fj=cde/fgj;B@RⅤ(1) |
| RI044 | ace/bfh;B | c→g | 2 | 0 | f→c=aeg/bch;B@RⅡ(2) / h→d=aeg/bdf;B@RⅤ(2) / h→i=aeg/bfi;B@W0 / f→i=aeg/bhi;B@W0 / f→j=aeg/bhj;B@RⅤ(7) / b→c=aeg/cfh;B@RⅤ(4) / bf→fj=aeg/fhj;B@RⅤ(3) |
| RI045 | ace/bfj;B | c→g | 2 | 0 | f→c=aeg/bcj;B@RⅡ(2) / j→i=aeg/bfi;B@W0 / f→i=aeg/bij;B@W0 / b→c=aeg/cfj;B@RⅤ(4) |
| RI046 | ace/dfg;B | c→b | 2 | 0 | g→c=abe/cdf;B@W0 / f→c=abe/cdg;B@W0 / g→j=abe/dfj;B@RⅡ(2) / f→i=abe/dgi;B@W0 / f→j=abe/dgj;B@RⅤ(10) / fg→ij=abe/dij;B@W0 / d→h=abe/fgh;B@W0 |
| RI047 | ace/dfh;B | c→b | WIN | 0 | f→c=abe/cdh;B@W0 / h→i=abe/dfi;B@W0 / f→g=abe/dgh;B@W0 / f→i=abe/dhi;B@W0 / f→j=abe/dhj;B@W0 |
| RI048 | ace/dfj;B | c→g | 2 | 0 | fj→bf=aeg/bdf;B@RⅤ(2) / f→b=aeg/bdj;B@RⅤ(6) / f→c=aeg/cdj;B@RⅤ(8) / j→i=aeg/dfi;B@W0 / f→i=aeg/dij;B@W0 / d→h=aeg/fhj;B@RⅤ(3) |
| RI049 | ace/fgh;B | a→d | 1 | 0 | f→b=cde/bgh;B@RⅤ(6) / h→i=cde/fgi;B@RⅡ(1) / g→j=cde/fhj;B@RⅤ(3) / f→i=cde/ghi;B@RⅤ(5) / f→j=cde/ghj;B@RⅤ(9) / fg→ij=cde/hij;B@RⅤ(6) |
| RI050 | ace/fhj;B | c→g | 2 | 0 | fj→bf=aeg/bfh;B@RⅤ(3) / f→b=aeg/bhj;B@RⅤ(7) / f→c=aeg/chj;B@RⅤ(9) / h→d=aeg/dfj;B@RⅤ(2) / j→i=aeg/fhi;B@W0 / h→i=aeg/fij;B@W0 / f→i=aeg/hij;B@W0 |
| RI051 | ach/bdf;B | a→e | 3 | 0 | d→a=ceh/abf;B@W0 / b→a=ceh/adf;B@RⅤ(4) / f→g=ceh/bdg;B@W0 / f→i=ceh/bdi;B@W0 / f→j=ceh/bdj;B@W0 / bf→fj=ceh/dfj;B@RⅤ(3) |
| RI052 | ach/bdg;B | a→e | 3 | 0 | d→a=ceh/abg;B@W0 / b→a=ceh/adg;B@RⅤ(8) / g→f=ceh/bdf;B@W0 / g→j=ceh/bdj;B@W0 / b→f=ceh/dfg;B@RⅤ(3) |
| RI053 | ach/bdi;B | h→e | 2 | 0 | i→f=ace/bdf;B@RⅤ(2) / i→h=ace/bdh;B@RⅤ(5) / i→j=ace/bdj;B@RⅤ(6) / d→h=ace/bhi;B@W0 / b→f=ace/dfi;B@W0 |
| RI054 | ach/bdj;B | a→e | 3 | 0 | d→a=ceh/abj;B@W0 / b→a=ceh/adj;B@RⅤ(9) / j→f=ceh/bdf;B@W0 / j→g=ceh/bdg;B@W0 / j→i=ceh/bdi;B@W0 / b→f=ceh/dfj;B@RⅤ(3) |
| RI055 | ach/bfj;B | a→e | 4 | 0 | b→a=ceh/afj;B@RⅤ(4) / j→g=ceh/bfg;B@W0 / j→i=ceh/bfi;B@W0 / f→g=ceh/bgj;B@W0 / f→i=ceh/bij;B@W0 |
| RI056 | ach/bgi;B | c→f | 2 | 0 | g→c=afh/bci;B@RⅡ(2) / i→e=afh/beg;B@RⅡ(2) / i→j=afh/bgj;B@RⅤ(8) / g→j=afh/bij;B@RⅡ(2) / b→c=afh/cgi;B@RⅤ(8) / b→e=afh/egi;B@RⅡ(2) |
| RI057 | ach/bgj;B | c→f | 2 | 0 | g→c=afh/bcj;B@RⅡ(2) / j→i=afh/bgi;B@RⅤ(7) / b→c=afh/cgj;B@RⅤ(9) / b→e=afh/egj;B@RⅤ(4) |
| RI058 | ach/dfg;B | a→e | 1 | 0 | d→a=ceh/afg;B@RⅣ(2) / f→b=ceh/bdg;B@W0 / g→j=ceh/dfj;B@RⅤ(3) / f→i=ceh/dgi;B@RⅤ(6) / f→j=ceh/dgj;B@RⅤ(9) / fg→ij=ceh/dij;B@RⅡ(1) |
| RI059 | ach/dfj;B | h→e | 2 | 0 | fj→bf=ace/bdf;B@RⅤ(2) / f→b=ace/bdj;B@RⅤ(6) / j→g=ace/dfg;B@RⅤ(3) / j→i=ace/dfi;B@W0 / f→g=ace/dgj;B@RⅤ(9) / f→i=ace/dij;B@W0 / d→h=ace/fhj;B@RⅤ(3) |
| RI060 | ach/dgi;B | h→e | 3 | 0 | i→f=ace/dfg;B@RⅤ(3) / g→f=ace/dfi;B@W0 / i→h=ace/dgh;B@RⅤ(8) / i→j=ace/dgj;B@RⅤ(9) / g→j=ace/dij;B@W0 / d→h=ace/ghi;B@W0 |
| RI061 | ach/dgj;B | c→f | 4 | 0 | g→c=afh/cdj;B@RⅤ(8) / j→i=afh/dgi;B@RⅤ(7) / d→e=afh/egj;B@RⅤ(4) |
| RI062 | aci/bdf;B | i→e | 2 | 0 | f→g=ace/bdg;B@RⅤ(5) / f→i=ace/bdi;B@W0 / f→j=ace/bdj;B@RⅤ(6) / d→h=ace/bfh;B@RⅤ(3) / bf→fj=ace/dfj;B@RⅤ(2) |
| RI063 | aci/bdg;B | c→f | 3 | 0 | g→c=afi/bcd;B@W0 / g→j=afi/bdj;B@RⅤ(8) / d→e=afi/beg;B@RⅤ(3) / d→h=afi/bgh;B@RⅤ(8) / b→c=afi/cdg;B@W0 / b→e=afi/deg;B@RⅤ(4) |
| RI064 | aci/bdh;B | i→e | 4 | 0 | h→i=ace/bdi;B@W0 / b→f=ace/dfh;B@RⅤ(4) |
| RI065 | aci/bdj;B | a→e | 3 | 0 | d→a=cei/abj;B@W0 / b→a=cei/adj;B@W0 / j→f=cei/bdf;B@RⅤ(3) / j→g=cei/bdg;B@RⅤ(9) / d→h=cei/bhj;B@RⅤ(7) / b→f=cei/dfj;B@RⅤ(4) |
| RI066 | aci/beh;B | i→f | 1 | 1 | h→d=acf/bde;B@C1[L] / e→d=acf/bdh;B@RⅤ(8) / h→i=acf/bei;B@W0 / e→i=acf/bhi;B@W0 |
| RI067 | aci/bej;B | i→f | 2 | 0 | e→d=acf/bdj;B@RⅤ(6) / j→g=acf/beg;B@RⅤ(2) / j→i=acf/bei;B@W0 / e→h=acf/bhj;B@RⅤ(7) / e→i=acf/bij;B@W0 / be→eh=acf/ehj;B@RⅤ(3) |
| RI068 | aci/bhj;B | i→e | 3 | 0 | h→d=ace/bdj;B@RⅤ(6) / j→f=ace/bfh;B@RⅤ(3) / j→g=ace/bgh;B@RⅤ(6) / j→i=ace/bhi;B@W0 / h→i=ace/bij;B@W0 / b→f=ace/fhj;B@RⅤ(3) |
| RI069 | aci/deg;B | i→f | 1 | 1 | e→b=acf/bdg;B@RⅤ(5) / g→j=acf/dej;B@C2[L] / e→h=acf/dgh;B@RⅤ(9) / e→i=acf/dgi;B@W0 / d→h=acf/egh;B@RⅤ(2) / de→hi=acf/ghi;B@W0 |
| RI070 | aci/dfh;B | a→e | 8 | 0 | d→a=cei/afh;B@W0 / f→b=cei/bdh;B@RⅤ(8) / f→g=cei/dgh;B@RⅤ(10) / f→j=cei/dhj;B@RⅤ(9) |
| RI071 | aci/dfj;B | i→e | 2 | 0 | fj→bf=ace/bdf;B@RⅤ(2) / f→b=ace/bdj;B@RⅤ(6) / j→g=ace/dfg;B@RⅤ(3) / j→i=ace/dfi;B@W0 / f→g=ace/dgj;B@RⅤ(9) / f→i=ace/dij;B@W0 / d→h=ace/fhj;B@RⅤ(3) |
| RI072 | aci/dgh;B | i→e | 4 | 0 | g→f=ace/dfh;B@RⅤ(4) / h→i=ace/dgi;B@W0 / g→j=ace/dhj;B@RⅤ(9) |
| RI073 | aci/dhj;B | i→e | 4 | 0 | j→f=ace/dfh;B@RⅤ(4) / j→g=ace/dgh;B@RⅤ(8) / j→i=ace/dhi;B@W0 / h→i=ace/dij;B@W0 |
| RI074 | aci/ehj;B | i→f | 1 | 1 | eh→be=acf/bej;B@RⅤ(3) / e→b=acf/bhj;B@RⅤ(7) / h→d=acf/dej;B@C2[L] / e→d=acf/dhj;B@RⅤ(10) / j→g=acf/egh;B@RⅤ(2) / j→i=acf/ehi;B@W0 / h→i=acf/eij;B@W0 / e→i=acf/hij;B@W0 |
| RI075 | ade/bcg;B | ae→ei | 2 | 0 | bc→ab=dei/abg;B@W0 / b→a=dei/acg;B@W0 / g→f=dei/bcf;B@RⅡ(2) / g→j=dei/bcj;B@RⅤ(6) / c→f=dei/bfg;B@RⅤ(2) / cg→fj=dei/bfj;B@RⅤ(6) / b→f=dei/cfg;B@RⅡ(3) |
| RI076 | ade/bch;B | ae→ei | 2 | 0 | bc→ab=dei/abh;B@W0 / b→a=dei/ach;B@W0 / c→f=dei/bfh;B@RⅤ(3) / c→g=dei/bgh;B@RⅤ(8) / b→f=dei/cfh;B@RⅡ(3) / bc→fg=dei/fgh;B@RⅤ(2) |
| RI077 | ade/bcj;B | ae→ei | 2 | 0 | bc→ab=dei/abj;B@W0 / b→a=dei/acj;B@W0 / j→f=dei/bcf;B@RⅡ(2) / j→g=dei/bcg;B@RⅤ(7) / c→f=dei/bfj;B@RⅤ(6) / c→g=dei/bgj;B@RⅤ(9) / b→f=dei/cfj;B@RⅡ(3) / bc→fg=dei/fgj;B@RⅤ(4) |
| RI078 | ade/bfg;B | ae→ei | 2 | 0 | b→a=dei/afg;B@W0 / g→c=dei/bcf;B@RⅡ(2) / f→c=dei/bcg;B@RⅤ(7) / g→j=dei/bfj;B@RⅤ(6) / f→j=dei/bgj;B@RⅤ(9) / b→c=dei/cfg;B@RⅡ(3) / bf→fj=dei/fgj;B@RⅤ(4) |
| RI079 | ade/cfg;B | e→b | 2 | 0 | fg→ef=abd/cef;B@W0 / f→e=abd/ceg;B@W0 / g→j=abd/cfj;B@W0 / f→i=abd/cgi;B@W0 / f→j=abd/cgj;B@W0 / fg→ij=abd/cij;B@W0 / cf→fi=abd/fgi;B@RⅣ(2) |
| RI080 | ade/fgh;B | ae→ei | 3 | 0 | fg→bc=dei/bch;B@RⅤ(5) / f→b=dei/bgh;B@RⅤ(8) / g→c=dei/cfh;B@RⅡ(3) / f→c=dei/cgh;B@RⅤ(11) / g→j=dei/fhj;B@RⅤ(3) / f→j=dei/ghj;B@RⅤ(9) |
| RI081 | ade/fgj;B | ae→ei | 2 | 0 | fg→bc=dei/bcj;B@RⅤ(6) / fj→bf=dei/bfg;B@RⅤ(2) / f→b=dei/bgj;B@RⅤ(9) / g→c=dei/cfj;B@RⅡ(3) / f→c=dei/cgj;B@RⅤ(12) |
| RI082 | adf/ceg;B | a→b | 8 | 0 | e→a=bdf/acg;B@RⅤ(8) / g→j=bdf/cej;B@W0 / e→h=bdf/cgh;B@RⅤ(10) / e→i=bdf/cgi;B@RⅤ(9) |
| RI083 | adf/cei;B | a→b | 2 | 0 | ei→ae=bdf/ace;B@RⅤ(2) / e→a=bdf/aci;B@RⅤ(7) / i→h=bdf/ceh;B@RⅡ(2) / i→j=bdf/cej;B@W0 / e→h=bdf/chi;B@RⅤ(6) / c→g=bdf/egi;B@RⅤ(3) |
| RI084 | adf/cej;B | d→h | 2 | 0 | e→b=afh/bcj;B@RⅡ(2) / c→b=afh/bej;B@RⅡ(2) / e→d=afh/cdj;B@RⅤ(8) / j→g=afh/ceg;B@RⅤ(4) / j→i=afh/cei;B@RⅡ(2) / e→i=afh/cij;B@RⅡ(2) / c→g=afh/egj;B@RⅤ(4) |
| RI085 | adf/egi;B | a→b | 2 | 0 | ei→ae=bdf/aeg;B@RⅤ(4) / e→a=bdf/agi;B@RⅤ(8) / g→c=bdf/cei;B@RⅤ(2) / i→h=bdf/egh;B@RⅡ(3) / i→j=bdf/egj;B@W0 / g→j=bdf/eij;B@W0 / e→h=bdf/ghi;B@RⅤ(7) |
| RI086 | adf/egj;B | a→b | 3 | 0 | e→a=bdf/agj;B@W0 / g→c=bdf/cej;B@W0 / j→i=bdf/egi;B@RⅤ(3) / e→h=bdf/ghj;B@W0 / e→i=bdf/gij;B@W0 |
| RI087 | adf/eij;B | a→b | 1 | 0 | ei→ae=bdf/aej;B@W0 / e→a=bdf/aij;B@W0 / j→g=bdf/egi;B@RⅤ(3) / ij→hi=bdf/ehi;B@RⅡ(1) / i→h=bdf/ehj;B@W0 / e→h=bdf/hij;B@W0 |
| RI088 | adg/bcf;B | ad→eh | 3 | 0 | bc→ab=egh/abf;B@W0 / b→a=egh/acf;B@RⅤ(3) / f→i=egh/bci;B@W0 / f→j=egh/bcj;B@W0 / cf→fi=egh/bfi;B@W0 / bf→fj=egh/cfj;B@RⅤ(4) |
| RI089 | adg/bci;B | ad→eh | 3 | 0 | bc→ab=egh/abi;B@W0 / b→a=egh/aci;B@RⅤ(7) / i→f=egh/bcf;B@W0 / i→j=egh/bcj;B@W0 / c→f=egh/bfi;B@W0 / b→f=egh/cfi;B@RⅤ(3) |
| RI090 | adg/bcj;B | ad→eh | 4 | 0 | bc→ab=egh/abj;B@W0 / b→a=egh/acj;B@RⅤ(9) / j→f=egh/bcf;B@W0 / j→i=egh/bci;B@W0 / c→f=egh/bfj;B@W0 / b→f=egh/cfj;B@RⅤ(4) |
| RI091 | adg/bfh;B | d→e | 2 | 0 | f→c=aeg/bch;B@RⅡ(2) / h→d=aeg/bdf;B@RⅤ(2) / h→i=aeg/bfi;B@W0 / f→i=aeg/bhi;B@W0 / f→j=aeg/bhj;B@RⅤ(7) / b→c=aeg/cfh;B@RⅤ(4) / bf→fj=aeg/fhj;B@RⅤ(3) |
| RI092 | adg/bfi;B | d→e | 1 | 0 | fi→cf=aeg/bcf;B@RⅡ(1) / f→c=aeg/bci;B@W0 / i→h=aeg/bfh;B@RⅤ(3) / i→j=aeg/bfj;B@RⅤ(3) / f→j=aeg/bij;B@W0 / b→c=aeg/cfi;B@W0 / bf→fj=aeg/fij;B@W0 |
| RI093 | adg/bfj;B | ad→eh | 4 | 0 | b→a=egh/afj;B@RⅤ(4) / f→c=egh/bcj;B@W0 / j→i=egh/bfi;B@W0 / f→i=egh/bij;B@W0 / b→c=egh/cfj;B@RⅤ(4) |
| RI094 | adg/bhi;B | d→e | 3 | 0 | h→d=aeg/bdi;B@W0 / i→f=aeg/bfh;B@RⅤ(3) / i→j=aeg/bhj;B@RⅤ(7) / hi→ij=aeg/bij;B@W0 / b→c=aeg/chi;B@W0 / b→f=aeg/fhi;B@W0 |
| RI095 | adg/bhj;B | d→e | 3 | 0 | h→d=aeg/bdj;B@RⅤ(6) / j→f=aeg/bfh;B@RⅤ(3) / j→i=aeg/bhi;B@W0 / h→i=aeg/bij;B@W0 / b→c=aeg/chj;B@RⅤ(9) / b→f=aeg/fhj;B@RⅤ(3) |
| RI096 | adg/bij;B | d→e | 3 | 0 | j→f=aeg/bfi;B@W0 / i→f=aeg/bfj;B@RⅤ(3) / ij→hi=aeg/bhi;B@W0 / i→h=aeg/bhj;B@RⅤ(7) / b→c=aeg/cij;B@W0 / b→f=aeg/fij;B@W0 |
| RI097 | adg/cfh;B | ad→be | 4 | 0 | h→d=beg/cdf;B@RⅤ(4) / h→i=beg/cfi;B@RⅤ(4) / f→i=beg/chi;B@W0 / f→j=beg/chj;B@W0 / cf→fi=beg/fhi;B@W0 |
| RI098 | adg/cfi;B | d→e | 4 | 0 | f→b=aeg/bci;B@W0 / c→b=aeg/bfi;B@W0 / i→h=aeg/cfh;B@RⅤ(4) / i→j=aeg/cfj;B@RⅤ(4) / f→j=aeg/cij;B@W0 |
| RI099 | adg/cfj;B | d→e | 1 | 0 | fj→bf=aeg/bcf;B@RⅡ(1) / f→b=aeg/bcj;B@RⅡ(2) / c→b=aeg/bfj;B@RⅤ(3) / j→i=aeg/cfi;B@W0 / f→i=aeg/cij;B@W0 / cf→fi=aeg/fij;B@W0 |
| RI100 | adg/chi;B | ad→be | 5 | 0 | h→d=beg/cdi;B@RⅤ(8) / i→f=beg/cfh;B@W0 / i→j=beg/chj;B@W0 / hi→ij=beg/cij;B@RⅤ(5) / c→f=beg/fhi;B@W0 |
| RI101 | adg/chj;B | ad→be | 5 | 0 | h→d=beg/cdj;B@RⅤ(9) / j→f=beg/cfh;B@W0 / j→i=beg/chi;B@W0 / h→i=beg/cij;B@RⅤ(5) / c→f=beg/fhj;B@W0 |
| RI102 | adg/cij;B | d→e | 4 | 0 | c→b=aeg/bij;B@W0 / j→f=aeg/cfi;B@W0 / i→f=aeg/cfj;B@RⅤ(4) / ij→hi=aeg/chi;B@W0 / i→h=aeg/chj;B@RⅤ(9) / c→f=aeg/fij;B@W0 |
| RI103 | adg/fhi;B | d→e | 3 | 0 | f→b=aeg/bhi;B@W0 / fi→cf=aeg/cfh;B@RⅤ(4) / f→c=aeg/chi;B@W0 / h→d=aeg/dfi;B@W0 / i→j=aeg/fhj;B@RⅤ(3) / hi→ij=aeg/fij;B@W0 / f→j=aeg/hij;B@W0 |
| RI104 | adg/fhj;B | d→e | 2 | 0 | fj→bf=aeg/bfh;B@RⅤ(3) / f→b=aeg/bhj;B@RⅤ(7) / f→c=aeg/chj;B@RⅤ(9) / h→d=aeg/dfj;B@RⅤ(2) / j→i=aeg/fhi;B@W0 / h→i=aeg/fij;B@W0 / f→i=aeg/hij;B@W0 |
| RI105 | adg/fij;B | d→e | 3 | 0 | fj→bf=aeg/bfi;B@W0 / f→b=aeg/bij;B@W0 / fi→cf=aeg/cfj;B@RⅤ(4) / f→c=aeg/cij;B@W0 / ij→hi=aeg/fhi;B@W0 / i→h=aeg/fhj;B@RⅤ(3) |
| RI106 | adg/hij;B | ad→be | 7 | 0 | h→d=beg/dij;B@RⅤ(7) / j→f=beg/fhi;B@W0 / i→f=beg/fhj;B@W0 |
| RI107 | adh/bfg;B | a→e | 2 | 0 | b→a=deh/afg;B@RⅤ(2) / g→c=deh/bcf;B@W0 / f→c=deh/bcg;B@W0 / g→j=deh/bfj;B@W0 / f→i=deh/bgi;B@W0 / f→j=deh/bgj;B@W0 / fg→ij=deh/bij;B@W0 / b→c=deh/cfg;B@RⅤ(2) / bf→fj=deh/fgj;B@RⅤ(2) |
| RI108 | adh/bfi;B | d→e | WIN | 0 | fi→cf=aeh/bcf;B@W0 / f→c=aeh/bci;B@W0 / i→j=aeh/bfj;B@W0 / f→g=aeh/bgi;B@W0 / fi→gj=aeh/bgj;B@W0 / f→j=aeh/bij;B@W0 / b→c=aeh/cfi;B@W0 / bf→cg=aeh/cgi;B@W0 / bf→fj=aeh/fij;B@W0 |
| RI109 | adh/bfj;B | a→e | 3 | 0 | b→a=deh/afj;B@RⅤ(3) / fj→cg=deh/bcg;B@W0 / f→c=deh/bcj;B@W0 / j→g=deh/bfg;B@W0 / j→i=deh/bfi;B@W0 / f→g=deh/bgj;B@W0 / f→i=deh/bij;B@W0 / b→c=deh/cfj;B@RⅤ(3) / bf→cg=deh/cgj;B@RⅤ(10) |
| RI110 | adh/bgi;B | d→e | WIN | 0 | g→c=aeh/bci;B@W0 / i→f=aeh/bfg;B@W0 / g→f=aeh/bfi;B@W0 / i→j=aeh/bgj;B@W0 / g→j=aeh/bij;B@W0 / b→c=aeh/cgi;B@W0 / b→f=aeh/fgi;B@W0 |
| RI111 | adh/bgj;B | d→e | 4 | 0 | gj→cf=aeh/bcf;B@W0 / g→c=aeh/bcj;B@W0 / j→f=aeh/bfg;B@W0 / gj→fi=aeh/bfi;B@W0 / g→f=aeh/bfj;B@W0 / j→i=aeh/bgi;B@W0 / b→c=aeh/cgj;B@RⅤ(12) / b→f=aeh/fgj;B@RⅣ(4) |
| RI112 | adh/cfg;B | h→e | 1 | 0 | f→b=ade/bcg;B@RⅡ(1) / c→b=ade/bfg;B@RⅤ(1) / g→j=ade/cfj;B@RⅤ(3) / f→i=ade/cgi;B@W0 / f→j=ade/cgj;B@RⅤ(10) / fg→ij=ade/cij;B@W0 / cf→fi=ade/fgi;B@W0 |
| RI113 | adh/cfj;B | d→e | 4 | 0 | fj→bf=aeh/bcf;B@W0 / f→b=aeh/bcj;B@W0 / c→b=aeh/bfj;B@W0 / j→g=aeh/cfg;B@RⅣ(4) / j→i=aeh/cfi;B@W0 / f→g=aeh/cgj;B@RⅤ(12) / f→i=aeh/cij;B@W0 / c→g=aeh/fgj;B@RⅣ(4) / cf→fi=aeh/fij;B@W0 |
| RI114 | adh/cgj;B | h→e | 2 | 0 | cg→bf=ade/bfj;B@RⅤ(4) / c→b=ade/bgj;B@RⅤ(7) / j→f=ade/cfg;B@RⅤ(2) / gj→fi=ade/cfi;B@W0 / g→f=ade/cfj;B@RⅤ(3) / j→i=ade/cgi;B@W0 / c→f=ade/fgj;B@RⅤ(2) |
| RI115 | adi/bcg;B | a→e | 2 | 0 | bc→ab=dei/abg;B@W0 / b→a=dei/acg;B@W0 / g→f=dei/bcf;B@RⅡ(2) / g→j=dei/bcj;B@RⅤ(6) / c→f=dei/bfg;B@RⅤ(2) / cg→fj=dei/bfj;B@RⅤ(6) / b→f=dei/cfg;B@RⅡ(3) |
| RI116 | adi/bcj;B | ad→eh | WIN | 0 | bc→ab=ehi/abj;B@W0 / b→a=ehi/acj;B@W0 / j→f=ehi/bcf;B@W0 / j→g=ehi/bcg;B@W0 / c→f=ehi/bfj;B@W0 / c→g=ehi/bgj;B@W0 / b→f=ehi/cfj;B@W0 / bc→fg=ehi/fgj;B@W0 |
| RI117 | adi/bfg;B | a→e | 2 | 0 | b→a=dei/afg;B@W0 / g→c=dei/bcf;B@RⅡ(2) / f→c=dei/bcg;B@RⅤ(7) / g→j=dei/bfj;B@RⅤ(6) / f→j=dei/bgj;B@RⅤ(9) / b→c=dei/cfg;B@RⅡ(3) / bf→fj=dei/fgj;B@RⅤ(4) |
| RI118 | adi/bfh;B | a→e | 3 | 0 | b→a=dei/afh;B@W0 / f→c=dei/bch;B@RⅤ(5) / f→g=dei/bgh;B@RⅤ(8) / f→j=dei/bhj;B@RⅤ(6) / b→c=dei/cfh;B@RⅡ(3) / bf→cg=dei/cgh;B@RⅤ(11) / bf→fj=dei/fhj;B@RⅤ(3) |
| RI119 | adi/bfj;B | ad→eh | WIN | 0 | b→a=ehi/afj;B@W0 / fj→cg=ehi/bcg;B@W0 / f→c=ehi/bcj;B@W0 / j→g=ehi/bfg;B@W0 / f→g=ehi/bgj;B@W0 / b→c=ehi/cfj;B@W0 / bf→cg=ehi/cgj;B@W0 |
| RI120 | adi/bgh;B | a→e | 2 | 0 | b→a=dei/agh;B@W0 / g→c=dei/bch;B@RⅤ(5) / g→f=dei/bfh;B@RⅤ(3) / g→j=dei/bhj;B@RⅤ(6) / b→c=dei/cgh;B@RⅤ(11) / b→f=dei/fgh;B@RⅤ(2) |
| RI121 | adi/bgj;B | ad→eh | WIN | 0 | b→a=ehi/agj;B@W0 / gj→cf=ehi/bcf;B@W0 / g→c=ehi/bcj;B@W0 / j→f=ehi/bfg;B@W0 / g→f=ehi/bfj;B@W0 / b→c=ehi/cgj;B@W0 / b→f=ehi/fgj;B@W0 |
| RI122 | adi/bhj;B | a→e | 3 | 0 | b→a=dei/ahj;B@W0 / j→f=dei/bfh;B@RⅤ(3) / j→g=dei/bgh;B@RⅤ(8) / b→c=dei/chj;B@RⅤ(9) / b→f=dei/fhj;B@RⅤ(3) |
| RI123 | adi/cgh;B | ad→be | 11 | 0 | h→d=bei/cdg;B@RⅤ(11) / g→f=bei/cfh;B@W0 / g→j=bei/chj;B@W0 / c→f=bei/fgh;B@W0 / cg→fj=bei/fhj;B@W0 |
| RI124 | adi/cgj;B | i→f | 7 | 0 | c→b=adf/bgj;B@RⅤ(7) / j→i=adf/cgi;B@RⅤ(9) |
| RI125 | adi/chj;B | ad→be | 9 | 0 | h→d=bei/cdj;B@RⅤ(9) / j→f=bei/cfh;B@W0 / j→g=bei/cgh;B@W0 / c→f=bei/fhj;B@W0 / c→g=bei/ghj;B@W0 |
| RI126 | adi/fgh;B | a→e | 3 | 0 | fg→bc=dei/bch;B@RⅤ(5) / f→b=dei/bgh;B@RⅤ(8) / g→c=dei/cfh;B@RⅡ(3) / f→c=dei/cgh;B@RⅤ(11) / g→j=dei/fhj;B@RⅤ(3) / f→j=dei/ghj;B@RⅤ(9) |
| RI127 | adi/fgj;B | ad→eh | WIN | 0 | fg→ef=dhi/efj;B@W0 / fg→bc=ehi/bcj;B@W0 / fj→bf=ehi/bfg;B@W0 / f→b=ehi/bgj;B@W0 / g→c=ehi/cfj;B@W0 / f→c=ehi/cgj;B@W0 |
| RI128 | adi/fhj;B | i→e | 2 | 0 | fj→bf=ade/bfh;B@RⅤ(2) / f→b=ade/bhj;B@RⅤ(4) / fj→cg=ade/cgh;B@RⅤ(7) / f→c=ade/chj;B@RⅤ(7) / j→g=ade/fgh;B@RⅤ(2) / j→i=ade/fhi;B@W0 / h→i=ade/fij;B@W0 / f→g=ade/ghj;B@RⅤ(7) / f→i=ade/hij;B@W0 |
| RI129 | adi/ghj;B | ad→be | 11 | 0 | gj→cf=bei/cfh;B@W0 / g→c=bei/chj;B@W0 / h→d=bei/dgj;B@RⅤ(11) / j→f=bei/fgh;B@W0 / g→f=bei/fhj;B@W0 |
| RI130 | adj/bcg;B | a→e | 1 | 0 | bc→ab=dej/abg;B@RⅤ(5) / b→a=dej/acg;B@RⅤ(9) / g→f=dej/bcf;B@RⅡ(2) / c→f=dej/bfg;B@RⅡ(1) / b→f=dej/cfg;B@RⅤ(1) |
| RI131 | adj/bci;B | ad→eh | 1 | 1 | bc→ab=ehj/abi;B@W0 / b→a=ehj/aci;B@RⅤ(7) / i→f=ehj/bcf;B@W0 / c→f=ehj/bfi;B@W0 / c→g=ehj/bgi;B@W0 / b→f=ehj/cfi;B@RⅤ(3) / bc→fg=ehj/fgi;B@C1[H] |
| RI132 | adj/bgh;B | d→e | 2 | 0 | g→c=aej/bch;B@RⅡ(2) / h→d=aej/bdg;B@RⅤ(6) / g→f=aej/bfh;B@RⅡ(2) / h→i=aej/bgi;B@W0 / b→c=aej/cgh;B@RⅤ(10) / b→f=aej/fgh;B@RⅣ(2) |
| RI133 | adj/bgi;B | ad→eh | 1 | 1 | b→a=ehj/agi;B@RⅤ(6) / g→c=ehj/bci;B@W0 / i→f=ehj/bfg;B@W0 / g→f=ehj/bfi;B@W0 / b→c=ehj/cgi;B@RⅤ(8) / b→f=ehj/fgi;B@C1[H] |
| RI134 | adj/cfh;B | ad→be | 4 | 0 | h→d=bej/cdf;B@RⅤ(4) / h→i=bej/cfi;B@RⅤ(4) / f→g=bej/cgh;B@W0 / f→i=bej/chi;B@W0 / c→g=bej/fgh;B@W0 / cf→fi=bej/fhi;B@W0 |
| RI135 | adj/cfi;B | d→e | 4 | 0 | f→b=aej/bci;B@W0 / c→b=aej/bfi;B@W0 / i→h=aej/cfh;B@RⅤ(4) / f→g=aej/cgi;B@W0 / c→g=aej/fgi;B@W0 |
| RI136 | adj/cgh;B | ad→be | 9 | 0 | h→d=bej/cdg;B@RⅤ(10) / g→f=bej/cfh;B@W0 / h→i=bej/cgi;B@RⅤ(9) / c→f=bej/fgh;B@W0 |
| RI137 | adj/cgi;B | j→f | 2 | 0 | c→b=adf/bgi;B@RⅤ(7) / i→e=adf/ceg;B@RⅤ(2) / i→h=adf/cgh;B@RⅤ(8) / i→j=adf/cgj;B@RⅤ(9) / g→j=adf/cij;B@RⅤ(6) |
| RI138 | aeg/bcd;B | ae→ei | 3 | 0 | d→a=egi/abc;B@W0 / bc→ab=egi/abd;B@W0 / b→a=egi/acd;B@W0 / d→h=egi/bch;B@RⅤ(6) / c→f=egi/bdf;B@RⅤ(3) / b→f=egi/cdf;B@RⅡ(3) |
| RI139 | aeg/bcf;B | a→d | 1 | 0 | bc→ab=deg/abf;B@RⅤ(1) / b→a=deg/acf;B@RⅤ(2) / f→i=deg/bci;B@RⅤ(5) / f→j=deg/bcj;B@RⅤ(5) / cf→fi=deg/bfi;B@RⅤ(2) / bf→fj=deg/cfj;B@RⅤ(4) |
| RI140 | aeg/bch;B | a→d | 2 | 0 | bc→ab=deg/abh;B@RⅤ(4) / b→a=deg/ach;B@RⅤ(6) / h→i=deg/bci;B@RⅤ(5) / c→f=deg/bfh;B@RⅤ(2) / b→f=deg/cfh;B@RⅤ(3) |
| RI141 | aeg/bcj;B | a→d | 1 | 0 | bc→ab=deg/abj;B@RⅤ(5) / b→a=deg/acj;B@RⅤ(8) / j→f=deg/bcf;B@RⅤ(1) / j→i=deg/bci;B@RⅤ(5) / c→f=deg/bfj;B@RⅤ(4) / b→f=deg/cfj;B@RⅤ(4) |
| RI142 | aeg/bdf;B | g→c | 2 | 0 | f→g=ace/bdg;B@RⅤ(5) / f→i=ace/bdi;B@W0 / f→j=ace/bdj;B@RⅤ(6) / d→h=ace/bfh;B@RⅤ(3) / bf→fj=ace/dfj;B@RⅤ(2) |
| RI143 | aeg/bfh;B | g→c | 2 | 0 | h→d=ace/bdf;B@RⅤ(2) / h→i=ace/bfi;B@W0 / f→g=ace/bgh;B@RⅤ(6) / f→i=ace/bhi;B@W0 / f→j=ace/bhj;B@RⅤ(7) / bf→fj=ace/fhj;B@RⅤ(3) |
| RI144 | aeg/bfj;B | ae→ei | 3 | 0 | b→a=egi/afj;B@W0 / f→c=egi/bcj;B@RⅤ(5) / b→c=egi/cfj;B@RⅡ(3) |
| RI145 | aeg/cdf;B | e→b | 2 | 0 | f→e=abg/cde;B@W0 / f→i=abg/cdi;B@W0 / f→j=abg/cdj;B@W0 / d→e=abg/cef;B@W0 / d→h=abg/cfh;B@W0 / cf→fi=abg/dfi;B@RⅣ(2) |
| RI146 | aeg/cfh;B | a→b | 4 | 0 | h→d=beg/cdf;B@RⅤ(4) / h→i=beg/cfi;B@RⅤ(4) / f→i=beg/chi;B@W0 / f→j=beg/chj;B@W0 / cf→fi=beg/fhi;B@W0 |
| RI147 | aeg/cfj;B | a→d | 1 | 0 | fj→bf=deg/bcf;B@RⅤ(1) / f→b=deg/bcj;B@RⅤ(5) / c→b=deg/bfj;B@RⅤ(4) / j→i=deg/cfi;B@RⅤ(4) / f→i=deg/cij;B@RⅤ(5) / cf→fi=deg/fij;B@RⅤ(1) |
| RI148 | aeg/dfh;B | ae→ei | 8 | 0 | d→a=egi/afh;B@W0 / f→b=egi/bdh;B@RⅤ(9) / f→c=egi/cdh;B@RⅤ(10) / f→j=egi/dhj;B@RⅤ(8) |
| RI149 | aeg/dfj;B | g→c | 2 | 0 | fj→bf=ace/bdf;B@RⅤ(2) / f→b=ace/bdj;B@RⅤ(6) / j→g=ace/dfg;B@RⅤ(3) / j→i=ace/dfi;B@W0 / f→g=ace/dgj;B@RⅤ(9) / f→i=ace/dij;B@W0 / d→h=ace/fhj;B@RⅤ(3) |
| RI150 | aeg/fhj;B | ae→ei | 2 | 0 | fj→bf=egi/bfh;B@RⅤ(2) / f→b=egi/bhj;B@RⅤ(7) / f→c=egi/chj;B@RⅤ(8) / h→d=egi/dfj;B@RⅤ(4) |
| RI151 | aeh/cdf;B | eh→be | 4 | 0 | f→g=abe/cdg;B@W0 / f→i=abe/cdi;B@W0 / f→j=abe/cdj;B@W0 / d→h=abe/cfh;B@W0 / c→g=abe/dfg;B@RⅤ(4) / cf→fi=abe/dfi;B@W0 / cf→gj=abe/dgj;B@RⅤ(10) |
| RI152 | aeh/cdg;B | eh→fi | 9 | 0 | c→b=afi/bdg;B@RⅤ(9) / g→j=afi/cdj;B@W0 / d→e=afi/ceg;B@W0 / d→h=afi/cgh;B@W0 |
| RI153 | aeh/cdj;B | eh→fi | 8 | 0 | c→b=afi/bdj;B@RⅤ(8) / j→g=afi/cdg;B@W0 / d→e=afi/cej;B@W0 / d→h=afi/chj;B@W0 / c→g=afi/dgj;B@RⅤ(10) |
| RI154 | aeh/cfg;B | eh→be | WIN | 0 | fg→ef=abd/cef;B@W0 / g→j=abe/cfj;B@W0 / f→i=abe/cgi;B@W0 / f→j=abe/cgj;B@W0 / fg→ij=abe/cij;B@W0 / cf→fi=abe/fgi;B@W0 |
| RI155 | aeh/cgj;B | e→f | 8 | 0 | c→b=afh/bgj;B@RⅤ(8) / j→i=afh/cgi;B@RⅤ(8) |
| RI156 | aeh/dfg;B | eh→be | 2 | 0 | g→c=abe/cdf;B@W0 / f→c=abe/cdg;B@W0 / g→j=abe/dfj;B@RⅡ(2) / f→i=abe/dgi;B@W0 / f→j=abe/dgj;B@RⅤ(10) / fg→ij=abe/dij;B@W0 / d→h=abe/fgh;B@W0 |
| RI157 | aei/bcg;B | a→d | 2 | 0 | bc→ab=dei/abg;B@W0 / b→a=dei/acg;B@W0 / g→f=dei/bcf;B@RⅡ(2) / g→j=dei/bcj;B@RⅤ(6) / c→f=dei/bfg;B@RⅤ(2) / cg→fj=dei/bfj;B@RⅤ(6) / b→f=dei/cfg;B@RⅡ(3) |
| RI158 | aei/bch;B | a→d | 2 | 0 | bc→ab=dei/abh;B@W0 / b→a=dei/ach;B@W0 / c→f=dei/bfh;B@RⅤ(3) / c→g=dei/bgh;B@RⅤ(8) / b→f=dei/cfh;B@RⅡ(3) / bc→fg=dei/fgh;B@RⅤ(2) |
| RI159 | aei/bcj;B | a→d | 2 | 0 | bc→ab=dei/abj;B@W0 / b→a=dei/acj;B@W0 / j→f=dei/bcf;B@RⅡ(2) / j→g=dei/bcg;B@RⅤ(7) / c→f=dei/bfj;B@RⅤ(6) / c→g=dei/bgj;B@RⅤ(9) / b→f=dei/cfj;B@RⅡ(3) / bc→fg=dei/fgj;B@RⅤ(4) |
| RI160 | aei/bdf;B | i→h | 3 | 0 | f→c=aeh/bcd;B@W0 / f→g=aeh/bdg;B@W0 / f→i=aeh/bdi;B@W0 / f→j=aeh/bdj;B@W0 / b→c=aeh/cdf;B@RⅤ(3) / bf→cg=aeh/cdg;B@RⅤ(9) / bf→fj=aeh/dfj;B@RⅤ(3) |
| RI161 | aei/bfh;B | a→d | 3 | 0 | b→a=dei/afh;B@W0 / f→c=dei/bch;B@RⅤ(5) / f→g=dei/bgh;B@RⅤ(8) / f→j=dei/bhj;B@RⅤ(6) / b→c=dei/cfh;B@RⅡ(3) / bf→cg=dei/cgh;B@RⅤ(11) / bf→fj=dei/fhj;B@RⅤ(3) |
| RI162 | aei/bfj;B | a→d | 2 | 0 | b→a=dei/afj;B@W0 / fj→cg=dei/bcg;B@RⅤ(7) / f→c=dei/bcj;B@RⅤ(6) / j→g=dei/bfg;B@RⅤ(2) / f→g=dei/bgj;B@RⅤ(9) / b→c=dei/cfj;B@RⅡ(3) / bf→cg=dei/cgj;B@RⅤ(12) |
| RI163 | aei/cdf;B | i→h | 4 | 0 | f→b=aeh/bcd;B@W0 / c→b=aeh/bdf;B@W0 / f→g=aeh/cdg;B@RⅤ(9) / f→i=aeh/cdi;B@W0 / f→j=aeh/cdj;B@RⅤ(9) / c→g=aeh/dfg;B@RⅤ(4) / cf→fi=aeh/dfi;B@W0 / cf→gj=aeh/dgj;B@RⅤ(9) |
| RI164 | aei/cfh;B | i→j | 2 | 0 | f→b=aej/bch;B@RⅡ(2) / c→b=aej/bfh;B@RⅡ(2) / h→d=aej/cdf;B@RⅤ(3) / h→i=aej/cfi;B@W0 / f→g=aej/cgh;B@RⅤ(10) / f→i=aej/chi;B@W0 / c→g=aej/fgh;B@RⅣ(2) / cf→fi=aej/fhi;B@W0 |
| RI165 | aei/cfj;B | i→h | 4 | 0 | fj→bf=aeh/bcf;B@W0 / f→b=aeh/bcj;B@W0 / c→b=aeh/bfj;B@W0 / j→g=aeh/cfg;B@RⅣ(4) / j→i=aeh/cfi;B@W0 / f→g=aeh/cgj;B@RⅤ(12) / f→i=aeh/cij;B@W0 / c→g=aeh/fgj;B@RⅣ(4) / cf→fi=aeh/fij;B@W0 |
| RI166 | aei/dfg;B | i→h | 3 | 0 | fg→bc=aeh/bcd;B@W0 / f→b=aeh/bdg;B@W0 / g→c=aeh/cdf;B@RⅤ(3) / f→c=aeh/cdg;B@RⅤ(9) / g→j=aeh/dfj;B@RⅤ(3) / f→i=aeh/dgi;B@W0 / f→j=aeh/dgj;B@RⅤ(9) / fg→ij=aeh/dij;B@W0 |
| RI167 | aei/dfh;B | a→b | WIN | 0 | d→a=bei/afh;B@W0 / f→c=bei/cdh;B@W0 / f→g=bei/dgh;B@W0 / f→j=bei/dhj;B@W0 |
| RI168 | aei/dfj;B | i→h | 4 | 0 | fj→bf=aeh/bdf;B@W0 / f→b=aeh/bdj;B@W0 / fj→cg=aeh/cdg;B@RⅤ(9) / f→c=aeh/cdj;B@RⅤ(9) / j→g=aeh/dfg;B@RⅤ(4) / j→i=aeh/dfi;B@W0 / f→g=aeh/dgj;B@RⅤ(9) / f→i=aeh/dij;B@W0 |
| RI169 | aei/fgj;B | a→d | 2 | 0 | fg→bc=dei/bcj;B@RⅤ(6) / fj→bf=dei/bfg;B@RⅤ(2) / f→b=dei/bgj;B@RⅤ(9) / g→c=dei/cfj;B@RⅡ(3) / f→c=dei/cgj;B@RⅤ(12) |
| RI170 | aei/fhj;B | a→d | 2 | 0 | fj→bf=dei/bfh;B@RⅤ(3) / f→b=dei/bhj;B@RⅤ(6) / fj→cg=dei/cgh;B@RⅤ(11) / f→c=dei/chj;B@RⅤ(9) / j→g=dei/fgh;B@RⅤ(2) / f→g=dei/ghj;B@RⅤ(9) |
| RI171 | aej/bcd;B | ae→ei | 2 | 0 | d→a=eij/abc;B@W0 / bc→ab=eij/abd;B@W0 / b→a=eij/acd;B@W0 / d→h=eij/bch;B@W0 / c→f=eij/bdf;B@RⅡ(2) / c→g=eij/bdg;B@RⅤ(8) / b→f=eij/cdf;B@RⅡ(2) / bc→fg=eij/dfg;B@RⅤ(3) |
| RI172 | aej/bcg;B | a→d | 1 | 0 | bc→ab=dej/abg;B@RⅤ(5) / b→a=dej/acg;B@RⅤ(9) / g→f=dej/bcf;B@RⅡ(2) / c→f=dej/bfg;B@RⅡ(1) / b→f=dej/cfg;B@RⅤ(1) |
| RI173 | aej/bch;B | ae→ei | 7 | 0 | bc→ab=eij/abh;B@W0 / b→a=eij/ach;B@W0 / h→d=eij/bcd;B@RⅤ(7) / c→f=eij/bfh;B@W0 / c→g=eij/bgh;B@W0 / b→f=eij/cfh;B@W0 / bc→fg=eij/fgh;B@W0 |
| RI174 | aej/bdf;B | j→g | 1 | 0 | f→c=aeg/bcd;B@RⅡ(1) / f→i=aeg/bdi;B@W0 / f→j=aeg/bdj;B@RⅤ(6) / d→h=aeg/bfh;B@RⅤ(3) / b→c=aeg/cdf;B@RⅤ(3) / bf→fj=aeg/dfj;B@RⅤ(2) |
| RI175 | aej/bfh;B | j→g | 2 | 0 | f→c=aeg/bch;B@RⅡ(2) / h→d=aeg/bdf;B@RⅤ(2) / h→i=aeg/bfi;B@W0 / f→i=aeg/bhi;B@W0 / f→j=aeg/bhj;B@RⅤ(7) / b→c=aeg/cfh;B@RⅤ(4) / bf→fj=aeg/fhj;B@RⅤ(3) |
| RI176 | aej/cdf;B | e→b | 2 | 0 | f→e=abj/cde;B@W0 / f→g=abj/cdg;B@W0 / f→i=abj/cdi;B@W0 / d→e=abj/cef;B@W0 / d→h=abj/cfh;B@W0 / c→g=abj/dfg;B@RⅣ(2) / cf→fi=abj/dfi;B@RⅣ(2) |
| RI177 | aej/cfg;B | e→b | 1 | 1 | fg→ef=abj/cef;B@W0 / f→e=abj/ceg;B@W0 / f→i=abj/cgi;B@W0 / cf→fi=abj/fgi;B@C3[I] |
| RI178 | aej/cfh;B | a→b | 4 | 0 | h→d=bej/cdf;B@RⅤ(4) / h→i=bej/cfi;B@RⅤ(4) / f→g=bej/cgh;B@W0 / f→i=bej/chi;B@W0 / c→g=bej/fgh;B@W0 / cf→fi=bej/fhi;B@W0 |
| RI179 | aej/dfg;B | ae→ei | 2 | 0 | d→a=eij/afg;B@W0 / fg→bc=eij/bcd;B@RⅤ(7) / f→b=eij/bdg;B@RⅤ(8) / g→c=eij/cdf;B@RⅡ(2) / f→c=eij/cdg;B@RⅤ(10) / d→h=eij/fgh;B@W0 |
| RI180 | aej/dfh;B | ae→ei | WIN | 0 | d→a=eij/afh;B@W0 / f→b=eij/bdh;B@W0 / f→c=eij/cdh;B@W0 / f→g=eij/dgh;B@W0 |
| RI181 | aej/fgh;B | ae→ei | 3 | 0 | fg→ef=dij/efh;B@W0 / fg→bc=eij/bch;B@W0 / f→b=eij/bgh;B@W0 / g→c=eij/cfh;B@W0 / f→c=eij/cgh;B@W0 / h→d=eij/dfg;B@RⅤ(3) |
| RI182 | afg/bce;B | a→d | 1 | 0 | e→a=dfg/abc;B@RⅤ(5) / bc→ab=dfg/abe;B@RⅤ(1) / b→a=dfg/ace;B@RⅤ(2) / e→h=dfg/bch;B@RⅤ(5) / e→i=dfg/bci;B@RⅤ(5) / be→eh=dfg/ceh;B@RⅤ(3) |
| RI183 | afg/cde;B | a→b | 3 | 0 | e→a=bfg/acd;B@RⅤ(9) / d→a=bfg/ace;B@RⅤ(3) / e→h=bfg/cdh;B@RⅤ(11) / e→i=bfg/cdi;B@RⅤ(8) / d→h=bfg/ceh;B@RⅡ(3) / de→hi=bfg/chi;B@RⅤ(5) |
| RI184 | afg/deh;B | fg→ij | 1 | 1 | eh→be=aij/bde;B@C3[R] / e→b=aij/bdh;B@W0 / e→f=aij/dfh;B@W0 / de→ef=aij/efh;B@W0 |
| RI185 | afg/dei;B | a→b | 2 | 0 | ei→ae=bfg/ade;B@RⅤ(4) / e→a=bfg/adi;B@RⅤ(9) / d→a=bfg/aei;B@RⅤ(6) / i→h=bfg/deh;B@RⅡ(3) / i→j=bfg/dej;B@W0 / e→h=bfg/dhi;B@RⅤ(7) / d→h=bfg/ehi;B@RⅡ(2) |
| RI186 | afg/dej;B | a→b | 2 | 0 | e→a=bfg/adj;B@W0 / d→a=bfg/aej;B@W0 / j→i=bfg/dei;B@RⅤ(2) / e→h=bfg/dhj;B@W0 / e→i=bfg/dij;B@W0 / d→h=bfg/ehj;B@W0 / de→hi=bfg/hij;B@W0 |
| RI187 | afh/beg;B | h→i | 2 | 0 | g→c=afi/bce;B@W0 / e→d=afi/bdg;B@RⅤ(9) / g→j=afi/bej;B@RⅤ(2) / e→h=afi/bgh;B@RⅤ(8) / b→c=afi/ceg;B@W0 / be→eh=afi/egh;B@RⅤ(4) |
| RI188 | afh/bej;B | h→i | 2 | 0 | e→d=afi/bdj;B@RⅤ(8) / j→g=afi/beg;B@RⅤ(3) / e→h=afi/bhj;B@RⅤ(7) / b→c=afi/cej;B@W0 / be→eh=afi/ehj;B@RⅤ(2) |
| RI189 | afh/ceg;B | a→b | 8 | 0 | e→a=bfh/acg;B@RⅤ(9) / e→d=bfh/cdg;B@RⅤ(10) / g→j=bfh/cej;B@W0 / e→i=bfh/cgi;B@RⅤ(8) |
| RI190 | afh/cej;B | h→i | 2 | 0 | e→b=afi/bcj;B@W0 / c→b=afi/bej;B@RⅤ(2) / e→d=afi/cdj;B@W0 / j→g=afi/ceg;B@W0 / e→h=afi/chj;B@W0 / c→g=afi/egj;B@RⅤ(4) |
| RI191 | afi/beg;B | i→j | 3 | 0 | g→c=afj/bce;B@W0 / e→d=afj/bdg;B@W0 / e→h=afj/bgh;B@W0 / e→i=afj/bgi;B@W0 / b→c=afj/ceg;B@RⅤ(4) / be→eh=afj/egh;B@RⅤ(3) |
| RI192 | afi/beh;B | i→j | 4 | 0 | h→d=afj/bde;B@W0 / e→d=afj/bdh;B@W0 / h→i=afj/bei;B@W0 / e→i=afj/bhi;B@W0 / b→c=afj/ceh;B@RⅤ(4) |
| RI193 | afi/bej;B | fi→cf | 2 | 0 | e→d=acf/bdj;B@RⅤ(6) / j→g=acf/beg;B@RⅤ(2) / j→i=acf/bei;B@W0 / e→h=acf/bhj;B@RⅤ(7) / e→i=acf/bij;B@W0 / be→eh=acf/ehj;B@RⅤ(3) |
| RI194 | afi/deg;B | a→b | 3 | 0 | e→a=bfi/adg;B@RⅤ(11) / d→a=bfi/aeg;B@RⅡ(3) / g→c=bfi/cde;B@W0 / g→j=bfi/dej;B@W0 / e→h=bfi/dgh;B@RⅤ(11) / d→h=bfi/egh;B@RⅡ(3) |
| RI195 | afi/egh;B | fi→cf | 2 | 0 | eh→be=acf/beg;B@RⅤ(2) / e→b=acf/bgh;B@RⅤ(6) / h→d=acf/deg;B@RⅤ(3) / e→d=acf/dgh;B@RⅤ(9) / h→i=acf/egi;B@W0 / g→j=acf/ehj;B@RⅤ(3) / e→i=acf/ghi;B@W0 |
| RI196 | afi/egj;B | a→b | WIN | 0 | e→a=bfi/agj;B@W0 / g→c=bfi/cej;B@W0 / e→d=bfi/dgj;B@W0 / e→h=bfi/ghj;B@W0 |
| RI197 | afi/ehj;B | a→d | 2 | 0 | e→a=dfi/ahj;B@RⅤ(8) / eh→be=dfi/bej;B@RⅤ(2) / e→b=dfi/bhj;B@RⅤ(7) / j→g=dfi/egh;B@RⅤ(4) |
| RI198 | agh/bdf;B | a→e | 2 | 0 | d→a=egh/abf;B@W0 / b→a=egh/adf;B@RⅤ(4) / f→c=egh/bcd;B@W0 / f→i=egh/bdi;B@W0 / f→j=egh/bdj;B@W0 / b→c=egh/cdf;B@RⅤ(2) / bf→fj=egh/dfj;B@RⅤ(3) |
| RI199 | agh/bdi;B | h→e | 2 | 0 | i→f=aeg/bdf;B@RⅤ(2) / i→h=aeg/bdh;B@RⅤ(6) / i→j=aeg/bdj;B@RⅤ(6) / d→h=aeg/bhi;B@W0 / b→c=aeg/cdi;B@W0 / b→f=aeg/dfi;B@W0 |
| RI200 | agh/bdj;B | a→e | 3 | 0 | d→a=egh/abj;B@W0 / b→a=egh/adj;B@RⅤ(8) / j→f=egh/bdf;B@W0 / j→i=egh/bdi;B@W0 / b→c=egh/cdj;B@RⅤ(8) / b→f=egh/dfj;B@RⅤ(3) |
| RI201 | agh/bfi;B | h→e | 1 | 0 | fi→cf=aeg/bcf;B@RⅡ(1) / f→c=aeg/bci;B@W0 / i→h=aeg/bfh;B@RⅤ(3) / i→j=aeg/bfj;B@RⅤ(3) / f→j=aeg/bij;B@W0 / b→c=aeg/cfi;B@W0 / bf→fj=aeg/fij;B@W0 |
| RI202 | agh/bfj;B | a→e | 4 | 0 | b→a=egh/afj;B@RⅤ(4) / f→c=egh/bcj;B@W0 / j→i=egh/bfi;B@W0 / f→i=egh/bij;B@W0 / b→c=egh/cfj;B@RⅤ(4) |
| RI203 | agh/cdf;B | a→e | 2 | 0 | d→a=egh/acf;B@RⅤ(3) / f→b=egh/bcd;B@W0 / c→b=egh/bdf;B@W0 / f→i=egh/cdi;B@RⅤ(6) / f→j=egh/cdj;B@RⅤ(8) / cf→fi=egh/dfi;B@RⅤ(2) |
| RI204 | agh/cdj;B | g→f | 4 | 0 | c→b=afh/bdj;B@RⅤ(7) / j→g=afh/cdg;B@RⅤ(8) / j→i=afh/cdi;B@RⅤ(7) / d→e=afh/cej;B@RⅤ(4) / c→g=afh/dgj;B@RⅤ(8) |
| RI205 | agh/cfj;B | h→e | 1 | 0 | fj→bf=aeg/bcf;B@RⅡ(1) / f→b=aeg/bcj;B@RⅡ(2) / c→b=aeg/bfj;B@RⅤ(3) / j→i=aeg/cfi;B@W0 / f→i=aeg/cij;B@W0 / cf→fi=aeg/fij;B@W0 |
| RI206 | agi/bdf;B | a→e | 2 | 0 | d→a=egi/abf;B@W0 / b→a=egi/adf;B@W0 / f→c=egi/bcd;B@RⅤ(7) / f→j=egi/bdj;B@RⅤ(8) / d→h=egi/bfh;B@RⅤ(2) / b→c=egi/cdf;B@RⅡ(3) / bf→fj=egi/dfj;B@RⅤ(4) |
| RI207 | agi/bdh;B | i→e | 4 | 0 | h→i=aeg/bdi;B@W0 / b→c=aeg/cdh;B@RⅤ(8) / b→f=aeg/dfh;B@RⅤ(4) |
| RI208 | agi/bdj;B | a→e | 3 | 0 | d→a=egi/abj;B@W0 / b→a=egi/adj;B@W0 / j→f=egi/bdf;B@RⅤ(3) / d→h=egi/bhj;B@RⅤ(7) / b→c=egi/cdj;B@RⅤ(9) / b→f=egi/dfj;B@RⅤ(4) |
| RI209 | agi/beh;B | g→j | 1 | 1 | h→d=aij/bde;B@C3[R] / e→d=aij/bdh;B@W0 / e→f=aij/bfh;B@W0 / b→c=aij/ceh;B@W0 / be→cf=aij/cfh;B@W0 / b→f=aij/efh;B@W0 |
| RI210 | agi/bej;B | i→f | 2 | 0 | e→d=afg/bdj;B@RⅤ(6) / j→i=afg/bei;B@RⅡ(2) / e→h=afg/bhj;B@RⅤ(7) / e→i=afg/bij;B@RⅤ(5) / b→c=afg/cej;B@RⅤ(3) / be→eh=afg/ehj;B@RⅤ(3) |
| RI211 | agi/bfh;B | i→e | 2 | 0 | f→c=aeg/bch;B@RⅡ(2) / h→d=aeg/bdf;B@RⅤ(2) / h→i=aeg/bfi;B@W0 / f→i=aeg/bhi;B@W0 / f→j=aeg/bhj;B@RⅤ(7) / b→c=aeg/cfh;B@RⅤ(4) / bf→fj=aeg/fhj;B@RⅤ(3) |
| RI212 | agi/bfj;B | a→e | 3 | 0 | b→a=egi/afj;B@W0 / f→c=egi/bcj;B@RⅤ(5) / b→c=egi/cfj;B@RⅡ(3) |
| RI213 | agi/bhj;B | i→e | 3 | 0 | h→d=aeg/bdj;B@RⅤ(6) / j→f=aeg/bfh;B@RⅤ(3) / j→i=aeg/bhi;B@W0 / h→i=aeg/bij;B@W0 / b→c=aeg/chj;B@RⅤ(9) / b→f=aeg/fhj;B@RⅤ(3) |
| RI214 | agi/cdh;B | g→f | 9 | 0 | c→b=afi/bdh;B@RⅤ(9) / h→e=afi/cde;B@W0 / d→e=afi/ceh;B@W0 / c→g=afi/dgh;B@RⅤ(10) |
| RI215 | agi/cdj;B | g→f | 8 | 0 | c→b=afi/bdj;B@RⅤ(8) / j→g=afi/cdg;B@W0 / d→e=afi/cej;B@W0 / d→h=afi/chj;B@W0 / c→g=afi/dgj;B@RⅤ(10) |
| RI216 | agi/ceh;B | g→f | 4 | 0 | eh→be=afi/bce;B@W0 / e→b=afi/bch;B@W0 / c→b=afi/beh;B@RⅤ(4) / h→d=afi/cde;B@W0 / e→d=afi/cdh;B@W0 / c→g=afi/egh;B@RⅤ(4) |
| RI217 | agi/cej;B | i→f | 2 | 0 | e→b=afg/bcj;B@RⅡ(2) / c→b=afg/bej;B@RⅤ(3) / e→d=afg/cdj;B@RⅤ(6) / j→i=afg/cei;B@RⅡ(3) / e→h=afg/chj;B@RⅤ(7) / e→i=afg/cij;B@RⅤ(6) |
| RI218 | agi/cfj;B | i→e | 1 | 0 | fj→bf=aeg/bcf;B@RⅡ(1) / f→b=aeg/bcj;B@RⅡ(2) / c→b=aeg/bfj;B@RⅤ(3) / j→i=aeg/cfi;B@W0 / f→i=aeg/cij;B@W0 / cf→fi=aeg/fij;B@W0 |
| RI219 | agi/chj;B | g→f | 7 | 0 | c→b=afi/bhj;B@RⅤ(7) / h→d=afi/cdj;B@W0 / h→e=afi/cej;B@W0 / j→g=afi/cgh;B@W0 / c→g=afi/ghj;B@RⅤ(9) |
| RI220 | agi/deh;B | g→j | 1 | 1 | eh→be=aij/bde;B@C3[R] / e→b=aij/bdh;B@W0 / e→f=aij/dfh;B@W0 / de→ef=aij/efh;B@W0 |
| RI221 | agi/dfh;B | a→e | 8 | 0 | d→a=egi/afh;B@W0 / f→b=egi/bdh;B@RⅤ(9) / f→c=egi/cdh;B@RⅤ(10) / f→j=egi/dhj;B@RⅤ(8) |
| RI222 | agi/dfj;B | i→e | 2 | 0 | fj→bf=aeg/bdf;B@RⅤ(2) / f→b=aeg/bdj;B@RⅤ(6) / f→c=aeg/cdj;B@RⅤ(8) / j→i=aeg/dfi;B@W0 / f→i=aeg/dij;B@W0 / d→h=aeg/fhj;B@RⅤ(3) |
| RI223 | agi/dhj;B | i→e | 4 | 0 | j→f=aeg/dfh;B@RⅤ(4) / j→i=aeg/dhi;B@W0 / h→i=aeg/dij;B@W0 |
| RI224 | agi/ehj;B | i→f | 1 | 0 | eh→be=afg/bej;B@RⅤ(3) / e→b=afg/bhj;B@RⅤ(7) / h→d=afg/dej;B@RⅤ(1) / e→d=afg/dhj;B@RⅤ(9) / j→i=afg/ehi;B@RⅡ(2) / h→i=afg/eij;B@RⅡ(3) / e→i=afg/hij;B@RⅤ(6) |
| RI225 | agi/fhj;B | i→e | 2 | 0 | fj→bf=aeg/bfh;B@RⅤ(3) / f→b=aeg/bhj;B@RⅤ(7) / f→c=aeg/chj;B@RⅤ(9) / h→d=aeg/dfj;B@RⅤ(2) / j→i=aeg/fhi;B@W0 / h→i=aeg/fij;B@W0 / f→i=aeg/hij;B@W0 |
| RI226 | bde/afg;B | be→eh | 1 | 0 | fg→bc=deh/abc;B@W0 / f→b=deh/abg;B@W0 / g→c=deh/acf;B@RⅤ(2) / f→c=deh/acg;B@RⅤ(7) / g→j=deh/afj;B@RⅤ(3) / f→i=deh/agi;B@RⅤ(4) / f→j=deh/agj;B@RⅤ(7) / fg→ij=deh/aij;B@RⅡ(1) / a→b=deh/bfg;B@W0 |
| RI227 | bde/cfg;B | d→a | WIN | 0 | fg→ef=abd/cef;B@W0 / g→j=abe/cfj;B@W0 / f→i=abe/cgi;B@W0 / f→j=abe/cgj;B@W0 / fg→ij=abe/cij;B@W0 / cf→fi=abe/fgi;B@W0 |
| RI228 | bde/fgi;B | b→a | 2 | 0 | fg→bc=ade/bci;B@W0 / f→b=ade/bgi;B@W0 / fi→cf=ade/cfg;B@RⅤ(2) / g→c=ade/cfi;B@W0 / f→c=ade/cgi;B@W0 / i→h=ade/fgh;B@RⅤ(2) / i→j=ade/fgj;B@RⅤ(2) / g→j=ade/fij;B@W0 / f→j=ade/gij;B@W0 |
| RI229 | bde/fgj;B | b→a | 1 | 0 | fg→bc=ade/bcj;B@RⅡ(1) / fj→bf=ade/bfg;B@RⅤ(1) / f→b=ade/bgj;B@RⅤ(7) / g→c=ade/cfj;B@RⅤ(3) / f→c=ade/cgj;B@RⅤ(10) / j→i=ade/fgi;B@W0 / f→i=ade/gij;B@W0 |
| RI230 | bdf/ace;B | bf→fj | 2 | 0 | e→b=dfj/abc;B@W0 / c→b=dfj/abe;B@W0 / e→h=dfj/ach;B@RⅤ(9) / e→i=dfj/aci;B@RⅤ(7) / c→g=dfj/aeg;B@RⅤ(2) / a→b=dfj/bce;B@W0 / ae→ei=dfj/cei;B@RⅤ(3) |
| RI231 | bdf/aeg;B | f→c | 2 | 0 | g→f=bcd/aef;B@W0 / g→j=bcd/aej;B@W0 / e→f=bcd/afg;B@W0 / e→h=bcd/agh;B@W0 / e→i=bcd/agi;B@W0 / ae→ei=bcd/egi;B@RⅣ(2) |
| RI232 | bdf/aeh;B | b→c | 1 | 0 | eh→be=cdf/abe;B@RⅡ(1) / e→b=cdf/abh;B@RⅡ(2) / h→i=cdf/aei;B@W0 / e→i=cdf/ahi;B@W0 / a→b=cdf/beh;B@RⅤ(3) / ae→ei=cdf/ehi;B@W0 |
| RI233 | bdf/aei;B | f→c | WIN | 0 | i→f=bcd/aef;B@W0 / i→h=bcd/aeh;B@W0 / i→j=bcd/aej;B@W0 / e→f=bcd/afi;B@W0 / ei→fj=bcd/afj;B@W0 / e→h=bcd/ahi;B@W0 |
| RI234 | bdf/ceg;B | d→a | WIN | 0 | e→d=abf/cdg;B@W0 / g→j=abf/cej;B@W0 / e→h=abf/cgh;B@W0 / e→i=abf/cgi;B@W0 |
| RI235 | bdf/ceh;B | bf→fj | 2 | 0 | e→a=dfj/ach;B@RⅤ(9) / eh→be=dfj/bce;B@W0 / e→b=dfj/bch;B@W0 / c→b=dfj/beh;B@W0 / h→i=dfj/cei;B@RⅤ(3) / e→i=dfj/chi;B@RⅡ(2) / c→g=dfj/egh;B@RⅤ(3) |
| RI236 | bdf/cei;B | d→h | 2 | 0 | ei→ae=bfh/ace;B@RⅤ(2) / e→a=bfh/aci;B@RⅤ(7) / e→d=bfh/cdi;B@RⅤ(8) / i→j=bfh/cej;B@W0 / c→g=bfh/egi;B@RⅤ(3) |
| RI237 | bdf/egh;B | b→c | 2 | 0 | e→a=cdf/agh;B@RⅤ(8) / eh→be=cdf/beg;B@RⅤ(2) / e→b=cdf/bgh;B@RⅤ(6) / h→i=cdf/egi;B@W0 / g→j=cdf/ehj;B@RⅤ(3) / e→i=cdf/ghi;B@W0 |
| RI238 | bdf/egi;B | d→h | 2 | 0 | ei→ae=bfh/aeg;B@RⅤ(4) / e→a=bfh/agi;B@RⅤ(8) / g→c=bfh/cei;B@RⅤ(2) / e→d=bfh/dgi;B@RⅤ(9) / i→j=bfh/egj;B@W0 / g→j=bfh/eij;B@W0 |
| RI239 | bdf/ehi;B | b→c | 3 | 0 | ei→ae=cdf/aeh;B@RⅤ(4) / e→a=cdf/ahi;B@W0 / eh→be=cdf/bei;B@W0 / e→b=cdf/bhi;B@W0 / i→j=cdf/ehj;B@RⅤ(3) / hi→ij=cdf/eij;B@W0 |
| RI240 | bdg/ace;B | g→f | 2 | 0 | e→h=bdf/ach;B@RⅤ(8) / e→i=bdf/aci;B@RⅤ(7) / c→g=bdf/aeg;B@RⅤ(4) / ae→ei=bdf/cei;B@RⅤ(2) |
| RI241 | bdg/ach;B | d→e | 7 | 0 | h→d=beg/acd;B@RⅤ(8) / h→i=beg/aci;B@RⅤ(7) / c→f=beg/afh;B@W0 / a→d=beg/cdh;B@W0 |
| RI242 | bdg/aci;B | g→f | 2 | 0 | i→e=bdf/ace;B@RⅤ(2) / i→h=bdf/ach;B@RⅤ(8) / i→j=bdf/acj;B@W0 / c→g=bdf/agi;B@RⅤ(8) / a→e=bdf/cei;B@RⅤ(2) |
| RI243 | bdg/aeh;B | b→f | 1 | 0 | eh→be=dfg/abe;B@RⅤ(1) / e→b=dfg/abh;B@RⅤ(5) / h→i=dfg/aei;B@RⅤ(4) / e→i=dfg/ahi;B@RⅤ(5) / a→b=dfg/beh;B@RⅤ(4) / ae→ei=dfg/ehi;B@RⅤ(1) |
| RI244 | bdg/aei;B | g→c | WIN | 0 | i→f=bcd/aef;B@W0 / i→h=bcd/aeh;B@W0 / i→j=bcd/aej;B@W0 / e→f=bcd/afi;B@W0 / ei→fj=bcd/afj;B@W0 / e→h=bcd/ahi;B@W0 |
| RI245 | bdg/aej;B | g→f | 4 | 0 | j→g=bdf/aeg;B@RⅤ(4) / j→i=bdf/aei;B@RⅤ(4) / e→h=bdf/ahj;B@W0 / e→i=bdf/aij;B@W0 / ae→ei=bdf/eij;B@W0 |
| RI246 | bdg/afh;B | d→e | 2 | 0 | f→c=beg/ach;B@W0 / h→d=beg/adf;B@RⅤ(4) / h→i=beg/afi;B@RⅤ(2) / f→i=beg/ahi;B@W0 / f→j=beg/ahj;B@W0 / a→d=beg/dfh;B@W0 |
| RI247 | bdg/afi;B | d→e | 2 | 0 | fi→cf=beg/acf;B@RⅤ(2) / f→c=beg/aci;B@RⅤ(7) / i→h=beg/afh;B@W0 / i→j=beg/afj;B@RⅡ(2) / f→j=beg/aij;B@RⅤ(6) / a→d=beg/dfi;B@RⅤ(3) |
| RI248 | bdg/ahi;B | d→e | 6 | 0 | h→d=beg/adi;B@RⅤ(9) / i→f=beg/afh;B@W0 / i→j=beg/ahj;B@W0 / hi→ij=beg/aij;B@RⅤ(6) / a→d=beg/dhi;B@W0 |
| RI249 | bdg/ahj;B | d→e | 6 | 0 | h→d=beg/adj;B@RⅤ(10) / j→f=beg/afh;B@W0 / j→i=beg/ahi;B@W0 / h→i=beg/aij;B@RⅤ(6) / a→d=beg/dhj;B@W0 |
| RI250 | bdg/aij;B | g→f | 5 | 0 | i→e=bdf/aej;B@W0 / j→g=bdf/agi;B@RⅤ(8) / ij→hi=bdf/ahi;B@RⅤ(5) / i→h=bdf/ahj;B@W0 / a→e=bdf/eij;B@W0 |
| RI251 | bdg/eij;B | g→f | 1 | 0 | ei→ae=bdf/aej;B@W0 / e→a=bdf/aij;B@W0 / j→g=bdf/egi;B@RⅤ(3) / ij→hi=bdf/ehi;B@RⅡ(1) / i→h=bdf/ehj;B@W0 / e→h=bdf/hij;B@W0 |
| RI252 | bdg/hij;B | g→f | 7 | 0 | i→e=bdf/ehj;B@W0 / h→e=bdf/eij;B@W0 / j→g=bdf/ghi;B@RⅤ(7) |
| RI253 | bdi/acg;B | d→e | 11 | 0 | g→f=bei/acf;B@W0 / g→j=bei/acj;B@W0 / c→f=bei/afg;B@W0 / cg→fj=bei/afj;B@W0 / a→d=bei/cdg;B@RⅤ(11) |
| RI254 | bdi/ach;B | d→e | WIN | 0 | h→d=bei/acd;B@W0 / c→f=bei/afh;B@W0 / c→g=bei/agh;B@W0 / a→d=bei/cdh;B@W0 |
| RI255 | bdi/acj;B | d→e | 9 | 0 | j→f=bei/acf;B@W0 / j→g=bei/acg;B@W0 / c→f=bei/afj;B@W0 / c→g=bei/agj;B@W0 / a→d=bei/cdj;B@RⅤ(9) |
| RI256 | bdi/afg;B | i→e | 3 | 0 | g→c=bde/acf;B@RⅤ(3) / f→c=bde/acg;B@RⅤ(9) / g→j=bde/afj;B@RⅡ(3) / f→i=bde/agi;B@RⅤ(8) / f→j=bde/agj;B@RⅤ(11) / fg→ij=bde/aij;B@RⅤ(5) |
| RI257 | bdi/afh;B | d→e | WIN | 0 | f→c=bei/ach;B@W0 / h→d=bei/adf;B@W0 / f→g=bei/agh;B@W0 / f→j=bei/ahj;B@W0 / a→d=bei/dfh;B@W0 |
| RI258 | bdi/agh;B | d→e | WIN | 0 | g→c=bei/ach;B@W0 / h→d=bei/adg;B@W0 / g→f=bei/afh;B@W0 / g→j=bei/ahj;B@W0 / a→d=bei/dgh;B@W0 |
| RI259 | bdi/agj;B | d→e | 11 | 0 | gj→cf=bei/acf;B@W0 / g→c=bei/acj;B@W0 / j→f=bei/afg;B@W0 / g→f=bei/afj;B@W0 / a→d=bei/dgj;B@RⅤ(11) |
| RI260 | bdi/ceg;B | i→f | 8 | 0 | e→a=bdf/acg;B@RⅤ(8) / g→j=bdf/cej;B@W0 / e→h=bdf/cgh;B@RⅤ(10) / e→i=bdf/cgi;B@RⅤ(9) |
| RI261 | bdi/cej;B | i→f | 2 | 0 | e→a=bdf/acj;B@W0 / j→g=bdf/ceg;B@RⅤ(4) / j→i=bdf/cei;B@RⅤ(2) / e→h=bdf/chj;B@W0 / e→i=bdf/cij;B@W0 / c→g=bdf/egj;B@W0 |
| RI262 | bdi/cgj;B | i→f | 9 | 0 | j→i=bdf/cgi;B@RⅤ(9) |
| RI263 | bei/cdf;B | ei→ae | 4 | 0 | f→g=abe/cdg;B@W0 / f→i=abe/cdi;B@W0 / f→j=abe/cdj;B@W0 / d→h=abe/cfh;B@W0 / c→g=abe/dfg;B@RⅤ(4) / cf→fi=abe/dfi;B@W0 / cf→gj=abe/dgj;B@RⅤ(10) |
| RI264 | bei/dfg;B | ei→ae | 2 | 0 | g→c=abe/cdf;B@W0 / f→c=abe/cdg;B@W0 / g→j=abe/dfj;B@RⅡ(2) / f→i=abe/dgi;B@W0 / f→j=abe/dgj;B@RⅤ(10) / fg→ij=abe/dij;B@W0 / d→h=abe/fgh;B@W0 |
| RI265 | deg/abf;B | d→h | 3 | 0 | f→c=egh/abc;B@W0 / f→i=egh/abi;B@W0 / f→j=egh/abj;B@W0 / b→c=egh/acf;B@RⅤ(3) / bf→fj=egh/afj;B@RⅤ(4) / ab→bc=egh/bcf;B@W0 / a→d=egh/bdf;B@W0 |
| RI266 | deg/acf;B | d→h | 2 | 0 | f→b=egh/abc;B@W0 / c→b=egh/abf;B@W0 / f→i=egh/aci;B@RⅤ(7) / f→j=egh/acj;B@RⅤ(9) / cf→fi=egh/afi;B@RⅤ(3) / a→b=egh/bcf;B@W0 / a→d=egh/cdf;B@RⅤ(2) |
| RI267 | deg/afh;B | g→c | 2 | 0 | f→b=cde/abh;B@RⅡ(2) / h→i=cde/afi;B@RⅡ(3) / f→g=cde/agh;B@RⅤ(6) / f→i=cde/ahi;B@RⅤ(6) / f→j=cde/ahj;B@RⅤ(7) / a→b=cde/bfh;B@RⅤ(3) |
| RI268 | deg/afi;B | g→j | 2 | 0 | f→b=dej/abi;B@RⅤ(5) / fi→cf=dej/acf;B@RⅤ(3) / f→c=dej/aci;B@RⅤ(7) / i→h=dej/afh;B@RⅤ(3) / f→g=dej/agi;B@RⅤ(6) / a→b=dej/bfi;B@RⅡ(2) |
| RI269 | deg/afj;B | de→hi | 3 | 0 | fj→bf=ghi/abf;B@RⅣ(3) / f→b=ghi/abj;B@W0 / f→c=ghi/acj;B@W0 / f→e=ghi/aej;B@W0 / a→b=ghi/bfj;B@W0 / a→d=ghi/dfj;B@W0 / a→e=ghi/efj;B@W0 |
| RI270 | deg/bcf;B | d→h | 3 | 0 | bc→ab=egh/abf;B@W0 / b→a=egh/acf;B@RⅤ(3) / f→i=egh/bci;B@W0 / f→j=egh/bcj;B@W0 / cf→fi=egh/bfi;B@W0 / bf→fj=egh/cfj;B@RⅤ(4) |
| RI271 | deg/bfi;B | d→a | 1 | 0 | fi→cf=aeg/bcf;B@RⅡ(1) / f→c=aeg/bci;B@W0 / i→h=aeg/bfh;B@RⅤ(3) / i→j=aeg/bfj;B@RⅤ(3) / f→j=aeg/bij;B@W0 / b→c=aeg/cfi;B@W0 / bf→fj=aeg/fij;B@W0 |
| RI272 | deg/bfj;B | de→hi | WIN | 0 | bf→ae=ghi/aej;B@W0 / b→a=ghi/afj;B@W0 / f→c=ghi/bcj;B@W0 / f→e=ghi/bej;B@W0 / b→c=ghi/cfj;B@W0 / b→e=ghi/efj;B@W0 |
| RI273 | deg/cfj;B | d→a | 1 | 0 | fj→bf=aeg/bcf;B@RⅡ(1) / f→b=aeg/bcj;B@RⅡ(2) / c→b=aeg/bfj;B@RⅤ(3) / j→i=aeg/cfi;B@W0 / f→i=aeg/cij;B@W0 / cf→fi=aeg/fij;B@W0 |
