# English Reply Ledger 03: Class S (SP Rule, N0, SQ0-SQ3, H_L/H_W, DN-S) and Standard Start

Corresponds to Sections 3.3-3.4 (Tables 9-11, Theorems 3.7 and 3.10),
`proofs_v2/S_STRONG_SOLUTION.ko.md` (Sections 2-9), and `proofs_v2/R_START_ENTRIES.ko.md`
(Section 3.2; Lean modules `Abalone.SDefense` and `Abalone.StrongHuman`).

## 1. SP Rule Check Across All 81 Non-W0 Unbraced S Constellations (Table 9)

Black holds `e` and two of `{a,b,c,h,i,j}` (9 shapes in the e-frame); Gray holds `f` and two
other cells. Excluding Black W0 leaves exactly 81 constellations: 60 close by Table 9,
18 are N0 (yielding), and 3 are H_L (`ace/fgj`, `aeh/cfj`, `cej/dfg`).

| Shape | State (B to move) | Category | SP move / status | Arrival / closing |
|---|---|---|---|---|
| `abe` | `abe/dfg;B` | closing | `b->c` | `ace/dfg;G`: gate `<ace>_1` |
| `abe` | `abe/dfj;B` | closing | `b->c` | `ace/dfj;G`: shuttle A0 |
| `abe` | `abe/fgj;B` | N0 (Q) | (exception) | yielding state (q=6; Section 2 below) |
| `ace` | `ace/bdf;B` | closing | `c->g` | `aeg/bdf;G`: brace foundation cdf (left-right) |
| `ace` | `ace/bfg;B` | closing | `a->d` | `cde/bfg;G`: shuttle K1 / brace foundation (left-right) |
| `ace` | `ace/bfh;B` | closing | `c->g` | `aeg/bfh;G`: brace foundation cdf (left-right) |
| `ace` | `ace/bfj;B` | closing | `c->g` | `aeg/bfj;G`: brace foundation cdf (left-right) |
| `ace` | `ace/dfg;B` | closing | `c->b` | `abe/dfg;G`: shuttle A1 |
| `ace` | `ace/dfh;B` | closing | `c->g` | `aeg/dfh;G`: brace foundation cdf (left-right) |
| `ace` | `ace/dfj;B` | closing | `c->g` | `aeg/dfj;G`: brace foundation cdf (left-right) |
| `ace` | `ace/fgh;B` | closing | `a->d` | `cde/fgh;G`: brace foundation cde |
| `ace` | `ace/fgj;B` | H_L | (exception) | Gray wins (Section 4 below) |
| `ace` | `ace/fhj;B` | closing | `c->g` | `aeg/fhj;G`: brace foundation cdf (left-right) |
| `aeh` | `aeh/cdf;B` | closing | `eh->be` | `abe/cdf;G`: gate `<abe>_2` |
| `aeh` | `aeh/cfg;B` | closing | `a->d` | `deh/cfg;G`: brace foundation ade (top-bottom) |
| `aeh` | `aeh/cfj;B` | H_L | (exception) | Gray wins (Section 4 below) |
| `aeh` | `aeh/dfg;B` | closing | `eh->be` | `abe/dfg;G`: shuttle A1 |
| `aeh` | `aeh/dfj;B` | closing | `ae->ei` | `ehi/dfj;G`: gate `<abe>_2` (top-bottom) |
| `aeh` | `aeh/fgj;B` | closing | `a->d` | `deh/fgj;G`: brace foundation ade (top-bottom) |
| `aei` | `aei/bcf;B` | N0 (Q) | (exception) | yielding state (q=2; Section 2 below) |
| `aei` | `aei/bdf;B` | closing | `i->h` | `aeh/bdf;G`: gate `<aeh>_3` |
| `aei` | `aei/bfg;B` | closing | `a->d` | `dei/bfg;G`: brace foundation bde (top-bottom) |
| `aei` | `aei/bfh;B` | closing | `a->d` | `dei/bfh;G`: brace foundation bde (top-bottom) |
| `aei` | `aei/bfj;B` | closing | `a->d` | `dei/bfj;G`: brace foundation bde (top-bottom) |
| `aei` | `aei/cdf;B` | closing | `i->h` | `aeh/cdf;G`: gate `<aeh>_3` |
| `aei` | `aei/cfg;B` | N0 (Q) | (exception) | yielding state (q=6; Section 2 below) |
| `aei` | `aei/cfh;B` | closing | `i->j` | `aej/cfh;G`: gate `<aej>_2` |
| `aei` | `aei/cfj;B` | closing | `i->h` | `aeh/cfj;G`: gate `<aeh>_3` |
| `aei` | `aei/dfg;B` | closing | `i->h` | `aeh/dfg;G`: gate `<aeh>_3` |
| `aei` | `aei/dfh;B` | closing | `i->j` | `aej/dfh;G`: gate `<aej>_2` |
| `aei` | `aei/dfj;B` | closing | `i->h` | `aeh/dfj;G`: gate `<aeh>_3` |
| `aei` | `aei/fgh;B` | closing | `a->d` | `dei/fgh;G`: brace foundation bde (top-bottom) |
| `aei` | `aei/fgj;B` | closing | `a->d` | `dei/fgj;G`: brace foundation bde (top-bottom) |
| `aei` | `aei/fhj;B` | closing | `a->d` | `dei/fhj;G`: brace foundation bde (top-bottom) |
| `aej` | `aej/bcf;B` | N0 (Q) | (exception) | yielding state (q=2; Section 2 below) |
| `aej` | `aej/bdf;B` | closing | `j->g` | `aeg/bdf;G`: brace foundation cdf (left-right) |
| `aej` | `aej/bfg;B` | N0 (Q) | (exception) | yielding state (q=8; Section 2 below) |
| `aej` | `aej/bfh;B` | closing | `j->g` | `aeg/bfh;G`: brace foundation cdf (left-right) |
| `aej` | `aej/cdf;B` | closing | `j->g` | `aeg/cdf;G`: brace foundation cdf (left-right) |
| `aej` | `aej/cfg;B` | closing | `e->b` | `abj/cfg;G`: shuttle K0 (half-turn) |
| `aej` | `aej/cfh;B` | closing | `j->g` | `aeg/cfh;G`: brace foundation cdf (left-right) |
| `aej` | `aej/dfg;B` | closing | `ae->ei` | `eij/dfg;G`: gate `<abf>_1` (half-turn) |
| `aej` | `aej/dfh;B` | closing | `j->g` | `aeg/dfh;G`: brace foundation cdf (left-right) |
| `aej` | `aej/fgh;B` | closing | `ae->ei` | `eij/fgh;G`: gate `<abf>_1` (half-turn) |
| `bce` | `bce/dfg;B` | closing | `b->a` | `ace/dfg;G`: gate `<ace>_1` |
| `bce` | `bce/dfi;B` | closing | `c->g` | `beg/dfi;G`: brace foundation bdf (left-right) |
| `bce` | `bce/dfj;B` | closing | `b->a` | `ace/dfj;G`: shuttle A0 |
| `bce` | `bce/fgi;B` | N0 (Q) | (exception) | yielding state (q=8; Section 2 below) |
| `bce` | `bce/fgj;B` | N0 (Q) | (exception) | yielding state (q=6; Section 2 below) |
| `bce` | `bce/fij;B` | N0 (Q) | (exception) | yielding state (q=2; Section 2 below) |
| `bei` | `bei/cdf;B` | closing | `ei->ae` | `abe/cdf;G`: gate `<abe>_2` |
| `bei` | `bei/cfg;B` | closing | `ei->ae` | `abe/cfg;G`: gate `<abe>_2` |
| `bei` | `bei/cfj;B` | N0 (Q) | (exception) | yielding state (q=2; Section 2 below) |
| `bei` | `bei/dfg;B` | closing | `ei->ae` | `abe/dfg;G`: shuttle A1 |
| `bei` | `bei/dfj;B` | closing | `be->eh` | `ehi/dfj;G`: gate `<abe>_2` (top-bottom) |
| `bei` | `bei/fgj;B` | closing | `be->eh` | `ehi/fgj;G`: gate `<abe>_2` (top-bottom) |
| `bej` | `bej/acf;B` | closing | `be->eh` | `ehj/acf;G`: gate `<ace>_1` (top-bottom) |
| `bej` | `bej/adf;B` | closing | `be->eh` | `ehj/adf;G`: gate `<ace>_1` (top-bottom) |
| `bej` | `bej/afg;B` | N0 (Q) | (exception) | yielding state (q=6; Section 2 below) |
| `bej` | `bej/afi;B` | closing | `be->eh` | `ehj/afi;G`: gate `<ace>_1` (top-bottom) |
| `bej` | `bej/cdf;B` | closing | `be->eh` | `ehj/cdf;G`: shuttle A0 (top-bottom) |
| `bej` | `bej/cfg;B` | closing | `e->a` | `abj/cfg;G`: shuttle K0 (half-turn) |
| `bej` | `bej/cfi;B` | closing | `be->eh` | `ehj/cfi;G`: gate `<ace>_1` (top-bottom) |
| `bej` | `bej/dfg;B` | closing | `be->eh` | `ehj/dfg;G`: gate `<ace>_1` (top-bottom) |
| `bej` | `bej/dfi;B` | closing | `be->eh` | `ehj/dfi;G`: gate `<ace>_1` (top-bottom) |
| `bej` | `bej/fgi;B` | N0 (Q) | (exception) | yielding state (q=8; Section 2 below) |
| `cej` | `cej/abf;B` | N0 (Q) | (exception) | yielding state (q=2; Section 2 below) |
| `cej` | `cej/adf;B` | closing | `c->b` | `bej/adf;G`: gate `<afi>_1` (half-turn) |
| `cej` | `cej/afg;B` | N0 (Q) | (exception) | yielding state (q=10; Section 2 below) |
| `cej` | `cej/afh;B` | closing | `c->b` | `bej/afh;G`: gate `<afi>_1` (half-turn) |
| `cej` | `cej/afi;B` | closing | `c->b` | `bej/afi;G`: gate `<afi>_1` (half-turn) |
| `cej` | `cej/bdf;B` | closing | `j->i` | `cei/bdf;G`: gate `<afi>_1` (left-right) |
| `cej` | `cej/bfg;B` | N0 (Q) | (exception) | yielding state (q=8; Section 2 below) |
| `cej` | `cej/bfh;B` | closing | `j->i` | `cei/bfh;G`: gate `<afi>_1` (left-right) |
| `cej` | `cej/bfi;B` | N0 (Q) | (exception) | yielding state (q=2; Section 2 below) |
| `cej` | `cej/dfg;B` | H_L | (exception) | Gray wins (Section 4 below) |
| `cej` | `cej/dfh;B` | closing | `c->b` | `bej/dfh;G`: gate `<afi>_1` (half-turn) |
| `cej` | `cej/dfi;B` | closing | `c->b` | `bej/dfi;G`: gate `<afi>_1` (half-turn) |
| `cej` | `cej/fgh;B` | N0 (Q) | (exception) | yielding state (q=10; Section 2 below) |
| `cej` | `cej/fgi;B` | N0 (Q) | (exception) | yielding state (q=8; Section 2 below) |
| `cej` | `cej/fhi;B` | N0 (Q) | (exception) | yielding state (q=2; Section 2 below) |

SP summary: **81** constellations = **60** closings + **18** N0 yielding + **3** H_L.

## 2. All 18 N0 Yielding Constellations in SP (Every Black Move)

| N0 state (B to move) | Black move | Arrival (G to move) | Gray witness (cost b) |
|---|---|---|---|
| `abe/fgj;B` | `a->d` | `bde/fgj;G` | W0 fj=>b (b=1) |
| `abe/fgj;B` | `ab->bc` | `bce/fgj;G` | W0 fj=>b (b=1) |
| `abe/fgj;B` | `ae->dh` | `bdh/fgj;G` | W0 fj=>b (b=1) |
| `abe/fgj;B` | `ae->ei` | `bei/fgj;G` | W0 fj=>b (b=1) |
| `abe/fgj;B` | `b->c` | `ace/fgj;G` | W1 fg->ef (->efj) (b=5) |
| `abe/fgj;B` | `be->eh` | `aeh/fgj;G` | W1 fg->ef (->efj) (b=5) |
| `abe/fgj;B` | `e->d` | `abd/fgj;G` | W0 fj=>b (b=1) |
| `abe/fgj;B` | `e->h` | `abh/fgj;G` | W0 fj=>b (b=1) |
| `abe/fgj;B` | `e->i` | `abi/fgj;G` | W0 fj=>b (b=1) |
| `aei/bcf;B` | `a->d` | `dei/bcf;G` | W0 cf=>i (b=1) |
| `aei/bcf;B` | `ae->dh` | `dhi/bcf;G` | W0 cf=>i (b=1) |
| `aei/bcf;B` | `e->d` | `adi/bcf;G` | W0 bc=>a (b=1) |
| `aei/bcf;B` | `e->h` | `ahi/bcf;G` | W0 bc=>a (b=1) |
| `aei/bcf;B` | `ei->dh` | `adh/bcf;G` | W0 bc=>a (b=1) |
| `aei/bcf;B` | `i->h` | `aeh/bcf;G` | W0 bc=>a (b=1) |
| `aei/bcf;B` | `i->j` | `aej/bcf;G` | W0 bc=>a (b=1) |
| `aei/cfg;B` | `a->b` | `bei/cfg;G` | W0 cf=>i (b=1) |
| `aei/cfg;B` | `a->d` | `dei/cfg;G` | W0 cf=>i (b=1) |
| `aei/cfg;B` | `ae->dh` | `dhi/cfg;G` | W0 cf=>i (b=1) |
| `aei/cfg;B` | `e->b` | `abi/cfg;G` | W0 cf=>i (b=1) |
| `aei/cfg;B` | `e->d` | `adi/cfg;G` | W0 cf=>i (b=1) |
| `aei/cfg;B` | `e->h` | `ahi/cfg;G` | W0 cf=>i (b=1) |
| `aei/cfg;B` | `ei->dh` | `adh/cfg;G` | W1 fg->ef (->cef) (b=5) |
| `aei/cfg;B` | `i->h` | `aeh/cfg;G` | W1 fg->ef (->cef) (b=5) |
| `aei/cfg;B` | `i->j` | `aej/cfg;G` | W1 fg->ef (->cef) (b=5) |
| `aej/bcf;B` | `a->d` | `dej/bcf;G` | W0 bf=>j (b=1) |
| `aej/bcf;B` | `ae->dh` | `dhj/bcf;G` | W0 bf=>j (b=1) |
| `aej/bcf;B` | `ae->ei` | `eij/bcf;G` | W0 cf=>i (b=1) |
| `aej/bcf;B` | `e->d` | `adj/bcf;G` | W0 bc=>a (b=1) |
| `aej/bcf;B` | `e->h` | `ahj/bcf;G` | W0 bc=>a (b=1) |
| `aej/bcf;B` | `e->i` | `aij/bcf;G` | W0 bc=>a (b=1) |
| `aej/bcf;B` | `j->g` | `aeg/bcf;G` | W0 bc=>a (b=1) |
| `aej/bcf;B` | `j->i` | `aei/bcf;G` | W0 bc=>a (b=1) |
| `aej/bfg;B` | `a->d` | `dej/bfg;G` | W0 bf=>j (b=1) |
| `aej/bfg;B` | `ae->dh` | `dhj/bfg;G` | W0 bf=>j (b=1) |
| `aej/bfg;B` | `ae->ei` | `eij/bfg;G` | W0 bf=>j (b=1) |
| `aej/bfg;B` | `e->d` | `adj/bfg;G` | W0 bf=>j (b=1) |
| `aej/bfg;B` | `e->h` | `ahj/bfg;G` | W0 bf=>j (b=1) |
| `aej/bfg;B` | `e->i` | `aij/bfg;G` | W0 bf=>j (b=1) |
| `aej/bfg;B` | `j->i` | `aei/bfg;G` | W1 fg->ef (->bef) (b=7) |
| `bce/fgi;B` | `b->a` | `ace/fgi;G` | W0 fi=>c (b=1) |
| `bce/fgi;B` | `bc->ab` | `abe/fgi;G` | W1 fg->ef (->efi) (b=7) |
| `bce/fgi;B` | `be->ad` | `acd/fgi;G` | W0 fi=>c (b=1) |
| `bce/fgi;B` | `be->eh` | `ceh/fgi;G` | W0 fi=>c (b=1) |
| `bce/fgi;B` | `e->a` | `abc/fgi;G` | W0 fi=>c (b=1) |
| `bce/fgi;B` | `e->d` | `bcd/fgi;G` | W0 fi=>c (b=1) |
| `bce/fgi;B` | `e->h` | `bch/fgi;G` | W0 fi=>c (b=1) |
| `bce/fgj;B` | `b->a` | `ace/fgj;G` | W1 fg->ef (->efj) (b=5) |
| `bce/fgj;B` | `bc->ab` | `abe/fgj;G` | W0 fj=>b (b=1) |
| `bce/fgj;B` | `be->ad` | `acd/fgj;G` | W1 fg->ef (->efj) (b=5) |
| `bce/fgj;B` | `be->eh` | `ceh/fgj;G` | W1 fg->ef (->efj) (b=5) |
| `bce/fgj;B` | `e->a` | `abc/fgj;G` | W0 fj=>b (b=1) |
| `bce/fgj;B` | `e->d` | `bcd/fgj;G` | W0 fj=>b (b=1) |
| `bce/fgj;B` | `e->h` | `bch/fgj;G` | W0 fj=>b (b=1) |
| `bce/fgj;B` | `e->i` | `bci/fgj;G` | W0 fj=>b (b=1) |
| `bce/fij;B` | `b->a` | `ace/fij;G` | W0 fi=>c (b=1) |
| `bce/fij;B` | `bc->ab` | `abe/fij;G` | W0 fj=>b (b=1) |
| `bce/fij;B` | `be->ad` | `acd/fij;G` | W0 fi=>c (b=1) |
| `bce/fij;B` | `be->eh` | `ceh/fij;G` | W0 fi=>c (b=1) |
| `bce/fij;B` | `c->g` | `beg/fij;G` | W0 fj=>b (b=1) |
| `bce/fij;B` | `e->a` | `abc/fij;G` | W0 fj=>b (b=1) |
| `bce/fij;B` | `e->d` | `bcd/fij;G` | W0 fj=>b (b=1) |
| `bce/fij;B` | `e->h` | `bch/fij;G` | W0 fj=>b (b=1) |
| `bei/cfj;B` | `b->a` | `aei/cfj;G` | W0 cf=>i (b=1) |
| `bei/cfj;B` | `be->ad` | `adi/cfj;G` | W0 cf=>i (b=1) |
| `bei/cfj;B` | `be->eh` | `ehi/cfj;G` | W0 cf=>i (b=1) |
| `bei/cfj;B` | `e->a` | `abi/cfj;G` | W0 fj=>b (b=1) |
| `bei/cfj;B` | `e->d` | `bdi/cfj;G` | W0 fj=>b (b=1) |
| `bei/cfj;B` | `e->h` | `bhi/cfj;G` | W0 fj=>b (b=1) |
| `bei/cfj;B` | `ei->ae` | `abe/cfj;G` | W0 fj=>b (b=1) |
| `bei/cfj;B` | `ei->dh` | `bdh/cfj;G` | W0 fj=>b (b=1) |
| `bei/cfj;B` | `i->h` | `beh/cfj;G` | W0 fj=>b (b=1) |
| `bej/afg;B` | `b->c` | `cej/afg;G` | W1 fg->ef (->aef) (b=5) |
| `bej/afg;B` | `be->eh` | `ehj/afg;G` | W1 fg->ef (->aef) (b=5) |
| `bej/afg;B` | `e->d` | `bdj/afg;G` | W1 fg->ef (->aef) (b=5) |
| `bej/afg;B` | `e->h` | `bhj/afg;G` | W1 fg->ef (->aef) (b=5) |
| `bej/afg;B` | `e->i` | `bij/afg;G` | W1 fg->ef (->aef) (b=5) |
| `bej/afg;B` | `j->i` | `bei/afg;G` | W1 fg->ef (->aef) (b=5) |
| `bej/fgi;B` | `b->a` | `aej/fgi;G` | W1 fg->ef (->efi) (b=7) |
| `bej/fgi;B` | `b->c` | `cej/fgi;G` | W0 fi=>c (b=1) |
| `bej/fgi;B` | `be->ad` | `adj/fgi;G` | W1 fg->ef (->efi) (b=7) |
| `bej/fgi;B` | `be->eh` | `ehj/fgi;G` | W1 fg->ef (->efi) (b=7) |
| `bej/fgi;B` | `e->a` | `abj/fgi;G` | W1 fg->ef (->efi) (b=7) |
| `bej/fgi;B` | `e->d` | `bdj/fgi;G` | W1 fg->ef (->efi) (b=7) |
| `bej/fgi;B` | `e->h` | `bhj/fgi;G` | W1 fg->ef (->efi) (b=7) |
| `cej/abf;B` | `c->g` | `egj/abf;G` | W0 bf=>j (b=1) |
| `cej/abf;B` | `e->d` | `cdj/abf;G` | W0 ab=>c (b=1) |
| `cej/abf;B` | `e->h` | `chj/abf;G` | W0 ab=>c (b=1) |
| `cej/abf;B` | `e->i` | `cij/abf;G` | W0 ab=>c (b=1) |
| `cej/abf;B` | `j->g` | `ceg/abf;G` | W0 ab=>c (b=1) |
| `cej/abf;B` | `j->i` | `cei/abf;G` | W0 ab=>c (b=1) |
| `cej/afg;B` | `c->b` | `bej/afg;G` | W1 fg->ef (->aef) (b=5) |
| `cej/afg;B` | `e->b` | `bcj/afg;G` | W1 a->e (->efg) (b=9) |
| `cej/afg;B` | `e->d` | `cdj/afg;G` | W1 fg->ef (->aef) (b=5) |
| `cej/afg;B` | `e->h` | `chj/afg;G` | W1 fg->ef (->aef) (b=5) |
| `cej/afg;B` | `e->i` | `cij/afg;G` | W1 fg->ef (->aef) (b=5) |
| `cej/afg;B` | `j->i` | `cei/afg;G` | W1 fg->ef (->aef) (b=5) |
| `cej/bfg;B` | `e->a` | `acj/bfg;G` | W0 bf=>j (b=1) |
| `cej/bfg;B` | `e->d` | `cdj/bfg;G` | W0 bf=>j (b=1) |
| `cej/bfg;B` | `e->h` | `chj/bfg;G` | W0 bf=>j (b=1) |
| `cej/bfg;B` | `e->i` | `cij/bfg;G` | W0 bf=>j (b=1) |
| `cej/bfg;B` | `j->i` | `cei/bfg;G` | W1 fg->ef (->bef) (b=7) |
| `cej/bfi;B` | `c->g` | `egj/bfi;G` | W0 bf=>j (b=1) |
| `cej/bfi;B` | `e->a` | `acj/bfi;G` | W0 fi=>c (b=1) |
| `cej/bfi;B` | `e->d` | `cdj/bfi;G` | W0 fi=>c (b=1) |
| `cej/bfi;B` | `e->h` | `chj/bfi;G` | W0 fi=>c (b=1) |
| `cej/bfi;B` | `j->g` | `ceg/bfi;G` | W0 fi=>c (b=1) |
| `cej/fgh;B` | `c->b` | `bej/fgh;G` | W1 fg->ef (->efh) (b=5) |
| `cej/fgh;B` | `e->a` | `acj/fgh;G` | W1 fg->ef (->efh) (b=5) |
| `cej/fgh;B` | `e->b` | `bcj/fgh;G` | W1 fg->ef (->efh) (b=5) |
| `cej/fgh;B` | `e->d` | `cdj/fgh;G` | W1 fg->ef (->efh) (b=5) |
| `cej/fgh;B` | `e->i` | `cij/fgh;G` | W1 h->e (->efg) (b=9) |
| `cej/fgh;B` | `j->i` | `cei/fgh;G` | W1 fg->ef (->efh) (b=5) |
| `cej/fgi;B` | `c->b` | `bej/fgi;G` | W1 fg->ef (->efi) (b=7) |
| `cej/fgi;B` | `e->a` | `acj/fgi;G` | W0 fi=>c (b=1) |
| `cej/fgi;B` | `e->b` | `bcj/fgi;G` | W0 fi=>c (b=1) |
| `cej/fgi;B` | `e->d` | `cdj/fgi;G` | W0 fi=>c (b=1) |
| `cej/fgi;B` | `e->h` | `chj/fgi;G` | W0 fi=>c (b=1) |
| `cej/fhi;B` | `c->b` | `bej/fhi;G` | W0 hi=>j (b=1) |
| `cej/fhi;B` | `c->g` | `egj/fhi;G` | W0 hi=>j (b=1) |
| `cej/fhi;B` | `e->a` | `acj/fhi;G` | W0 fi=>c (b=1) |
| `cej/fhi;B` | `e->b` | `bcj/fhi;G` | W0 fi=>c (b=1) |
| `cej/fhi;B` | `e->d` | `cdj/fhi;G` | W0 fi=>c (b=1) |
| `cej/fhi;B` | `j->g` | `ceg/fhi;G` | W0 fi=>c (b=1) |

Total Black moves across all 18 N0 constellations: **124**.

## 3. The Four Small Yielding States SQ0-SQ3 (20 Moves)

| Label | State (G to move) | Gray move | Arrival (B to move) | Black witness (cost b) |
|---|---|---|---|---|
| SQ0 | `afh/cgj;G` | `c->b` | `afh/bgj;B` | W1 a->e (->efh) (b=5) |
| SQ0 | `afh/cgj;G` | `j->i` | `afh/cgi;B` | W1 a->e (->efh) (b=5) |
| SQ1 | `abe/cfg;G` | `cf->fi` | `abe/fgi;B` | W0 ae=>i (b=1) |
| SQ1 | `abe/cfg;G` | `f->i` | `abe/cgi;B` | W0 ab=>c (b=1) |
| SQ1 | `abe/cfg;G` | `f->j` | `abe/cgj;B` | W0 ab=>c (b=1) |
| SQ1 | `abe/cfg;G` | `fg->ef` | `abd/cef;B` | W0 ab=>c (b=1) |
| SQ1 | `abe/cfg;G` | `fg->ij` | `abe/cij;B` | W0 ab=>c (b=1) |
| SQ1 | `abe/cfg;G` | `g->j` | `abe/cfj;B` | W0 ab=>c (b=1) |
| SQ2 | `dei/fgh;G` | `f->b` | `dei/bgh;B` | W1 de->ef (->efi) (b=7) |
| SQ2 | `dei/fgh;G` | `f->c` | `dei/cgh;B` | W1 de->ef (->efi) (b=7) |
| SQ2 | `dei/fgh;G` | `f->j` | `dei/ghj;B` | W1 de->ef (->efi) (b=7) |
| SQ2 | `dei/fgh;G` | `fg->bc` | `dei/bch;B` | W1 de->ef (->efi) (b=7) |
| SQ2 | `dei/fgh;G` | `g->c` | `dei/cfh;B` | W1 de->ef (->efi) (b=7) |
| SQ2 | `dei/fgh;G` | `g->j` | `dei/fhj;B` | W1 de->ef (->efi) (b=7) |
| SQ3 | `dej/afi;G` | `a->b` | `dej/bfi;B` | W1 de->ef (->efj) (b=5) |
| SQ3 | `dej/afi;G` | `f->b` | `dej/abi;B` | W1 de->ef (->efj) (b=5) |
| SQ3 | `dej/afi;G` | `f->c` | `dej/aci;B` | W1 de->ef (->efj) (b=5) |
| SQ3 | `dej/afi;G` | `f->g` | `dej/agi;B` | W1 de->ef (->efj) (b=5) |
| SQ3 | `dej/afi;G` | `fi->cf` | `dej/acf;B` | W1 de->ef (->efj) (b=5) |
| SQ3 | `dej/afi;G` | `i->h` | `dej/afh;B` | W1 de->ef (->efj) (b=5) |

Total SQ0-SQ3 moves checked: **20**.

## 4. H_L (All 24 Black Moves, SD1-SD6) and H_W

| H_L state (B to move) | Black move | Arrival (G to move) | Gray response | Outcome |
|---|---|---|---|---|
| `aeh/cfj;B` | `a->b` | `beh/cfj;G` | W0 fj=>b | Gray wins (b=1) |
| `aeh/cfj;B` | `a->d` (SD3) | `deh/cfj;G` | `cf->fi` -> `deh/fij;B` | yielding `deh/fij;B` (copy of SQ1), q=2 |
| `aeh/cfj;B` | `ae->ei` | `ehi/cfj;G` | W0 cf=>i | Gray wins (b=1) |
| `aeh/cfj;B` | `e->b` | `abh/cfj;G` | W0 fj=>b | Gray wins (b=1) |
| `aeh/cfj;B` | `e->d` (SD2) | `adh/cfj;G` | `f->e` -> `adh/cej;B` | N yielding `adh/cej;B` (q=6), q=6 |
| `aeh/cfj;B` | `e->i` | `ahi/cfj;G` | W0 cf=>i | Gray wins (b=1) |
| `aeh/cfj;B` | `eh->be` | `abe/cfj;G` | W0 fj=>b | Gray wins (b=1) |
| `aeh/cfj;B` | `h->d` (SD1) | `ade/cfj;G` | `fj->bf` -> `ade/bcf;B` | BR2 blockade `ade/bcf;B` (copy of SQ1), q=2 |
| `aeh/cfj;B` | `h->i` | `aei/cfj;G` | W0 cf=>i | Gray wins (b=1) |
| `ace/fgj;B` | `a->b` | `bce/fgj;G` | W0 fj=>b | Gray wins (b=1) |
| `ace/fgj;B` | `a->d` (SD4) | `cde/fgj;G` | `fj->bf` -> `cde/bfg;B` | yielding `cde/bfg;B` (Q6, copy of SQ2), q=8 |
| `ace/fgj;B` | `ae->dh` | `cdh/fgj;G` | W1 fg->ef (->efj) | Gray wins (b=5) |
| `ace/fgj;B` | `ae->ei` | `cei/fgj;G` | W1 fg->ef (->efj) | Gray wins (b=5) |
| `ace/fgj;B` | `c->b` | `abe/fgj;G` | W0 fj=>b | Gray wins (b=1) |
| `ace/fgj;B` | `e->b` | `abc/fgj;G` | W0 fj=>b | Gray wins (b=1) |
| `ace/fgj;B` | `e->d` | `acd/fgj;G` | W1 fg->ef (->efj) | Gray wins (b=5) |
| `ace/fgj;B` | `e->h` | `ach/fgj;G` | W1 fg->ef (->efj) | Gray wins (b=5) |
| `ace/fgj;B` | `e->i` | `aci/fgj;G` | W1 fg->ef (->efj) | Gray wins (b=5) |
| `afh/deg;B` | `a->b` (SD6) | `bfh/deg;G` | `g->c` -> `bfh/cde;B` | yielding `bfh/cde;B` (copy of SQ3), q=6 |
| `afh/deg;B` | `f->b` | `abh/deg;G` | W1 de->ef (->efg) | Gray wins (b=9) |
| `afh/deg;B` | `f->c` | `ach/deg;G` | W1 de->ef (->efg) | Gray wins (b=9) |
| `afh/deg;B` | `f->i` | `ahi/deg;G` | W1 de->ef (->efg) | Gray wins (b=9) |
| `afh/deg;B` | `f->j` | `ahj/deg;G` | W1 de->ef (->efg) | Gray wins (b=9) |
| `afh/deg;B` | `h->i` (SD5) | `afi/deg;G` | `g->j` -> `afi/dej;B` | yielding `afi/dej;B` (copy of SQ3), q=6 |

**H_W (`aei/cfj;B`):** Black plays `i->h` to `aeh/cfj;G`, which is the colour swap and left-right reflection of the H_L representative `aeh/cfj;B`, so Black wins.

## 5. DN-S Predecessors (DS1-DS10, All 10 Class-S Gray Predecessors of H_L)

Framing the reached H_L state as one of the three Black-to-move representatives, the
predecessor in class S (Gray to move) has Gray holding the same centre cell. All 10
such S-predecessors are listed below (there are 7 additional non-S predecessors in class N).

| ID | Predecessor (G to move) | Gray move to H_L | H_L reached | Gray witness at predecessor |
|---|---|---|---|---|
| DS1 | `aeh/bfj;G` | `b->c` | `aeh/cfj;B` | H_W (swap+R of `aei/cfj;B`) |
| DS2 | `aeh/fgj;G` | `g->c` | `aeh/cfj;B` | W1 `fg->ef` (b=5) |
| DS3 | `aeh/cfi;G` | `i->j` | `aeh/cfj;B` | H_W (swap+L of `aei/cfj;B`) |
| DS4 | `aeh/cfg;G` | `g->j` | `aeh/cfj;B` | W1 `fg->ef` (b=5) |
| DS5 | `aeh/fij;G` | `fi->cf` | `aeh/cfj;B` | W0 `ij=>h` |
| DS6 | `aeh/bcf;G` | `bf->fj` | `aeh/cfj;B` | W0 `bc=>a` |
| DS7 | `ace/fgi;G` | `i->j` | `ace/fgj;B` | W0 `fi=>c` |
| DS8 | `ace/bfg;G` | `bf->fj` | `ace/fgj;B` | W1 `fg->ef` (b=7) |
| DS9 | `afh/cde;G` | `c->g` | `afh/deg;B` | W1 `de->ef` (b=5) |
| DS10 | `afh/dej;G` | `j->g` | `afh/deg;B` | W1 `de->ef` (b=5) |

## 6. Standard Start Reduction (`cgj/adh;B`, Mirror of Table 11)

- Black's first move: `j->f` reaches `cfg/adh;G`, the left-right copy of brace foundation `ade/cgj;G`.
- Gray's answers to all 7 legal Black moves from `cgj/adh;B`:

| Black move | After Black (G to move) | Gray answer | Arrival (B to move) | Closing for Gray (after swap) |
|---|---|---|---|---|
| `c->b` | `bgj/adh;G` | `a->e` | `bgj/deh;B` | brace foundation ade (top-bottom) |
| `c->f` | `fgj/adh;G` | `h->e` | `fgj/ade;B` | brace foundation ade |
| `cg->bf` | `bfj/adh;G` | `h->e` | `bfj/ade;B` | brace foundation ade |
| `g->f` | `cfj/adh;G` | `d->e` | `cfj/aeh;B` | gate `<aeh>_3` |
| `gj->fi` | `cfi/adh;G` | `h->e` | `cfi/ade;B` | brace foundation ade |
| `j->f` | `cfg/adh;G` | `h->e` | `cfg/ade;B` | brace foundation ade |
| `j->i` | `cgi/adh;G` | `h->e` | `cgi/ade;B` | brace foundation ade |
