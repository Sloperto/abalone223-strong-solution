# English Reply Ledger 01: Brace Foundations, Shuttles, and Seven Layered Gates

Corresponds to Section 3.2 (Theorems 3.3 and 3.4), Tables 5, 6, and 24, Appendix D.1-D.2,
and `proofs_v2/R_BRACE_AND_GATES.ko.md` (Sections 2-4; Lean module `Abalone.RBaseGates`).
All boards are in the stated frame; every move, opponent reply list, and closing arrival
is verified independently from Section 2.1 rules by `proofs_v2_en/verify_ledgers.py`.

## 0. Worked Example: Reading a Nontrivial Gate (`<aeh>_3` at `aeh/cfj;G`)

Consider the Gray-to-move state `aeh/cfj;G`, which is the colour-swapped arrival after
Black's `g->f` and Gray's `d->e` from the standard start (Table 11, row 7).
First verify admissibility: Black holds `a,e,h`; Gray holds `c,f,j`.
- No Gray W0: Black's `a` is threatened only by `bc`/`ei`, `e` cannot be ejected, and `h` only by `be`/`ij`; Gray holds none of these pairs.
- No Gray double centre: Gray holds `f` only, and Gray has no `g` for a centre push (`fg` pushing `e->d`).
- Gate condition (Table 6): `cfj` is not in `{bfj, cfi, cgj}`, so `aeh/cfj;G` lies in gate `<aeh>_3` (height 3).

Gray has 9 legal moves from `aeh/cfj;G`: 6 allow an immediate Black ejection (W0) and 3 are met by Table 24:

| Gray move | Black turn | Black answer | Arrival | Result |
|---|---|---|---|---|
| `c->b` | `aeh/bfj;B` | `eh=>b` | terminal | W0 |
| `cf->fi` | `aeh/fij;B` | `ae=>i` | terminal | W0 |
| `f->b` | `aeh/bcj;B` | `eh=>b` | terminal | W0 |
| `f->i` | `aeh/cij;B` | `ae=>i` | terminal | W0 |
| `fj->bf` | `aeh/bcf;B` | `eh=>b` | terminal | W0 |
| `j->i` | `aeh/cfi;B` | `ae=>i` | terminal | W0 |
| `c->g` | `aeh/fgj;B` | `ae->ei` | `ehi/fgj;G` | gate `<abe>_2` (top-bottom) |
| `f->g` | `aeh/cgj;B` | `h->d` | `ade/cgj;G` | brace foundation ade |
| `j->g` | `aeh/cfg;B` | `eh->be` | `abe/cfg;G` | gate `<abe>_2` |

Every branch either wins immediately (W0) or drops strictly below height 3 (to `<abe>_2`, height 2, or a brace foundation, height 0). Repeating at height 2 and height 1 reaches W0, W1, or a foundation within at most 3 Black moves (Theorem 3.4).

## 1. BR2 Blockades (11 Representatives, 44 States)

At every blockade representative (Black to move, d-frame), Black has no W0 and every legal
Black move gives Gray an immediate ejection (W0) or a safe double centre (W1).

| Blockade (B to move) | Black move | Arrival (G to move) | Gray witness |
|---|---|---|---|
| `ade/bcf;B` | `ae->ei` | `dei/bcf;G` | W0 cf=>i |
| `ade/bcf;B` | `d->h` | `aeh/bcf;G` | W0 bc=>a |
| `ade/bcf;B` | `de->ef` | `aef/bcg;G` | W0 bc=>a |
| `ade/bcf;B` | `de->hi` | `ahi/bcf;G` | W0 bc=>a |
| `ade/bcf;B` | `e->h` | `adh/bcf;G` | W0 bc=>a |
| `ade/bcf;B` | `e->i` | `adi/bcf;G` | W0 bc=>a |
| `cde/bfg;B` | `d->a` | `ace/bfg;G` | W1 fg->ef (->bef) |
| `cde/bfg;B` | `d->h` | `ceh/bfg;G` | W1 fg->ef (->bef) |
| `cde/bfg;B` | `de->hi` | `chi/bfg;G` | W1 fg->ef (->bef) |
| `cde/bfg;B` | `e->a` | `acd/bfg;G` | W1 fg->ef (->bef) |
| `cde/bfg;B` | `e->h` | `cdh/bfg;G` | W1 fg->ef (->bef) |
| `cde/bfg;B` | `e->i` | `cdi/bfg;G` | W1 fg->ef (->bef) |
| `adf/bce;B` | `d->h` | `afh/bce;G` | W0 bc=>a |
| `adf/bce;B` | `f->g` | `adg/bce;G` | W0 bc=>a |
| `adf/bce;B` | `f->i` | `adi/bce;G` | W0 bc=>a |
| `adf/bce;B` | `f->j` | `adj/bce;G` | W0 bc=>a |
| `adf/beg;B` | `d->h` | `afh/beg;G` | W0 be=>h |
| `adf/beg;B` | `f->c` | `acd/beg;G` | W1 g->f (->bef) |
| `adf/beg;B` | `f->i` | `adi/beg;G` | W1 g->f (->bef) |
| `adf/beg;B` | `f->j` | `adj/beg;G` | W1 g->f (->bef) |
| `adf/beh;B` | `f->c` | `acd/beh;G` | W1 b->f (->efh) |
| `adf/beh;B` | `f->g` | `adg/beh;G` | W1 b->f (->efh) |
| `adf/beh;B` | `f->i` | `adi/beh;G` | W1 b->f (->efh) |
| `adf/beh;B` | `f->j` | `adj/beh;G` | W1 b->f (->efh) |
| `adf/bei;B` | `d->h` | `afh/bei;G` | W0 ei=>a |
| `adf/bei;B` | `f->c` | `acd/bei;G` | W0 ei=>a |
| `adf/bei;B` | `f->g` | `adg/bei;G` | W0 ei=>a |
| `adf/bei;B` | `f->j` | `adj/bei;G` | W0 ei=>a |
| `adf/bej;B` | `d->h` | `afh/bej;G` | W0 be=>h |
| `adf/bej;B` | `f->c` | `acd/bej;G` | W1 b->f (->efj) |
| `adf/bej;B` | `f->g` | `adg/bej;G` | W1 b->f (->efj) |
| `adf/bej;B` | `f->i` | `adi/bej;G` | W1 b->f (->efj) |
| `adf/ceh;B` | `a->b` | `bdf/ceh;G` | W0 eh=>b |
| `adf/ceh;B` | `f->b` | `abd/ceh;G` | W0 eh=>b |
| `adf/ceh;B` | `f->g` | `adg/ceh;G` | W1 c->f (->efh) |
| `adf/ceh;B` | `f->i` | `adi/ceh;G` | W1 c->f (->efh) |
| `adf/ceh;B` | `f->j` | `adj/ceh;G` | W1 c->f (->efh) |
| `adf/egh;B` | `a->b` | `bdf/egh;G` | W0 eh=>b |
| `adf/egh;B` | `f->b` | `abd/egh;G` | W0 eh=>b |
| `adf/egh;B` | `f->c` | `acd/egh;G` | W1 g->f (->efh) |
| `adf/egh;B` | `f->i` | `adi/egh;G` | W1 g->f (->efh) |
| `adf/egh;B` | `f->j` | `adj/egh;G` | W1 g->f (->efh) |
| `adf/ehi;B` | `a->b` | `bdf/ehi;G` | W0 eh=>b |
| `adf/ehi;B` | `f->b` | `abd/ehi;G` | W0 ei=>a |
| `adf/ehi;B` | `f->c` | `acd/ehi;G` | W0 ei=>a |
| `adf/ehi;B` | `f->g` | `adg/ehi;G` | W0 ei=>a |
| `adf/ehi;B` | `f->j` | `adj/ehi;G` | W0 ei=>a |
| `adf/ehj;B` | `a->b` | `bdf/ehj;G` | W0 eh=>b |
| `adf/ehj;B` | `f->b` | `abd/ehj;G` | W0 eh=>b |
| `adf/ehj;B` | `f->c` | `acd/ehj;G` | W1 j->f (->efh) |
| `adf/ehj;B` | `f->g` | `adg/ehj;G` | W1 j->f (->efh) |
| `adf/ehj;B` | `f->i` | `adi/ehj;G` | W1 j->f (->efh) |

## 2. BR3 Brace Rule Check (All Non-Blockade, Non-W0 Braced Black Turns in d-Frame)

For every braced Black shape in the d-frame and every Gray triple where Black has no W0 and
is not in a BR2 blockade, Table 5 prescribes a legal move reaching W1 or a foundation.

| Shape | Black turn | BR3 move | Arrival (G to move) | Classification |
|---|---|---|---|---|
| `deg` | `deg/abc;B` | `g->f` | `def/abc;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/abf;B` | `d->h` | `egh/abf;G` | brace foundation cdf (half-turn) |
| `deg` | `deg/abh;B` | `g->f` | `def/abh;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/abi;B` | `g->f` | `def/abi;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/abj;B` | `g->f` | `def/abj;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/acf;B` | `d->h` | `egh/acf;G` | brace foundation cdf (half-turn) |
| `deg` | `deg/ach;B` | `g->f` | `def/ach;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/aci;B` | `g->f` | `def/aci;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/acj;B` | `g->f` | `def/acj;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/afh;B` | `g->c` | `cde/afh;G` | brace foundation cde |
| `deg` | `deg/afi;B` | `d->h` | `egh/afi;G` | brace foundation cdf (half-turn) |
| `deg` | `deg/afj;B` | `d->h` | `egh/afj;G` | brace foundation cdf (half-turn) |
| `deg` | `deg/ahi;B` | `g->f` | `def/ahi;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/ahj;B` | `g->f` | `def/ahj;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/aij;B` | `g->f` | `def/aij;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/bcf;B` | `d->h` | `egh/bcf;G` | brace foundation cdf (half-turn) |
| `deg` | `deg/bch;B` | `g->f` | `def/bch;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/bci;B` | `g->f` | `def/bci;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/bcj;B` | `g->f` | `def/bcj;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/bfh;B` | `d->a` | `aeg/bfh;G` | brace foundation cdf (left-right) |
| `deg` | `deg/bfi;B` | `d->a` | `aeg/bfi;G` | brace foundation cdf (left-right) |
| `deg` | `deg/bfj;B` | `d->a` | `aeg/bfj;G` | brace foundation cdf (left-right) |
| `deg` | `deg/bhi;B` | `g->f` | `def/bhi;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/bhj;B` | `g->f` | `def/bhj;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/bij;B` | `g->f` | `def/bij;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/cfh;B` | `d->a` | `aeg/cfh;G` | brace foundation cdf (left-right) |
| `deg` | `deg/cfi;B` | `d->a` | `aeg/cfi;G` | brace foundation cdf (left-right) |
| `deg` | `deg/cfj;B` | `d->a` | `aeg/cfj;G` | brace foundation cdf (left-right) |
| `deg` | `deg/chi;B` | `g->f` | `def/chi;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/chj;B` | `g->f` | `def/chj;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/cij;B` | `g->f` | `def/cij;G` | W1 (Black def, b_wait=8) |
| `deg` | `deg/fhi;B` | `d->a` | `aeg/fhi;G` | brace foundation cdf (left-right) |
| `deg` | `deg/fhj;B` | `d->a` | `aeg/fhj;G` | brace foundation cdf (left-right) |
| `deg` | `deg/fij;B` | `d->a` | `aeg/fij;G` | brace foundation cdf (left-right) |
| `deg` | `deg/hij;B` | `g->f` | `def/hij;G` | W1 (Black def, b_wait=8) |
| `bde` | `bde/acf;B` | `de->ef` | `bef/acg;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/acg;B` | `de->ef` | `bef/acg;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/aci;B` | `de->ef` | `bef/aci;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/acj;B` | `de->ef` | `bef/acj;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/afg;B` | `be->eh` | `deh/afg;G` | brace foundation ade (top-bottom) |
| `bde` | `bde/afi;B` | `de->ef` | `bef/agi;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/afj;B` | `de->ef` | `bef/agj;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/agi;B` | `de->ef` | `bef/agi;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/agj;B` | `de->ef` | `bef/agj;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/aij;B` | `de->ef` | `bef/aij;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/cfg;B` | `b->a` | `ade/cfg;G` | brace foundation ade |
| `bde` | `bde/cfi;B` | `de->ef` | `bef/cgi;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/cfj;B` | `de->ef` | `bef/cgj;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/cgi;B` | `de->ef` | `bef/cgi;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/cgj;B` | `de->ef` | `bef/cgj;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/cij;B` | `de->ef` | `bef/cij;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/fgi;B` | `b->a` | `ade/fgi;G` | brace foundation ade |
| `bde` | `bde/fgj;B` | `b->a` | `ade/fgj;G` | brace foundation ade |
| `bde` | `bde/fij;B` | `de->ef` | `bef/gij;G` | W1 (Black bef, b_wait=6) |
| `bde` | `bde/gij;B` | `de->ef` | `bef/gij;G` | W1 (Black bef, b_wait=6) |
| `bdf` | `bdf/ace;B` | `bf->fj` | `dfj/ace;G` | brace foundation cdf (top-bottom) |
| `bdf` | `bdf/acg;B` | `b->e` | `def/acg;G` | W1 (Black def, b_wait=8) |
| `bdf` | `bdf/ach;B` | `b->e` | `def/ach;G` | W1 (Black def, b_wait=8) |
| `bdf` | `bdf/aci;B` | `b->e` | `def/aci;G` | W1 (Black def, b_wait=8) |
| `bdf` | `bdf/aeg;B` | `bf->fj` | `dfj/aeg;G` | brace foundation cdf (top-bottom) |
| `bdf` | `bdf/aeh;B` | `bf->fj` | `dfj/aeh;G` | brace foundation cdf (top-bottom) |
| `bdf` | `bdf/aei;B` | `bf->fj` | `dfj/aei;G` | brace foundation cdf (top-bottom) |
| `bdf` | `bdf/agh;B` | `b->e` | `def/agh;G` | W1 (Black def, b_wait=8) |
| `bdf` | `bdf/agi;B` | `b->e` | `def/agi;G` | W1 (Black def, b_wait=8) |
| `bdf` | `bdf/ahi;B` | `b->e` | `def/ahi;G` | W1 (Black def, b_wait=8) |
| `bdf` | `bdf/ceg;B` | `bf->fj` | `dfj/ceg;G` | brace foundation cdf (top-bottom) |
| `bdf` | `bdf/ceh;B` | `bf->fj` | `dfj/ceh;G` | brace foundation cdf (top-bottom) |
| `bdf` | `bdf/cei;B` | `bf->fj` | `dfj/cei;G` | brace foundation cdf (top-bottom) |
| `bdf` | `bdf/cgh;B` | `b->e` | `def/cgh;G` | W1 (Black def, b_wait=8) |
| `bdf` | `bdf/cgi;B` | `b->e` | `def/cgi;G` | W1 (Black def, b_wait=8) |
| `bdf` | `bdf/chi;B` | `b->e` | `def/chi;G` | W1 (Black def, b_wait=8) |
| `bdf` | `bdf/egh;B` | `bf->fj` | `dfj/egh;G` | brace foundation cdf (top-bottom) |
| `bdf` | `bdf/egi;B` | `bf->fj` | `dfj/egi;G` | brace foundation cdf (top-bottom) |
| `bdf` | `bdf/ehi;B` | `b->c` | `cdf/ehi;G` | brace foundation cdf |
| `bdf` | `bdf/ghi;B` | `b->e` | `def/ghi;G` | W1 (Black def, b_wait=8) |
| `cdf` | `cdf/abe;B` | `c->g` | `dfg/abe;G` | brace foundation deg (left-right) |
| `cdf` | `cdf/abg;B` | `cf->fi` | `dfi/abg;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/abh;B` | `cf->fi` | `dfi/abh;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/abj;B` | `cf->fi` | `dfi/abj;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/aeg;B` | `c->b` | `bdf/aeg;G` | brace foundation bdf |
| `cdf` | `cdf/aeh;B` | `c->g` | `dfg/aeh;G` | brace foundation deg (left-right) |
| `cdf` | `cdf/aej;B` | `c->g` | `dfg/aej;G` | brace foundation deg (left-right) |
| `cdf` | `cdf/agh;B` | `cf->fi` | `dfi/agh;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/agj;B` | `cf->fi` | `dfi/agj;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/ahj;B` | `cf->fi` | `dfi/ahj;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/beg;B` | `cf->fi` | `dfi/beg;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/beh;B` | `cf->fi` | `dfi/beh;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/bej;B` | `cf->fi` | `dfi/bej;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/bgh;B` | `cf->fi` | `dfi/bgh;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/bgj;B` | `cf->fi` | `dfi/bgj;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/bhj;B` | `cf->fi` | `dfi/bhj;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/egh;B` | `cf->fi` | `dfi/egh;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/egj;B` | `cf->fi` | `dfi/egj;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/ehj;B` | `cf->fi` | `dfi/ehj;G` | brace foundation bdf (top-bottom) |
| `cdf` | `cdf/ghj;B` | `cf->fi` | `dfi/ghj;G` | brace foundation bdf (top-bottom) |
| `ade` | `ade/bcg;B` | `ae->ei` | `dei/bcg;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/bch;B` | `ae->ei` | `dei/bch;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/bcj;B` | `ae->ei` | `dei/bcj;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/bfg;B` | `ae->ei` | `dei/bfg;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/bfh;B` | `ae->ei` | `dei/bfh;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/bfj;B` | `ae->ei` | `dei/bfj;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/bgh;B` | `ae->ei` | `dei/bgh;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/bgj;B` | `ae->ei` | `dei/bgj;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/bhj;B` | `ae->ei` | `dei/bhj;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/cfg;B` | `a->b` | `bde/cfg;G` | brace foundation bde |
| `ade` | `ade/cfh;B` | `de->ef` | `aef/cgh;G` | W1 (Black aef, b_wait=4) |
| `ade` | `ade/cfj;B` | `de->ef` | `aef/cgj;G` | W1 (Black aef, b_wait=4) |
| `ade` | `ade/cgh;B` | `ae->ei` | `dei/cgh;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/cgj;B` | `ae->ei` | `dei/cgj;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/chj;B` | `ae->ei` | `dei/chj;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/fgh;B` | `ae->ei` | `dei/fgh;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/fgj;B` | `ae->ei` | `dei/fgj;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/fhj;B` | `ae->ei` | `dei/fhj;G` | brace foundation bde (top-bottom) |
| `ade` | `ade/ghj;B` | `ae->ei` | `dei/ghj;G` | brace foundation bde (top-bottom) |
| `adf` | `adf/bcg;B` | `a->e` | `def/bcg;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/bch;B` | `a->e` | `def/bch;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/bci;B` | `a->e` | `def/bci;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/bcj;B` | `a->e` | `def/bcj;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/bgh;B` | `a->e` | `def/bgh;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/bgi;B` | `a->e` | `def/bgi;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/bgj;B` | `a->e` | `def/bgj;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/bhi;B` | `a->e` | `def/bhi;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/bhj;B` | `a->e` | `def/bhj;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/bij;B` | `a->e` | `def/bij;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/ceg;B` | `a->b` | `bdf/ceg;G` | brace foundation bdf |
| `adf` | `adf/cei;B` | `a->b` | `bdf/cei;G` | brace foundation bdf |
| `adf` | `adf/cej;B` | `a->b` | `bdf/cej;G` | brace foundation bdf |
| `adf` | `adf/cgh;B` | `a->e` | `def/cgh;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/cgi;B` | `a->e` | `def/cgi;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/cgj;B` | `a->e` | `def/cgj;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/chi;B` | `a->e` | `def/chi;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/chj;B` | `a->e` | `def/chj;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/cij;B` | `a->e` | `def/cij;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/egi;B` | `a->b` | `bdf/egi;G` | brace foundation bdf |
| `adf` | `adf/egj;B` | `a->b` | `bdf/egj;G` | brace foundation bdf |
| `adf` | `adf/eij;B` | `a->b` | `bdf/eij;G` | brace foundation bdf |
| `adf` | `adf/ghi;B` | `a->e` | `def/ghi;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/ghj;B` | `a->e` | `def/ghj;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/gij;B` | `a->e` | `def/gij;G` | W1 (Black def, b_wait=8) |
| `adf` | `adf/hij;B` | `a->e` | `def/hij;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/abf;B` | `c->g` | `deg/abf;G` | brace foundation deg |
| `cde` | `cde/abg;B` | `c->f` | `def/abg;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/abh;B` | `c->f` | `def/abh;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/abi;B` | `c->f` | `def/abi;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/abj;B` | `c->f` | `def/abj;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/afg;B` | `c->b` | `bde/afg;G` | brace foundation bde |
| `cde` | `cde/afh;B` | `de->ef` | `cef/agh;G` | W1 (Black cef, b_wait=4) |
| `cde` | `cde/afi;B` | `de->ef` | `cef/agi;G` | W1 (Black cef, b_wait=4) |
| `cde` | `cde/afj;B` | `de->ef` | `cef/agj;G` | W1 (Black cef, b_wait=4) |
| `cde` | `cde/agh;B` | `c->f` | `def/agh;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/agi;B` | `c->f` | `def/agi;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/agj;B` | `c->f` | `def/agj;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/ahi;B` | `c->f` | `def/ahi;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/ahj;B` | `c->f` | `def/ahj;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/aij;B` | `c->f` | `def/aij;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/bfh;B` | `de->ef` | `cef/bgh;G` | W1 (Black cef, b_wait=4) |
| `cde` | `cde/bfi;B` | `de->ef` | `cef/bgi;G` | W1 (Black cef, b_wait=4) |
| `cde` | `cde/bfj;B` | `de->ef` | `cef/bgj;G` | W1 (Black cef, b_wait=4) |
| `cde` | `cde/bgh;B` | `c->f` | `def/bgh;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/bgi;B` | `c->f` | `def/bgi;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/bgj;B` | `c->f` | `def/bgj;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/bhi;B` | `c->f` | `def/bhi;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/bhj;B` | `c->f` | `def/bhj;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/bij;B` | `c->f` | `def/bij;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/fgh;B` | `c->b` | `bde/fgh;G` | brace foundation bde |
| `cde` | `cde/fgi;B` | `c->b` | `bde/fgi;G` | brace foundation bde |
| `cde` | `cde/fgj;B` | `de->hi` | `chi/fgj;G` | shuttle K0 (left-right) |
| `cde` | `cde/fhi;B` | `de->ef` | `cef/ghi;G` | W1 (Black cef, b_wait=4) |
| `cde` | `cde/fhj;B` | `de->ef` | `cef/ghj;G` | W1 (Black cef, b_wait=4) |
| `cde` | `cde/fij;B` | `de->ef` | `cef/gij;G` | W1 (Black cef, b_wait=4) |
| `cde` | `cde/ghi;B` | `c->f` | `def/ghi;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/ghj;B` | `c->f` | `def/ghj;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/gij;B` | `c->f` | `def/gij;G` | W1 (Black def, b_wait=8) |
| `cde` | `cde/hij;B` | `c->f` | `def/hij;G` | W1 (Black def, b_wait=8) |

Total framed BR3 turns checked: **174** (all arrive at W1 or a height-0 foundation).

## 3. BR4 Pre-Blockades (26 Representatives, 104 States)

Each pre-blockade representative is an admissible Gray turn from which Gray reaches a BR2
blockade in one move. Conversely, `verify_ledgers.py` checks on all admissible braced Gray
turns that no non-pre-blockade turn has a Gray move into any blockade.

| Shape | Pre-blockade (G to move) | Gray move to blockade | Blockade reached (B to move) |
|---|---|---|---|
| `ade` | `ade/bfg;G` | `g->c` | `ade/bcf;B` |
| `ade` | `ade/bfi;G` | `fi->cf` | `ade/bcf;B` |
| `ade` | `ade/bgj;G` | `gj->cf` | `ade/bcf;B` |
| `ade` | `ade/cfj;G` | `fj->bf` | `ade/bcf;B` |
| `cde` | `cde/afg;G` | `a->b` | `cde/bfg;B` |
| `cde` | `cde/bfj;G` | `j->g` | `cde/bfg;B` |
| `cde` | `cde/bgi;G` | `i->f` | `cde/bfg;B` |
| `cde` | `cde/bgj;G` | `j->f` | `cde/bfg;B` |
| `cde` | `cde/bij;G` | `ij->fg` | `cde/bfg;B` |
| `cde` | `cde/fgj;G` | `fj->bf` | `cde/bfg;B` |
| `adf` | `adf/beg;G` | `be->eh` | `adf/egh;B` |
| `adf` | `adf/beh;G` | `b->c` | `adf/ceh;B` |
| `adf` | `adf/bej;G` | `be->eh` | `adf/ehj;B` |
| `adf` | `adf/ceg;G` | `c->b` | `adf/beg;B` |
| `adf` | `adf/ceh;G` | `c->b` | `adf/beh;B` |
| `adf` | `adf/cej;G` | `c->b` | `adf/bej;B` |
| `adf` | `adf/egh;G` | `eh->be` | `adf/beg;B` |
| `adf` | `adf/ehj;G` | `eh->be` | `adf/bej;B` |
| `adf` | `adf/bgh;G` | `b->e` | `adf/egh;B` |
| `adf` | `adf/bgi;G` | `i->e` | `adf/beg;B` |
| `adf` | `adf/bhi;G` | `b->e` | `adf/ehi;B` |
| `adf` | `adf/bhj;G` | `b->e` | `adf/ehj;B` |
| `adf` | `adf/bij;G` | `i->e` | `adf/bej;B` |
| `adf` | `adf/chi;G` | `i->e` | `adf/ceh;B` |
| `adf` | `adf/ghi;G` | `i->e` | `adf/egh;B` |
| `adf` | `adf/hij;G` | `i->e` | `adf/ehj;B` |

## 4. Two Shuttles (K0, K1, K2, A0, A1)

Every legal Gray move at each named shuttle Gray turn is answered by Black W0, BR3/gate/shuttle
move to W1, a brace foundation, or another shuttle state.

| Shuttle | State (G to move) | Gray move | Black turn | Black answer | Arrival | Classification |
|---|---|---|---|---|---|---|
| K0 | `aij/deh;G` | `de->ef` | `aij/efh;B` | `ij=>h` | terminal | W0 |
| K0 | `aij/deh;G` | `e->b` | `aij/bdh;B` | `ij=>h` | terminal | W0 |
| K0 | `aij/deh;G` | `e->f` | `aij/dfh;B` | `ij=>h` | terminal | W0 |
| K0 | `aij/deh;G` | `eh->be` | `aij/bde;B` | `ij->fg` | `afg/bde;G` | shuttle K1 / brace foundation |
| K1 | `afg/bde;G` | `b->c` | `afg/cde;B` | `a->b` | `bfg/cde;G` | brace foundation bde (left-right) |
| K1 | `afg/bde;G` | `be->eh` | `afg/deh;B` | `fg->ij` | `aij/deh;G` | shuttle K0 |
| K1 | `afg/bde;G` | `d->h` | `afg/beh;B` | `fg->ef` | `aef/bdh;G` | W1 (Black aef, b_wait=4) |
| K1 | `afg/bde;G` | `de->hi` | `afg/bhi;B` | `a->e` | `efg/bhi;G` | W1 (Black efg, b_wait=8) |
| K1 | `afg/bde;G` | `e->h` | `afg/bdh;B` | `a->e` | `efg/bdh;G` | W1 (Black efg, b_wait=8) |
| K1 | `afg/bde;G` | `e->i` | `afg/bdi;B` | `a->e` | `efg/bdi;G` | W1 (Black efg, b_wait=8) |
| K2 | `aij/beh;G` | `b->c` | `aij/ceh;B` | `ij=>h` | terminal | W0 |
| K2 | `aij/beh;G` | `b->f` | `aij/efh;B` | `ij=>h` | terminal | W0 |
| K2 | `aij/beh;G` | `be->cf` | `aij/cfh;B` | `ij=>h` | terminal | W0 |
| K2 | `aij/beh;G` | `e->d` | `aij/bdh;B` | `ij=>h` | terminal | W0 |
| K2 | `aij/beh;G` | `e->f` | `aij/bfh;B` | `ij=>h` | terminal | W0 |
| K2 | `aij/beh;G` | `h->d` | `aij/bde;B` | `ij->fg` | `afg/bde;G` | shuttle K1 / brace foundation |
| A0 | `ace/dfj;G` | `d->h` | `ace/fhj;B` | `c->g` | `aeg/fhj;G` | brace foundation cdf (left-right) |
| A0 | `ace/dfj;G` | `f->b` | `ace/bdj;B` | `c->f` | `aef/bdj;G` | W1 (Black aef, b_wait=4) |
| A0 | `ace/dfj;G` | `f->g` | `ace/dgj;B` | `c->f` | `aef/dgj;G` | W1 (Black aef, b_wait=4) |
| A0 | `ace/dfj;G` | `f->i` | `ace/dij;B` | `ae=>i` | terminal | W0 |
| A0 | `ace/dfj;G` | `fj->bf` | `ace/bdf;B` | `c->g` | `aeg/bdf;G` | brace foundation cdf (left-right) |
| A0 | `ace/dfj;G` | `j->g` | `ace/dfg;B` | `c->b` | `abe/dfg;G` | shuttle A1 |
| A0 | `ace/dfj;G` | `j->i` | `ace/dfi;B` | `ae=>i` | terminal | W0 |
| A1 | `abe/dfg;G` | `d->h` | `abe/fgh;B` | `be=>h` | terminal | W0 |
| A1 | `abe/dfg;G` | `f->c` | `abe/cdg;B` | `ab=>c` | terminal | W0 |
| A1 | `abe/dfg;G` | `f->i` | `abe/dgi;B` | `ae=>i` | terminal | W0 |
| A1 | `abe/dfg;G` | `f->j` | `abe/dgj;B` | `b->f` | `aef/dgj;G` | W1 (Black aef, b_wait=4) |
| A1 | `abe/dfg;G` | `fg->ij` | `abe/dij;B` | `ae=>i` | terminal | W0 |
| A1 | `abe/dfg;G` | `g->c` | `abe/cdf;B` | `ab=>c` | terminal | W0 |
| A1 | `abe/dfg;G` | `g->j` | `abe/dfj;B` | `b->c` | `ace/dfj;G` | shuttle A0 |

## 5. Seven Layered Gates (All Admissible Non-Foundation Turns and Gray Replies)

Across the seven gate frames of Table 6, there are **122** admissible non-foundation Gray turns
with **648** total Gray reply incidences: **647** legal Gray geometric moves plus **1** compulsory
pass at the immobile turn `bei/adh;G` (whose left-right copy is `bfi/cgj;G`). Every Gray reply
either gives Black W0 (401 incidences, including every centre push and the immobile pass)
or is answered by Table 24 (247 incidences) into W1, a foundation (height 0), or a strictly lower gate.

| Gate | Gate turn (G to move) | Gray move | Black turn | Black answer | Arrival | Classification |
|---|---|---|---|---|---|---|
| `<ace>_1` | `ace/bdf;G` | `bf->fj` | `ace/dfj;B` | `c->g` | `aeg/dfj;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bdf;G` | `d->h` | `ace/bfh;B` | `c->g` | `aeg/bfh;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bdf;G` | `f->g` | `ace/bdg;B` | `c->f` | `aef/bdg;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bdf;G` | `f->i` | `ace/bdi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bdf;G` | `f->j` | `ace/bdj;B` | `c->f` | `aef/bdj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bdg;G` | `b->f` | `ace/dfg;B` | `c->b` | `abe/dfg;G` | shuttle A1 |
| `<ace>_1` | `ace/bdg;G` | `d->h` | `ace/bgh;B` | `c->f` | `aef/bgh;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bdg;G` | `g->f` | `ace/bdf;B` | `c->g` | `aeg/bdf;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bdg;G` | `g->j` | `ace/bdj;B` | `c->f` | `aef/bdj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bdh;G` | `b->f` | `ace/dfh;B` | `c->g` | `aeg/dfh;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bdh;G` | `h->i` | `ace/bdi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bdi;G` | `b->f` | `ace/dfi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bdi;G` | `d->h` | `ace/bhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bdi;G` | `i->f` | `ace/bdf;B` | `c->g` | `aeg/bdf;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bdi;G` | `i->h` | `ace/bdh;B` | `c->f` | `aef/bdh;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bdi;G` | `i->j` | `ace/bdj;B` | `c->f` | `aef/bdj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bdj;G` | `b->f` | `ace/dfj;B` | `c->g` | `aeg/dfj;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bdj;G` | `d->h` | `ace/bhj;B` | `c->f` | `aef/bhj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bdj;G` | `j->f` | `ace/bdf;B` | `c->g` | `aeg/bdf;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bdj;G` | `j->g` | `ace/bdg;B` | `c->f` | `aef/bdg;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bdj;G` | `j->i` | `ace/bdi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bfh;G` | `bf->fj` | `ace/fhj;B` | `c->g` | `aeg/fhj;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bfh;G` | `f->g` | `ace/bgh;B` | `c->f` | `aef/bgh;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bfh;G` | `f->i` | `ace/bhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bfh;G` | `f->j` | `ace/bhj;B` | `c->f` | `aef/bhj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bfh;G` | `h->d` | `ace/bdf;B` | `c->g` | `aeg/bdf;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bfh;G` | `h->i` | `ace/bfi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bfj;G` | `f->g` | `ace/bgj;B` | `c->f` | `aef/bgj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bfj;G` | `f->i` | `ace/bij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bfj;G` | `j->g` | `ace/bfg;B` | `a->d` | `cde/bfg;G` | shuttle K1 / brace foundation (left-right) |
| `<ace>_1` | `ace/bfj;G` | `j->i` | `ace/bfi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bgh;G` | `b->f` | `ace/fgh;B` | `a->d` | `cde/fgh;G` | brace foundation cde |
| `<ace>_1` | `ace/bgh;G` | `g->f` | `ace/bfh;B` | `c->g` | `aeg/bfh;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bgh;G` | `g->j` | `ace/bhj;B` | `c->f` | `aef/bhj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bgh;G` | `h->d` | `ace/bdg;B` | `c->f` | `aef/bdg;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bgh;G` | `h->i` | `ace/bgi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bgi;G` | `b->f` | `ace/fgi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bgi;G` | `g->f` | `ace/bfi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bgi;G` | `g->j` | `ace/bij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bgi;G` | `i->f` | `ace/bfg;B` | `a->d` | `cde/bfg;G` | shuttle K1 / brace foundation (left-right) |
| `<ace>_1` | `ace/bgi;G` | `i->h` | `ace/bgh;B` | `c->f` | `aef/bgh;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bgi;G` | `i->j` | `ace/bgj;B` | `c->f` | `aef/bgj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bhi;G` | `b->f` | `ace/fhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bhi;G` | `h->d` | `ace/bdi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bhi;G` | `hi->ij` | `ace/bij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bhi;G` | `i->f` | `ace/bfh;B` | `c->g` | `aeg/bfh;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bhi;G` | `i->j` | `ace/bhj;B` | `c->f` | `aef/bhj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bhj;G` | `b->f` | `ace/fhj;B` | `c->g` | `aeg/fhj;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bhj;G` | `h->d` | `ace/bdj;B` | `c->f` | `aef/bdj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bhj;G` | `h->i` | `ace/bij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bhj;G` | `j->f` | `ace/bfh;B` | `c->g` | `aeg/bfh;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bhj;G` | `j->g` | `ace/bgh;B` | `c->f` | `aef/bgh;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bhj;G` | `j->i` | `ace/bhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bij;G` | `b->f` | `ace/fij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bij;G` | `i->f` | `ace/bfj;B` | `c->g` | `aeg/bfj;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/bij;G` | `i->h` | `ace/bhj;B` | `c->f` | `aef/bhj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/bij;G` | `ij->fg` | `ace/bfg;B` | `a->d` | `cde/bfg;G` | shuttle K1 / brace foundation (left-right) |
| `<ace>_1` | `ace/bij;G` | `ij->hi` | `ace/bhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bij;G` | `j->f` | `ace/bfi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/bij;G` | `j->g` | `ace/bgi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dfg;G` | `d->h` | `ace/fgh;B` | `a->d` | `cde/fgh;G` | brace foundation cde |
| `<ace>_1` | `ace/dfg;G` | `f->b` | `ace/bdg;B` | `c->f` | `aef/bdg;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dfg;G` | `f->i` | `ace/dgi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dfg;G` | `f->j` | `ace/dgj;B` | `c->f` | `aef/dgj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dfg;G` | `fg->ij` | `ace/dij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dfg;G` | `g->j` | `ace/dfj;B` | `c->g` | `aeg/dfj;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/dfh;G` | `f->b` | `ace/bdh;B` | `c->f` | `aef/bdh;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dfh;G` | `f->g` | `ace/dgh;B` | `c->f` | `aef/dgh;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dfh;G` | `f->i` | `ace/dhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dfh;G` | `f->j` | `ace/dhj;B` | `c->f` | `aef/dhj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dfh;G` | `h->i` | `ace/dfi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dgh;G` | `g->f` | `ace/dfh;B` | `c->g` | `aeg/dfh;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/dgh;G` | `g->j` | `ace/dhj;B` | `c->f` | `aef/dhj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dgh;G` | `h->i` | `ace/dgi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dgi;G` | `d->h` | `ace/ghi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dgi;G` | `g->f` | `ace/dfi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dgi;G` | `g->j` | `ace/dij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dgi;G` | `i->f` | `ace/dfg;B` | `c->b` | `abe/dfg;G` | shuttle A1 |
| `<ace>_1` | `ace/dgi;G` | `i->h` | `ace/dgh;B` | `c->f` | `aef/dgh;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dgi;G` | `i->j` | `ace/dgj;B` | `c->f` | `aef/dgj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dgj;G` | `d->h` | `ace/ghj;B` | `c->f` | `aef/ghj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dgj;G` | `g->f` | `ace/dfj;B` | `c->g` | `aeg/dfj;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/dgj;G` | `gj->fi` | `ace/dfi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dgj;G` | `j->f` | `ace/dfg;B` | `c->b` | `abe/dfg;G` | shuttle A1 |
| `<ace>_1` | `ace/dgj;G` | `j->i` | `ace/dgi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dhi;G` | `hi->ij` | `ace/dij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dhi;G` | `i->f` | `ace/dfh;B` | `c->g` | `aeg/dfh;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/dhi;G` | `i->j` | `ace/dhj;B` | `c->f` | `aef/dhj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dhj;G` | `h->i` | `ace/dij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dhj;G` | `j->f` | `ace/dfh;B` | `c->g` | `aeg/dfh;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/dhj;G` | `j->g` | `ace/dgh;B` | `c->f` | `aef/dgh;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dhj;G` | `j->i` | `ace/dhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dij;G` | `d->h` | `ace/hij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dij;G` | `i->f` | `ace/dfj;B` | `c->g` | `aeg/dfj;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/dij;G` | `i->h` | `ace/dhj;B` | `c->f` | `aef/dhj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/dij;G` | `ij->fg` | `ace/dfg;B` | `c->b` | `abe/dfg;G` | shuttle A1 |
| `<ace>_1` | `ace/dij;G` | `ij->hi` | `ace/dhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dij;G` | `j->f` | `ace/dfi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/dij;G` | `j->g` | `ace/dgi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/fhj;G` | `f->b` | `ace/bhj;B` | `c->f` | `aef/bhj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/fhj;G` | `f->g` | `ace/ghj;B` | `c->f` | `aef/ghj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/fhj;G` | `f->i` | `ace/hij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/fhj;G` | `fj->bf` | `ace/bfh;B` | `c->g` | `aeg/bfh;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/fhj;G` | `h->d` | `ace/dfj;B` | `c->g` | `aeg/dfj;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/fhj;G` | `h->i` | `ace/fij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/fhj;G` | `j->g` | `ace/fgh;B` | `a->d` | `cde/fgh;G` | brace foundation cde |
| `<ace>_1` | `ace/fhj;G` | `j->i` | `ace/fhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/ghi;G` | `g->f` | `ace/fhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/ghi;G` | `g->j` | `ace/hij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/ghi;G` | `h->d` | `ace/dgi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/ghi;G` | `hi->ij` | `ace/gij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/ghi;G` | `i->f` | `ace/fgh;B` | `a->d` | `cde/fgh;G` | brace foundation cde |
| `<ace>_1` | `ace/ghi;G` | `i->j` | `ace/ghj;B` | `c->f` | `aef/ghj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/ghj;G` | `g->f` | `ace/fhj;B` | `c->g` | `aeg/fhj;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/ghj;G` | `gj->fi` | `ace/fhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/ghj;G` | `h->d` | `ace/dgj;B` | `c->f` | `aef/dgj;G` | W1 (Black aef, b_wait=4) |
| `<ace>_1` | `ace/ghj;G` | `h->i` | `ace/gij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/ghj;G` | `j->f` | `ace/fgh;B` | `a->d` | `cde/fgh;G` | brace foundation cde |
| `<ace>_1` | `ace/ghj;G` | `j->i` | `ace/ghi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/hij;G` | `h->d` | `ace/dij;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/hij;G` | `i->f` | `ace/fhj;B` | `c->g` | `aeg/fhj;G` | brace foundation cdf (left-right) |
| `<ace>_1` | `ace/hij;G` | `ij->fg` | `ace/fgh;B` | `a->d` | `cde/fgh;G` | brace foundation cde |
| `<ace>_1` | `ace/hij;G` | `j->f` | `ace/fhi;B` | `ae=>i` | terminal | W0 |
| `<ace>_1` | `ace/hij;G` | `j->g` | `ace/ghi;B` | `ae=>i` | terminal | W0 |
| `<afi>_1` | `afi/beg;G` | `b->c` | `afi/ceg;B` | `fi=>c` | terminal | W0 |
| `<afi>_1` | `afi/beg;G` | `be->eh` | `afi/egh;B` | `a->d` | `dfi/egh;G` | brace foundation bdf (top-bottom) |
| `<afi>_1` | `afi/beg;G` | `e->d` | `afi/bdg;B` | `a->e` | `efi/bdg;G` | W1 (Black efi, b_wait=6) |
| `<afi>_1` | `afi/beg;G` | `e->h` | `afi/bgh;B` | `a->e` | `efi/bgh;G` | W1 (Black efi, b_wait=6) |
| `<afi>_1` | `afi/beg;G` | `g->c` | `afi/bce;B` | `fi=>c` | terminal | W0 |
| `<afi>_1` | `afi/beg;G` | `g->j` | `afi/bej;B` | `a->d` | `dfi/bej;G` | brace foundation bdf (top-bottom) |
| `<afi>_1` | `afi/bej;G` | `b->c` | `afi/cej;B` | `fi=>c` | terminal | W0 |
| `<afi>_1` | `afi/bej;G` | `be->eh` | `afi/ehj;B` | `a->d` | `dfi/ehj;G` | brace foundation bdf (top-bottom) |
| `<afi>_1` | `afi/bej;G` | `e->d` | `afi/bdj;B` | `a->e` | `efi/bdj;G` | W1 (Black efi, b_wait=6) |
| `<afi>_1` | `afi/bej;G` | `e->h` | `afi/bhj;B` | `a->e` | `efi/bhj;G` | W1 (Black efi, b_wait=6) |
| `<afi>_1` | `afi/bej;G` | `j->g` | `afi/beg;B` | `a->d` | `dfi/beg;G` | brace foundation bdf (top-bottom) |
| `<afi>_1` | `afi/ceg;G` | `c->b` | `afi/beg;B` | `a->d` | `dfi/beg;G` | brace foundation bdf (top-bottom) |
| `<afi>_1` | `afi/ceg;G` | `e->b` | `afi/bcg;B` | `fi=>c` | terminal | W0 |
| `<afi>_1` | `afi/ceg;G` | `e->d` | `afi/cdg;B` | `fi=>c` | terminal | W0 |
| `<afi>_1` | `afi/ceg;G` | `e->h` | `afi/cgh;B` | `fi=>c` | terminal | W0 |
| `<afi>_1` | `afi/ceg;G` | `g->j` | `afi/cej;B` | `fi=>c` | terminal | W0 |
| `<afi>_1` | `afi/cej;G` | `c->b` | `afi/bej;B` | `a->d` | `dfi/bej;G` | brace foundation bdf (top-bottom) |
| `<afi>_1` | `afi/cej;G` | `c->g` | `afi/egj;B` | `a->d` | `dfi/egj;G` | brace foundation bdf (top-bottom) |
| `<afi>_1` | `afi/cej;G` | `e->b` | `afi/bcj;B` | `fi=>c` | terminal | W0 |
| `<afi>_1` | `afi/cej;G` | `e->d` | `afi/cdj;B` | `fi=>c` | terminal | W0 |
| `<afi>_1` | `afi/cej;G` | `e->h` | `afi/chj;B` | `fi=>c` | terminal | W0 |
| `<afi>_1` | `afi/cej;G` | `j->g` | `afi/ceg;B` | `fi=>c` | terminal | W0 |
| `<afi>_1` | `afi/egj;G` | `e->b` | `afi/bgj;B` | `a->e` | `efi/bgj;G` | W1 (Black efi, b_wait=6) |
| `<afi>_1` | `afi/egj;G` | `e->d` | `afi/dgj;B` | `a->e` | `efi/dgj;G` | W1 (Black efi, b_wait=6) |
| `<afi>_1` | `afi/egj;G` | `e->h` | `afi/ghj;B` | `a->e` | `efi/ghj;G` | W1 (Black efi, b_wait=6) |
| `<afi>_1` | `afi/egj;G` | `g->c` | `afi/cej;B` | `fi=>c` | terminal | W0 |
| `<abf>_1` | `abf/cde;G` | `c->g` | `abf/deg;B` | `ab->bc` | `bcf/deg;G` | shuttle A1 (left-right) |
| `<abf>_1` | `abf/cde;G` | `d->h` | `abf/ceh;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cde;G` | `de->ef` | `abg/cef;B` | `ab=>c` | terminal | W0 (after centre push) |
| `<abf>_1` | `abf/cde;G` | `de->hi` | `abf/chi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cde;G` | `e->h` | `abf/cdh;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cde;G` | `e->i` | `abf/cdi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdg;G` | `d->e` | `abf/ceg;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdg;G` | `d->h` | `abf/cgh;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdg;G` | `g->j` | `abf/cdj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdh;G` | `c->g` | `abf/dgh;B` | `a->e` | `bef/dgh;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/cdh;G` | `d->e` | `abf/ceh;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdh;G` | `dh->ei` | `abf/cei;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdh;G` | `h->e` | `abf/cde;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdh;G` | `h->i` | `abf/cdi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdi;G` | `c->g` | `abf/dgi;B` | `a->e` | `bef/dgi;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/cdi;G` | `d->e` | `abf/cei;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdi;G` | `d->h` | `abf/chi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdi;G` | `i->e` | `abf/cde;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdi;G` | `i->h` | `abf/cdh;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdi;G` | `i->j` | `abf/cdj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdj;G` | `c->g` | `abf/dgj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/cdj;G` | `d->e` | `abf/cej;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdj;G` | `d->h` | `abf/chj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdj;G` | `j->g` | `abf/cdg;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cdj;G` | `j->i` | `abf/cdi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/ceg;G` | `e->d` | `abf/cdg;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/ceg;G` | `e->h` | `abf/cgh;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/ceg;G` | `e->i` | `abf/cgi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/ceg;G` | `g->j` | `abf/cej;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cej;G` | `c->g` | `abf/egj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/cej;G` | `e->d` | `abf/cdj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cej;G` | `e->h` | `abf/chj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cej;G` | `e->i` | `abf/cij;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cej;G` | `j->g` | `abf/ceg;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cej;G` | `j->i` | `abf/cei;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cgh;G` | `g->j` | `abf/chj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cgh;G` | `h->d` | `abf/cdg;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cgh;G` | `h->e` | `abf/ceg;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cgh;G` | `h->i` | `abf/cgi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cgi;G` | `g->j` | `abf/cij;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cgi;G` | `i->e` | `abf/ceg;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cgi;G` | `i->h` | `abf/cgh;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cgi;G` | `i->j` | `abf/cgj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cgj;G` | `j->i` | `abf/cgi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/chi;G` | `c->g` | `abf/ghi;B` | `a->e` | `bef/ghi;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/chi;G` | `h->d` | `abf/cdi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/chi;G` | `h->e` | `abf/cei;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/chi;G` | `hi->de` | `abf/cde;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/chi;G` | `hi->ij` | `abf/cij;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/chi;G` | `i->e` | `abf/ceh;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/chi;G` | `i->j` | `abf/chj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/chj;G` | `c->g` | `abf/ghj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/chj;G` | `h->d` | `abf/cdj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/chj;G` | `h->e` | `abf/cej;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/chj;G` | `h->i` | `abf/cij;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/chj;G` | `j->g` | `abf/cgh;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/chj;G` | `j->i` | `abf/chi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cij;G` | `c->g` | `abf/gij;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/cij;G` | `i->e` | `abf/cej;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cij;G` | `i->h` | `abf/chj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cij;G` | `ij->hi` | `abf/chi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/cij;G` | `j->g` | `abf/cgi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/deg;G` | `d->h` | `abf/egh;B` | `b->c` | `acf/egh;G` | shuttle A0 (left-right) |
| `<abf>_1` | `abf/deg;G` | `de->hi` | `abf/ghi;B` | `a->e` | `bef/ghi;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/deg;G` | `e->h` | `abf/dgh;B` | `a->e` | `bef/dgh;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/deg;G` | `e->i` | `abf/dgi;B` | `a->e` | `bef/dgi;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/deg;G` | `g->c` | `abf/cde;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/deg;G` | `g->j` | `abf/dej;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/dgh;G` | `d->e` | `abf/egh;B` | `b->c` | `acf/egh;G` | shuttle A0 (left-right) |
| `<abf>_1` | `abf/dgh;G` | `dh->ei` | `abf/egi;B` | `a->d` | `bdf/egi;G` | brace foundation bdf |
| `<abf>_1` | `abf/dgh;G` | `g->c` | `abf/cdh;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/dgh;G` | `g->j` | `abf/dhj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/dgh;G` | `h->e` | `abf/deg;B` | `ab->bc` | `bcf/deg;G` | shuttle A1 (left-right) |
| `<abf>_1` | `abf/dgh;G` | `h->i` | `abf/dgi;B` | `a->e` | `bef/dgi;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/dgi;G` | `d->e` | `abf/egi;B` | `a->d` | `bdf/egi;G` | brace foundation bdf |
| `<abf>_1` | `abf/dgi;G` | `d->h` | `abf/ghi;B` | `a->e` | `bef/ghi;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/dgi;G` | `g->c` | `abf/cdi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/dgi;G` | `g->j` | `abf/dij;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/dgi;G` | `i->e` | `abf/deg;B` | `ab->bc` | `bcf/deg;G` | shuttle A1 (left-right) |
| `<abf>_1` | `abf/dgi;G` | `i->h` | `abf/dgh;B` | `a->e` | `bef/dgh;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/dgi;G` | `i->j` | `abf/dgj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/dgj;G` | `d->e` | `abf/egj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/dgj;G` | `d->h` | `abf/ghj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/dgj;G` | `g->c` | `abf/cdj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/dgj;G` | `j->i` | `abf/dgi;B` | `a->e` | `bef/dgi;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/egj;G` | `e->d` | `abf/dgj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/egj;G` | `e->h` | `abf/ghj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/egj;G` | `e->i` | `abf/gij;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/egj;G` | `g->c` | `abf/cej;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/egj;G` | `j->i` | `abf/egi;B` | `a->d` | `bdf/egi;G` | brace foundation bdf |
| `<abf>_1` | `abf/ghi;G` | `g->c` | `abf/chi;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/ghi;G` | `g->j` | `abf/hij;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/ghi;G` | `h->d` | `abf/dgi;B` | `a->e` | `bef/dgi;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/ghi;G` | `h->e` | `abf/egi;B` | `a->d` | `bdf/egi;G` | brace foundation bdf |
| `<abf>_1` | `abf/ghi;G` | `hi->de` | `abf/deg;B` | `ab->bc` | `bcf/deg;G` | shuttle A1 (left-right) |
| `<abf>_1` | `abf/ghi;G` | `hi->ij` | `abf/gij;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/ghi;G` | `i->e` | `abf/egh;B` | `b->c` | `acf/egh;G` | shuttle A0 (left-right) |
| `<abf>_1` | `abf/ghi;G` | `i->j` | `abf/ghj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/ghj;G` | `g->c` | `abf/chj;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/ghj;G` | `h->d` | `abf/dgj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/ghj;G` | `h->e` | `abf/egj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/ghj;G` | `h->i` | `abf/gij;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/ghj;G` | `j->i` | `abf/ghi;B` | `a->e` | `bef/ghi;G` | W1 (Black bef, b_wait=6) |
| `<abf>_1` | `abf/gij;G` | `g->c` | `abf/cij;B` | `ab=>c` | terminal | W0 |
| `<abf>_1` | `abf/gij;G` | `i->e` | `abf/egj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/gij;G` | `i->h` | `abf/ghj;B` | `bf=>j` | terminal | W0 |
| `<abf>_1` | `abf/gij;G` | `ij->hi` | `abf/ghi;B` | `a->e` | `bef/ghi;G` | W1 (Black bef, b_wait=6) |
| `<abe>_2` | `abe/cdf;G` | `c->g` | `abe/dfg;B` | `b->c` | `ace/dfg;G` | gate `<ace>_1` |
| `<abe>_2` | `abe/cdf;G` | `cf->fi` | `abe/dfi;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/cdf;G` | `cf->gj` | `abe/dgj;B` | `b->f` | `aef/dgj;G` | W1 (Black aef, b_wait=4) |
| `<abe>_2` | `abe/cdf;G` | `d->h` | `abe/cfh;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdf;G` | `f->g` | `abe/cdg;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdf;G` | `f->i` | `abe/cdi;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdf;G` | `f->j` | `abe/cdj;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdg;G` | `c->f` | `abe/dfg;B` | `b->c` | `ace/dfg;G` | gate `<ace>_1` |
| `<abe>_2` | `abe/cdg;G` | `cg->fj` | `abe/dfj;B` | `b->c` | `ace/dfj;G` | shuttle A0 |
| `<abe>_2` | `abe/cdg;G` | `d->h` | `abe/cgh;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdg;G` | `g->f` | `abe/cdf;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdg;G` | `g->j` | `abe/cdj;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdh;G` | `c->f` | `abe/dfh;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/cdh;G` | `c->g` | `abe/dgh;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/cdh;G` | `h->i` | `abe/cdi;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdi;G` | `c->f` | `abe/dfi;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/cdi;G` | `c->g` | `abe/dgi;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/cdi;G` | `d->h` | `abe/chi;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdi;G` | `i->f` | `abe/cdf;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdi;G` | `i->h` | `abe/cdh;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdi;G` | `i->j` | `abe/cdj;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdj;G` | `c->f` | `abe/dfj;B` | `b->c` | `ace/dfj;G` | shuttle A0 |
| `<abe>_2` | `abe/cdj;G` | `c->g` | `abe/dgj;B` | `b->f` | `aef/dgj;G` | W1 (Black aef, b_wait=4) |
| `<abe>_2` | `abe/cdj;G` | `d->h` | `abe/chj;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdj;G` | `j->f` | `abe/cdf;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdj;G` | `j->g` | `abe/cdg;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cdj;G` | `j->i` | `abe/cdi;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cfg;G` | `cf->fi` | `abe/fgi;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/cfg;G` | `f->i` | `abe/cgi;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cfg;G` | `f->j` | `abe/cgj;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cfg;G` | `fg->ef` | `abd/cef;B` | `ab=>c` | terminal | W0 (after centre push) |
| `<abe>_2` | `abe/cfg;G` | `fg->ij` | `abe/cij;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/cfg;G` | `g->j` | `abe/cfj;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/dfh;G` | `f->c` | `abe/cdh;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/dfh;G` | `f->g` | `abe/dgh;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dfh;G` | `f->i` | `abe/dhi;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dfh;G` | `f->j` | `abe/dhj;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dfh;G` | `h->i` | `abe/dfi;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/dfi;G` | `d->h` | `abe/fhi;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dfi;G` | `f->c` | `abe/cdi;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/dfi;G` | `f->g` | `abe/dgi;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/dfi;G` | `f->j` | `abe/dij;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/dfi;G` | `fi->cf` | `abe/cdf;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/dfi;G` | `fi->gj` | `abe/dgj;B` | `b->f` | `aef/dgj;G` | W1 (Black aef, b_wait=4) |
| `<abe>_2` | `abe/dfi;G` | `i->h` | `abe/dfh;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dfi;G` | `i->j` | `abe/dfj;B` | `b->c` | `ace/dfj;G` | shuttle A0 |
| `<abe>_2` | `abe/dgh;G` | `g->c` | `abe/cdh;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/dgh;G` | `g->f` | `abe/dfh;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dgh;G` | `g->j` | `abe/dhj;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dgh;G` | `h->i` | `abe/dgi;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/dgi;G` | `d->h` | `abe/ghi;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dgi;G` | `g->c` | `abe/cdi;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/dgi;G` | `g->f` | `abe/dfi;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/dgi;G` | `g->j` | `abe/dij;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/dgi;G` | `i->f` | `abe/dfg;B` | `b->c` | `ace/dfg;G` | gate `<ace>_1` |
| `<abe>_2` | `abe/dgi;G` | `i->h` | `abe/dgh;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dgi;G` | `i->j` | `abe/dgj;B` | `b->f` | `aef/dgj;G` | W1 (Black aef, b_wait=4) |
| `<abe>_2` | `abe/dgj;G` | `d->h` | `abe/ghj;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dgj;G` | `g->c` | `abe/cdj;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/dgj;G` | `g->f` | `abe/dfj;B` | `b->c` | `ace/dfj;G` | shuttle A0 |
| `<abe>_2` | `abe/dgj;G` | `gj->cf` | `abe/cdf;B` | `ab=>c` | terminal | W0 |
| `<abe>_2` | `abe/dgj;G` | `gj->fi` | `abe/dfi;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/dgj;G` | `j->f` | `abe/dfg;B` | `b->c` | `ace/dfg;G` | gate `<ace>_1` |
| `<abe>_2` | `abe/dgj;G` | `j->i` | `abe/dgi;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/dhi;G` | `hi->ij` | `abe/dij;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/dhi;G` | `i->f` | `abe/dfh;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dhi;G` | `i->j` | `abe/dhj;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dhj;G` | `h->i` | `abe/dij;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/dhj;G` | `j->f` | `abe/dfh;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dhj;G` | `j->g` | `abe/dgh;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dhj;G` | `j->i` | `abe/dhi;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dij;G` | `d->h` | `abe/hij;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dij;G` | `i->f` | `abe/dfj;B` | `b->c` | `ace/dfj;G` | shuttle A0 |
| `<abe>_2` | `abe/dij;G` | `i->h` | `abe/dhj;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dij;G` | `ij->fg` | `abe/dfg;B` | `b->c` | `ace/dfg;G` | gate `<ace>_1` |
| `<abe>_2` | `abe/dij;G` | `ij->hi` | `abe/dhi;B` | `be=>h` | terminal | W0 |
| `<abe>_2` | `abe/dij;G` | `j->f` | `abe/dfi;B` | `ae=>i` | terminal | W0 |
| `<abe>_2` | `abe/dij;G` | `j->g` | `abe/dgi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/bdg;G` | `b->c` | `aej/cdg;B` | `j->f` | `aef/cdg;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/bdg;G` | `b->f` | `aej/dfg;B` | `ae->ei` | `eij/dfg;G` | gate `<abf>_1` (half-turn) |
| `<aej>_2` | `aej/bdg;G` | `d->h` | `aej/bgh;B` | `j->f` | `aef/bgh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/bdg;G` | `g->c` | `aej/bcd;B` | `ae->ei` | `eij/bcd;G` | gate `<abf>_1` (half-turn) |
| `<aej>_2` | `aej/bdg;G` | `g->f` | `aej/bdf;B` | `j->g` | `aeg/bdf;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/bdh;G` | `b->c` | `aej/cdh;B` | `j->f` | `aef/cdh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/bdh;G` | `b->f` | `aej/dfh;B` | `j->g` | `aeg/dfh;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/bdh;G` | `h->i` | `aej/bdi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/bdi;G` | `b->c` | `aej/cdi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/bdi;G` | `b->f` | `aej/dfi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/bdi;G` | `d->h` | `aej/bhi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/bdi;G` | `i->f` | `aej/bdf;B` | `j->g` | `aeg/bdf;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/bdi;G` | `i->h` | `aej/bdh;B` | `j->f` | `aef/bdh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/bgh;G` | `b->c` | `aej/cgh;B` | `j->f` | `aef/cgh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/bgh;G` | `b->f` | `aej/fgh;B` | `ae->ei` | `eij/fgh;G` | gate `<abf>_1` (half-turn) |
| `<aej>_2` | `aej/bgh;G` | `g->c` | `aej/bch;B` | `a->d` | `dej/bch;G` | brace foundation cde (top-bottom) |
| `<aej>_2` | `aej/bgh;G` | `g->f` | `aej/bfh;B` | `j->g` | `aeg/bfh;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/bgh;G` | `h->d` | `aej/bdg;B` | `j->f` | `aef/bdg;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/bgh;G` | `h->i` | `aej/bgi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cdf;G` | `c->b` | `aej/bdf;B` | `j->g` | `aeg/bdf;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/cdf;G` | `c->g` | `aej/dfg;B` | `ae->ei` | `eij/dfg;G` | gate `<abf>_1` (half-turn) |
| `<aej>_2` | `aej/cdf;G` | `cf->fi` | `aej/dfi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cdf;G` | `d->h` | `aej/cfh;B` | `j->g` | `aeg/cfh;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/cdf;G` | `f->b` | `aej/bcd;B` | `ae->ei` | `eij/bcd;G` | gate `<abf>_1` (half-turn) |
| `<aej>_2` | `aej/cdf;G` | `f->g` | `aej/cdg;B` | `j->f` | `aef/cdg;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/cdf;G` | `f->i` | `aej/cdi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cdg;G` | `c->b` | `aej/bdg;B` | `j->f` | `aef/bdg;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/cdg;G` | `c->f` | `aej/dfg;B` | `ae->ei` | `eij/dfg;G` | gate `<abf>_1` (half-turn) |
| `<aej>_2` | `aej/cdg;G` | `cg->bf` | `aej/bdf;B` | `j->g` | `aeg/bdf;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/cdg;G` | `d->h` | `aej/cgh;B` | `j->f` | `aef/cgh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/cdg;G` | `g->f` | `aej/cdf;B` | `j->g` | `aeg/cdf;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/cdh;G` | `c->b` | `aej/bdh;B` | `j->f` | `aef/bdh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/cdh;G` | `c->f` | `aej/dfh;B` | `j->g` | `aeg/dfh;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/cdh;G` | `c->g` | `aej/dgh;B` | `j->f` | `aef/dgh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/cdh;G` | `h->i` | `aej/cdi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cdi;G` | `c->b` | `aej/bdi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cdi;G` | `c->f` | `aej/dfi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cdi;G` | `c->g` | `aej/dgi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cdi;G` | `d->h` | `aej/chi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cdi;G` | `i->f` | `aej/cdf;B` | `j->g` | `aeg/cdf;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/cdi;G` | `i->h` | `aej/cdh;B` | `j->f` | `aef/cdh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/cfh;G` | `c->b` | `aej/bfh;B` | `j->g` | `aeg/bfh;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/cfh;G` | `c->g` | `aej/fgh;B` | `ae->ei` | `eij/fgh;G` | gate `<abf>_1` (half-turn) |
| `<aej>_2` | `aej/cfh;G` | `cf->fi` | `aej/fhi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cfh;G` | `f->b` | `aej/bch;B` | `a->d` | `dej/bch;G` | brace foundation cde (top-bottom) |
| `<aej>_2` | `aej/cfh;G` | `f->g` | `aej/cgh;B` | `j->f` | `aef/cgh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/cfh;G` | `f->i` | `aej/chi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cfh;G` | `h->d` | `aej/cdf;B` | `j->g` | `aeg/cdf;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/cfh;G` | `h->i` | `aej/cfi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cfi;G` | `c->b` | `aej/bfi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cfi;G` | `c->g` | `aej/fgi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cfi;G` | `f->b` | `aej/bci;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cfi;G` | `f->g` | `aej/cgi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cfi;G` | `i->h` | `aej/cfh;B` | `j->g` | `aeg/cfh;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/cgh;G` | `c->b` | `aej/bgh;B` | `j->f` | `aef/bgh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/cgh;G` | `c->f` | `aej/fgh;B` | `ae->ei` | `eij/fgh;G` | gate `<abf>_1` (half-turn) |
| `<aej>_2` | `aej/cgh;G` | `cg->bf` | `aej/bfh;B` | `j->g` | `aeg/bfh;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/cgh;G` | `g->f` | `aej/cfh;B` | `j->g` | `aeg/cfh;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/cgh;G` | `h->d` | `aej/cdg;B` | `j->f` | `aef/cdg;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/cgh;G` | `h->i` | `aej/cgi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cgi;G` | `c->b` | `aej/bgi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cgi;G` | `c->f` | `aej/fgi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cgi;G` | `cg->bf` | `aej/bfi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cgi;G` | `g->f` | `aej/cfi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/cgi;G` | `i->f` | `aej/cfg;B` | `e->b` | `abj/cfg;G` | shuttle K0 (half-turn) |
| `<aej>_2` | `aej/cgi;G` | `i->h` | `aej/cgh;B` | `j->f` | `aef/cgh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/dfg;G` | `d->h` | `aej/fgh;B` | `ae->ei` | `eij/fgh;G` | gate `<abf>_1` (half-turn) |
| `<aej>_2` | `aej/dfg;G` | `f->b` | `aej/bdg;B` | `j->f` | `aef/bdg;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/dfg;G` | `f->c` | `aej/cdg;B` | `j->f` | `aef/cdg;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/dfg;G` | `f->i` | `aej/dgi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/dfg;G` | `fg->bc` | `aej/bcd;B` | `ae->ei` | `eij/bcd;G` | gate `<abf>_1` (half-turn) |
| `<aej>_2` | `aej/dfg;G` | `g->c` | `aej/cdf;B` | `j->g` | `aeg/cdf;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/dfh;G` | `f->b` | `aej/bdh;B` | `j->f` | `aef/bdh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/dfh;G` | `f->c` | `aej/cdh;B` | `j->f` | `aef/cdh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/dfh;G` | `f->g` | `aej/dgh;B` | `j->f` | `aef/dgh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/dfh;G` | `f->i` | `aej/dhi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/dfh;G` | `h->i` | `aej/dfi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/dfi;G` | `d->h` | `aej/fhi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/dfi;G` | `f->b` | `aej/bdi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/dfi;G` | `f->c` | `aej/cdi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/dfi;G` | `f->g` | `aej/dgi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/dfi;G` | `fi->cf` | `aej/cdf;B` | `j->g` | `aeg/cdf;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/dfi;G` | `i->h` | `aej/dfh;B` | `j->g` | `aeg/dfh;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/dgh;G` | `g->c` | `aej/cdh;B` | `j->f` | `aef/cdh;G` | W1 (Black aef, b_wait=4) |
| `<aej>_2` | `aej/dgh;G` | `g->f` | `aej/dfh;B` | `j->g` | `aeg/dfh;G` | brace foundation cdf (left-right) |
| `<aej>_2` | `aej/dgh;G` | `h->i` | `aej/dgi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/dgi;G` | `d->h` | `aej/ghi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/dgi;G` | `g->c` | `aej/cdi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/dgi;G` | `g->f` | `aej/dfi;B` | `ae=>i` | terminal | W0 |
| `<aej>_2` | `aej/dgi;G` | `i->f` | `aej/dfg;B` | `ae->ei` | `eij/dfg;G` | gate `<abf>_1` (half-turn) |
| `<aej>_2` | `aej/dgi;G` | `i->h` | `aej/dgh;B` | `j->f` | `aef/dgh;G` | W1 (Black aef, b_wait=4) |
| `<aeh>_3` | `aeh/bdf;G` | `b->c` | `aeh/cdf;B` | `eh->be` | `abe/cdf;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/bdf;G` | `bf->cg` | `aeh/cdg;B` | `eh->be` | `abe/cdg;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/bdf;G` | `bf->fj` | `aeh/dfj;B` | `ae->ei` | `ehi/dfj;G` | gate `<abe>_2` (top-bottom) |
| `<aeh>_3` | `aeh/bdf;G` | `f->c` | `aeh/bcd;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bdf;G` | `f->g` | `aeh/bdg;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bdf;G` | `f->i` | `aeh/bdi;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bdf;G` | `f->j` | `aeh/bdj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bdg;G` | `b->c` | `aeh/cdg;B` | `eh->be` | `abe/cdg;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/bdg;G` | `b->f` | `aeh/dfg;B` | `eh->be` | `abe/dfg;G` | shuttle A1 |
| `<aeh>_3` | `aeh/bdg;G` | `g->c` | `aeh/bcd;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bdg;G` | `g->f` | `aeh/bdf;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bdg;G` | `g->j` | `aeh/bdj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bdi;G` | `b->c` | `aeh/cdi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/bdi;G` | `b->f` | `aeh/dfi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/bdi;G` | `i->f` | `aeh/bdf;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bdi;G` | `i->j` | `aeh/bdj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bdj;G` | `b->c` | `aeh/cdj;B` | `eh->be` | `abe/cdj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/bdj;G` | `b->f` | `aeh/dfj;B` | `ae->ei` | `ehi/dfj;G` | gate `<abe>_2` (top-bottom) |
| `<aeh>_3` | `aeh/bdj;G` | `j->f` | `aeh/bdf;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bdj;G` | `j->g` | `aeh/bdg;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bdj;G` | `j->i` | `aeh/bdi;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bfi;G` | `b->c` | `aeh/cfi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/bfi;G` | `bf->cg` | `aeh/cgi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/bfi;G` | `bf->fj` | `aeh/fij;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/bfi;G` | `f->c` | `aeh/bci;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bfi;G` | `f->g` | `aeh/bgi;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bfi;G` | `f->j` | `aeh/bij;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bfi;G` | `fi->cf` | `aeh/bcf;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bfi;G` | `fi->gj` | `aeh/bgj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bfi;G` | `i->j` | `aeh/bfj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bgi;G` | `b->c` | `aeh/cgi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/bgi;G` | `b->f` | `aeh/fgi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/bgi;G` | `g->c` | `aeh/bci;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bgi;G` | `g->f` | `aeh/bfi;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bgi;G` | `g->j` | `aeh/bij;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bgi;G` | `i->f` | `aeh/bfg;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bgi;G` | `i->j` | `aeh/bgj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bgj;G` | `b->c` | `aeh/cgj;B` | `h->d` | `ade/cgj;G` | brace foundation ade |
| `<aeh>_3` | `aeh/bgj;G` | `b->f` | `aeh/fgj;B` | `ae->ei` | `ehi/fgj;G` | gate `<abe>_2` (top-bottom) |
| `<aeh>_3` | `aeh/bgj;G` | `g->c` | `aeh/bcj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bgj;G` | `g->f` | `aeh/bfj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bgj;G` | `gj->cf` | `aeh/bcf;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bgj;G` | `gj->fi` | `aeh/bfi;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bgj;G` | `j->f` | `aeh/bfg;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/bgj;G` | `j->i` | `aeh/bgi;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cdf;G` | `c->b` | `aeh/bdf;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cdf;G` | `c->g` | `aeh/dfg;B` | `eh->be` | `abe/dfg;G` | shuttle A1 |
| `<aeh>_3` | `aeh/cdf;G` | `cf->fi` | `aeh/dfi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cdf;G` | `cf->gj` | `aeh/dgj;B` | `eh->be` | `abe/dgj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cdf;G` | `f->b` | `aeh/bcd;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cdf;G` | `f->g` | `aeh/cdg;B` | `eh->be` | `abe/cdg;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cdf;G` | `f->i` | `aeh/cdi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cdf;G` | `f->j` | `aeh/cdj;B` | `eh->be` | `abe/cdj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cdg;G` | `c->b` | `aeh/bdg;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cdg;G` | `c->f` | `aeh/dfg;B` | `eh->be` | `abe/dfg;G` | shuttle A1 |
| `<aeh>_3` | `aeh/cdg;G` | `cg->bf` | `aeh/bdf;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cdg;G` | `cg->fj` | `aeh/dfj;B` | `ae->ei` | `ehi/dfj;G` | gate `<abe>_2` (top-bottom) |
| `<aeh>_3` | `aeh/cdg;G` | `g->f` | `aeh/cdf;B` | `eh->be` | `abe/cdf;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cdg;G` | `g->j` | `aeh/cdj;B` | `eh->be` | `abe/cdj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cdi;G` | `c->b` | `aeh/bdi;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cdi;G` | `c->f` | `aeh/dfi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cdi;G` | `c->g` | `aeh/dgi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cdi;G` | `i->f` | `aeh/cdf;B` | `eh->be` | `abe/cdf;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cdi;G` | `i->j` | `aeh/cdj;B` | `eh->be` | `abe/cdj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cdj;G` | `c->b` | `aeh/bdj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cdj;G` | `c->f` | `aeh/dfj;B` | `ae->ei` | `ehi/dfj;G` | gate `<abe>_2` (top-bottom) |
| `<aeh>_3` | `aeh/cdj;G` | `c->g` | `aeh/dgj;B` | `eh->be` | `abe/dgj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cdj;G` | `j->f` | `aeh/cdf;B` | `eh->be` | `abe/cdf;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cdj;G` | `j->g` | `aeh/cdg;B` | `eh->be` | `abe/cdg;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cdj;G` | `j->i` | `aeh/cdi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cfj;G` | `c->b` | `aeh/bfj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cfj;G` | `c->g` | `aeh/fgj;B` | `ae->ei` | `ehi/fgj;G` | gate `<abe>_2` (top-bottom) |
| `<aeh>_3` | `aeh/cfj;G` | `cf->fi` | `aeh/fij;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cfj;G` | `f->b` | `aeh/bcj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cfj;G` | `f->g` | `aeh/cgj;B` | `h->d` | `ade/cgj;G` | brace foundation ade |
| `<aeh>_3` | `aeh/cfj;G` | `f->i` | `aeh/cij;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cfj;G` | `fj->bf` | `aeh/bcf;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cfj;G` | `j->g` | `aeh/cfg;B` | `eh->be` | `abe/cfg;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cfj;G` | `j->i` | `aeh/cfi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cgi;G` | `c->b` | `aeh/bgi;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cgi;G` | `c->f` | `aeh/fgi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cgi;G` | `cg->bf` | `aeh/bfi;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/cgi;G` | `cg->fj` | `aeh/fij;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cgi;G` | `g->f` | `aeh/cfi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cgi;G` | `g->j` | `aeh/cij;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/cgi;G` | `i->f` | `aeh/cfg;B` | `eh->be` | `abe/cfg;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/cgi;G` | `i->j` | `aeh/cgj;B` | `h->d` | `ade/cgj;G` | brace foundation ade |
| `<aeh>_3` | `aeh/dfg;G` | `f->b` | `aeh/bdg;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/dfg;G` | `f->c` | `aeh/cdg;B` | `eh->be` | `abe/cdg;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/dfg;G` | `f->i` | `aeh/dgi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/dfg;G` | `f->j` | `aeh/dgj;B` | `eh->be` | `abe/dgj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/dfg;G` | `fg->bc` | `aeh/bcd;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/dfg;G` | `fg->ij` | `aeh/dij;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/dfg;G` | `g->c` | `aeh/cdf;B` | `eh->be` | `abe/cdf;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/dfg;G` | `g->j` | `aeh/dfj;B` | `ae->ei` | `ehi/dfj;G` | gate `<abe>_2` (top-bottom) |
| `<aeh>_3` | `aeh/dfi;G` | `f->b` | `aeh/bdi;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/dfi;G` | `f->c` | `aeh/cdi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/dfi;G` | `f->g` | `aeh/dgi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/dfi;G` | `f->j` | `aeh/dij;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/dfi;G` | `fi->cf` | `aeh/cdf;B` | `eh->be` | `abe/cdf;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/dfi;G` | `fi->gj` | `aeh/dgj;B` | `eh->be` | `abe/dgj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/dfi;G` | `i->j` | `aeh/dfj;B` | `ae->ei` | `ehi/dfj;G` | gate `<abe>_2` (top-bottom) |
| `<aeh>_3` | `aeh/dfj;G` | `f->b` | `aeh/bdj;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/dfj;G` | `f->c` | `aeh/cdj;B` | `eh->be` | `abe/cdj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/dfj;G` | `f->g` | `aeh/dgj;B` | `eh->be` | `abe/dgj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/dfj;G` | `f->i` | `aeh/dij;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/dfj;G` | `fj->bf` | `aeh/bdf;B` | `eh=>b` | terminal | W0 |
| `<aeh>_3` | `aeh/dfj;G` | `fj->cg` | `aeh/cdg;B` | `eh->be` | `abe/cdg;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/dfj;G` | `j->g` | `aeh/dfg;B` | `eh->be` | `abe/dfg;G` | shuttle A1 |
| `<aeh>_3` | `aeh/dfj;G` | `j->i` | `aeh/dfi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/dgi;G` | `g->c` | `aeh/cdi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/dgi;G` | `g->f` | `aeh/dfi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/dgi;G` | `g->j` | `aeh/dij;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/dgi;G` | `i->f` | `aeh/dfg;B` | `eh->be` | `abe/dfg;G` | shuttle A1 |
| `<aeh>_3` | `aeh/dgi;G` | `i->j` | `aeh/dgj;B` | `eh->be` | `abe/dgj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/dgj;G` | `g->c` | `aeh/cdj;B` | `eh->be` | `abe/cdj;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/dgj;G` | `g->f` | `aeh/dfj;B` | `ae->ei` | `ehi/dfj;G` | gate `<abe>_2` (top-bottom) |
| `<aeh>_3` | `aeh/dgj;G` | `gj->cf` | `aeh/cdf;B` | `eh->be` | `abe/cdf;G` | gate `<abe>_2` |
| `<aeh>_3` | `aeh/dgj;G` | `gj->fi` | `aeh/dfi;B` | `ae=>i` | terminal | W0 |
| `<aeh>_3` | `aeh/dgj;G` | `j->f` | `aeh/dfg;B` | `eh->be` | `abe/dfg;G` | shuttle A1 |
| `<aeh>_3` | `aeh/dgj;G` | `j->i` | `aeh/dgi;B` | `ae=>i` | terminal | W0 |
| `<bei>_3` | `bei/acd;G` | `c->f` | `bei/adf;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/acd;G` | `c->g` | `bei/adg;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/acd;G` | `d->h` | `bei/ach;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/acg;G` | `a->d` | `bei/cdg;B` | `i->f` | `bef/cdg;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/acg;G` | `c->f` | `bei/afg;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/acg;G` | `cg->fj` | `bei/afj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/acg;G` | `g->f` | `bei/acf;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/acg;G` | `g->j` | `bei/acj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/ach;G` | `a->d` | `bei/cdh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/ach;G` | `c->f` | `bei/afh;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/ach;G` | `c->g` | `bei/agh;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/ach;G` | `h->d` | `bei/acd;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/acj;G` | `a->d` | `bei/cdj;B` | `i->f` | `bef/cdj;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/acj;G` | `c->f` | `bei/afj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/acj;G` | `c->g` | `bei/agj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/acj;G` | `j->f` | `bei/acf;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/acj;G` | `j->g` | `bei/acg;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/adf;G` | `d->h` | `bei/afh;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/adf;G` | `f->c` | `bei/acd;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/adf;G` | `f->g` | `bei/adg;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/adf;G` | `f->j` | `bei/adj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/adg;G` | `d->h` | `bei/agh;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/adg;G` | `g->c` | `bei/acd;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/adg;G` | `g->f` | `bei/adf;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/adg;G` | `g->j` | `bei/adj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/adh;G` | `pass` | `bei/adh;B` | `ei=>a` | terminal | W0 (immobile pass) |
| `<bei>_3` | `bei/adj;G` | `d->h` | `bei/ahj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/adj;G` | `j->f` | `bei/adf;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/adj;G` | `j->g` | `bei/adg;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/afh;G` | `a->d` | `bei/dfh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/afh;G` | `f->c` | `bei/ach;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/afh;G` | `f->g` | `bei/agh;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/afh;G` | `f->j` | `bei/ahj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/afh;G` | `h->d` | `bei/adf;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/agh;G` | `a->d` | `bei/dgh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/agh;G` | `g->c` | `bei/ach;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/agh;G` | `g->f` | `bei/afh;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/agh;G` | `g->j` | `bei/ahj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/agh;G` | `h->d` | `bei/adg;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/agj;G` | `a->d` | `bei/dgj;B` | `i->f` | `bef/dgj;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/agj;G` | `g->c` | `bei/acj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/agj;G` | `g->f` | `bei/afj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/agj;G` | `gj->cf` | `bei/acf;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/agj;G` | `j->f` | `bei/afg;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/ahj;G` | `a->d` | `bei/dhj;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/ahj;G` | `h->d` | `bei/adj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/ahj;G` | `j->f` | `bei/afh;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/ahj;G` | `j->g` | `bei/agh;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/cdg;G` | `c->f` | `bei/dfg;B` | `ei->ae` | `abe/dfg;G` | shuttle A1 |
| `<bei>_3` | `bei/cdg;G` | `cg->fj` | `bei/dfj;B` | `be->eh` | `ehi/dfj;G` | gate `<abe>_2` (top-bottom) |
| `<bei>_3` | `bei/cdg;G` | `d->a` | `bei/acg;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/cdg;G` | `d->h` | `bei/cgh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/cdg;G` | `g->f` | `bei/cdf;B` | `ei->ae` | `abe/cdf;G` | gate `<abe>_2` |
| `<bei>_3` | `bei/cdg;G` | `g->j` | `bei/cdj;B` | `i->f` | `bef/cdj;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/cdh;G` | `c->f` | `bei/dfh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/cdh;G` | `c->g` | `bei/dgh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/cdh;G` | `d->a` | `bei/ach;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/cdj;G` | `c->f` | `bei/dfj;B` | `be->eh` | `ehi/dfj;G` | gate `<abe>_2` (top-bottom) |
| `<bei>_3` | `bei/cdj;G` | `c->g` | `bei/dgj;B` | `i->f` | `bef/dgj;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/cdj;G` | `d->a` | `bei/acj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/cdj;G` | `d->h` | `bei/chj;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/cdj;G` | `j->f` | `bei/cdf;B` | `ei->ae` | `abe/cdf;G` | gate `<abe>_2` |
| `<bei>_3` | `bei/cdj;G` | `j->g` | `bei/cdg;B` | `i->f` | `bef/cdg;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/cgh;G` | `c->f` | `bei/fgh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/cgh;G` | `cg->fj` | `bei/fhj;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/cgh;G` | `g->f` | `bei/cfh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/cgh;G` | `g->j` | `bei/chj;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/cgh;G` | `h->d` | `bei/cdg;B` | `i->f` | `bef/cdg;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/chj;G` | `c->f` | `bei/fhj;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/chj;G` | `c->g` | `bei/ghj;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/chj;G` | `h->d` | `bei/cdj;B` | `i->f` | `bef/cdj;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/chj;G` | `j->f` | `bei/cfh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/chj;G` | `j->g` | `bei/cgh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/dfg;G` | `d->a` | `bei/afg;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/dfg;G` | `d->h` | `bei/fgh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/dfg;G` | `f->c` | `bei/cdg;B` | `i->f` | `bef/cdg;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/dfg;G` | `f->j` | `bei/dgj;B` | `i->f` | `bef/dgj;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/dfg;G` | `g->c` | `bei/cdf;B` | `ei->ae` | `abe/cdf;G` | gate `<abe>_2` |
| `<bei>_3` | `bei/dfg;G` | `g->j` | `bei/dfj;B` | `be->eh` | `ehi/dfj;G` | gate `<abe>_2` (top-bottom) |
| `<bei>_3` | `bei/dfh;G` | `d->a` | `bei/afh;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/dfh;G` | `f->c` | `bei/cdh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/dfh;G` | `f->g` | `bei/dgh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/dfh;G` | `f->j` | `bei/dhj;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/dgh;G` | `d->a` | `bei/agh;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/dgh;G` | `g->c` | `bei/cdh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/dgh;G` | `g->f` | `bei/dfh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/dgh;G` | `g->j` | `bei/dhj;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/dgj;G` | `d->a` | `bei/agj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/dgj;G` | `d->h` | `bei/ghj;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/dgj;G` | `g->c` | `bei/cdj;B` | `i->f` | `bef/cdj;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/dgj;G` | `g->f` | `bei/dfj;B` | `be->eh` | `ehi/dfj;G` | gate `<abe>_2` (top-bottom) |
| `<bei>_3` | `bei/dgj;G` | `gj->cf` | `bei/cdf;B` | `ei->ae` | `abe/cdf;G` | gate `<abe>_2` |
| `<bei>_3` | `bei/dgj;G` | `j->f` | `bei/dfg;B` | `ei->ae` | `abe/dfg;G` | shuttle A1 |
| `<bei>_3` | `bei/dhj;G` | `d->a` | `bei/ahj;B` | `ei=>a` | terminal | W0 |
| `<bei>_3` | `bei/dhj;G` | `j->f` | `bei/dfh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/dhj;G` | `j->g` | `bei/dgh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/ghj;G` | `g->c` | `bei/chj;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/ghj;G` | `g->f` | `bei/fhj;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/ghj;G` | `gj->cf` | `bei/cfh;B` | `be=>h` | terminal | W0 |
| `<bei>_3` | `bei/ghj;G` | `h->d` | `bei/dgj;B` | `i->f` | `bef/dgj;G` | W1 (Black bef, b_wait=6) |
| `<bei>_3` | `bei/ghj;G` | `j->f` | `bei/fgh;B` | `be=>h` | terminal | W0 |

Gate ledger totals: **122** admissible non-foundation turns, **648** Gray reply incidences (**647** geometric moves + **1** immobile pass `bei/adh;G`; **401** Black W0, **247** Table 24 answers).
