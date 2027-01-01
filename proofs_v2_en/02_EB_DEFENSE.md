# English Reply Ledger 02: Classes E and B (Yielding States, K_E, EE Rule, BX1-BX7, and B9)

Corresponds to Section 3.3 (Definition 3.5, Tables 7-8, Theorem 3.6),
`proofs_v2/EB_DEFENSE.ko.md` (Sections 1-3), and `proofs_v2/R_START_ENTRIES.ko.md` (Section 5.2;
Lean module `Abalone.EBDefense`).

## 1. The 13 Yielding States of Classes E and B (Lemma Q, 74 Moves)

At each state, the side to move has no W0, and every legal move allows an opponent W0 or W1.

| Label | State | Mover's move | Arrival | Opponent witness (cost b) |
|---|---|---|---|---|
| Q1 (after EL1) | `abe/fgj;B` | `a->d` | `bde/fgj;G` | W0 fj=>b (b=1) |
| Q1 (after EL1) | `abe/fgj;B` | `ab->bc` | `bce/fgj;G` | W0 fj=>b (b=1) |
| Q1 (after EL1) | `abe/fgj;B` | `ae->dh` | `bdh/fgj;G` | W0 fj=>b (b=1) |
| Q1 (after EL1) | `abe/fgj;B` | `ae->ei` | `bei/fgj;G` | W0 fj=>b (b=1) |
| Q1 (after EL1) | `abe/fgj;B` | `b->c` | `ace/fgj;G` | W1 fg->ef (->efj) (b=5) |
| Q1 (after EL1) | `abe/fgj;B` | `be->eh` | `aeh/fgj;G` | W1 fg->ef (->efj) (b=5) |
| Q1 (after EL1) | `abe/fgj;B` | `e->d` | `abd/fgj;G` | W0 fj=>b (b=1) |
| Q1 (after EL1) | `abe/fgj;B` | `e->h` | `abh/fgj;G` | W0 fj=>b (b=1) |
| Q1 (after EL1) | `abe/fgj;B` | `e->i` | `abi/fgj;G` | W0 fj=>b (b=1) |
| Q2 (after EL2) | `abf/ehi;B` | `a->d` | `bdf/ehi;G` | W0 eh=>b (b=1) |
| Q2 (after EL2) | `abf/ehi;B` | `ab->bc` | `bcf/ehi;G` | W0 eh=>b (b=1) |
| Q2 (after EL2) | `abf/ehi;B` | `b->c` | `acf/ehi;G` | W0 ei=>a (b=1) |
| Q2 (after EL2) | `abf/ehi;B` | `bf->cg` | `acg/ehi;G` | W0 ei=>a (b=1) |
| Q2 (after EL2) | `abf/ehi;B` | `bf->fj` | `afj/ehi;G` | W0 ei=>a (b=1) |
| Q2 (after EL2) | `abf/ehi;B` | `f->c` | `abc/ehi;G` | W0 ei=>a (b=1) |
| Q2 (after EL2) | `abf/ehi;B` | `f->g` | `abg/ehi;G` | W0 ei=>a (b=1) |
| Q2 (after EL2) | `abf/ehi;B` | `f->j` | `abj/ehi;G` | W0 ei=>a (b=1) |
| Q3 (after EL4) | `adf/ehi;B` | `a->b` | `bdf/ehi;G` | W0 eh=>b (b=1) |
| Q3 (after EL4) | `adf/ehi;B` | `f->b` | `abd/ehi;G` | W0 ei=>a (b=1) |
| Q3 (after EL4) | `adf/ehi;B` | `f->c` | `acd/ehi;G` | W0 ei=>a (b=1) |
| Q3 (after EL4) | `adf/ehi;B` | `f->g` | `adg/ehi;G` | W0 ei=>a (b=1) |
| Q3 (after EL4) | `adf/ehi;B` | `f->j` | `adj/ehi;G` | W0 ei=>a (b=1) |
| Q4 (after EL5) | `adf/ceh;B` | `a->b` | `bdf/ceh;G` | W0 eh=>b (b=1) |
| Q4 (after EL5) | `adf/ceh;B` | `f->b` | `abd/ceh;G` | W0 eh=>b (b=1) |
| Q4 (after EL5) | `adf/ceh;B` | `f->g` | `adg/ceh;G` | W1 c->f (->efh) (b=5) |
| Q4 (after EL5) | `adf/ceh;B` | `f->i` | `adi/ceh;G` | W1 c->f (->efh) (b=5) |
| Q4 (after EL5) | `adf/ceh;B` | `f->j` | `adj/ceh;G` | W1 c->f (->efh) (b=5) |
| Q5 (after EL6) | `adf/egh;B` | `a->b` | `bdf/egh;G` | W0 eh=>b (b=1) |
| Q5 (after EL6) | `adf/egh;B` | `f->b` | `abd/egh;G` | W0 eh=>b (b=1) |
| Q5 (after EL6) | `adf/egh;B` | `f->c` | `acd/egh;G` | W1 g->f (->efh) (b=5) |
| Q5 (after EL6) | `adf/egh;B` | `f->i` | `adi/egh;G` | W1 g->f (->efh) (b=5) |
| Q5 (after EL6) | `adf/egh;B` | `f->j` | `adj/egh;G` | W1 g->f (->efh) (b=5) |
| Q6 (after SD4) | `cde/bfg;B` | `d->a` | `ace/bfg;G` | W1 fg->ef (->bef) (b=7) |
| Q6 (after SD4) | `cde/bfg;B` | `d->h` | `ceh/bfg;G` | W1 fg->ef (->bef) (b=7) |
| Q6 (after SD4) | `cde/bfg;B` | `de->hi` | `chi/bfg;G` | W1 fg->ef (->bef) (b=7) |
| Q6 (after SD4) | `cde/bfg;B` | `e->a` | `acd/bfg;G` | W1 fg->ef (->bef) (b=7) |
| Q6 (after SD4) | `cde/bfg;B` | `e->h` | `cdh/bfg;G` | W1 fg->ef (->bef) (b=7) |
| Q6 (after SD4) | `cde/bfg;B` | `e->i` | `cdi/bfg;G` | W1 fg->ef (->bef) (b=7) |
| Q7 (after BX2) | `afi/cdg;G` | `c->b` | `afi/bdg;B` | W1 i->e (->aef) (b=5) |
| Q7 (after BX2) | `afi/cdg;G` | `d->e` | `afi/ceg;B` | W0 fi=>c (b=1) |
| Q7 (after BX2) | `afi/cdg;G` | `d->h` | `afi/cgh;B` | W0 fi=>c (b=1) |
| Q7 (after BX2) | `afi/cdg;G` | `g->j` | `afi/cdj;B` | W0 fi=>c (b=1) |
| Q8 (after BX3) | `afi/cdj;G` | `c->b` | `afi/bdj;B` | W1 i->e (->aef) (b=5) |
| Q8 (after BX3) | `afi/cdj;G` | `c->g` | `afi/dgj;B` | W1 i->e (->aef) (b=5) |
| Q8 (after BX3) | `afi/cdj;G` | `d->e` | `afi/cej;B` | W0 fi=>c (b=1) |
| Q8 (after BX3) | `afi/cdj;G` | `d->h` | `afi/chj;B` | W0 fi=>c (b=1) |
| Q8 (after BX3) | `afi/cdj;G` | `j->g` | `afi/cdg;B` | W0 fi=>c (b=1) |
| Q9 (after BX4) | `afh/cgj;G` | `c->b` | `afh/bgj;B` | W1 a->e (->efh) (b=5) |
| Q9 (after BX4) | `afh/cgj;G` | `j->i` | `afh/cgi;B` | W1 a->e (->efh) (b=5) |
| Q10 (after BX6) | `bce/aij;G` | `a->d` | `bce/dij;B` | W1 b->f (->cef) (b=5) |
| Q10 (after BX6) | `bce/aij;G` | `i->f` | `bce/afj;B` | W0 bc=>a (b=1) |
| Q10 (after BX6) | `bce/aij;G` | `i->h` | `bce/ahj;B` | W0 bc=>a (b=1) |
| Q10 (after BX6) | `bce/aij;G` | `ij->fg` | `bce/afg;B` | W0 bc=>a (b=1) |
| Q10 (after BX6) | `bce/aij;G` | `ij->hi` | `bce/ahi;B` | W0 bc=>a (b=1) |
| Q10 (after BX6) | `bce/aij;G` | `j->f` | `bce/afi;B` | W0 bc=>a (b=1) |
| Q10 (after BX6) | `bce/aij;G` | `j->g` | `bce/agi;B` | W0 bc=>a (b=1) |
| Q11 (after BX1) | `ehi/fgj;G` | `f->b` | `ehi/bgj;B` | W0 eh=>b (b=1) |
| Q11 (after BX1) | `ehi/fgj;G` | `f->c` | `ehi/cgj;B` | W0 hi=>j (b=1) |
| Q11 (after BX1) | `ehi/fgj;G` | `fg->bc` | `ehi/bcj;B` | W0 eh=>b (b=1) |
| Q11 (after BX1) | `ehi/fgj;G` | `fg->ef` | `dhi/efj;B` | W0 hi=>j (b=1) |
| Q11 (after BX1) | `ehi/fgj;G` | `fj->bf` | `ehi/bfg;B` | W0 eh=>b (b=1) |
| Q11 (after BX1) | `ehi/fgj;G` | `g->c` | `ehi/cfj;B` | W0 hi=>j (b=1) |
| Q12 (after BX5) | `abe/cfg;G` | `cf->fi` | `abe/fgi;B` | W0 ae=>i (b=1) |
| Q12 (after BX5) | `abe/cfg;G` | `f->i` | `abe/cgi;B` | W0 ab=>c (b=1) |
| Q12 (after BX5) | `abe/cfg;G` | `f->j` | `abe/cgj;B` | W0 ab=>c (b=1) |
| Q12 (after BX5) | `abe/cfg;G` | `fg->ef` | `abd/cef;B` | W0 ab=>c (b=1) |
| Q12 (after BX5) | `abe/cfg;G` | `fg->ij` | `abe/cij;B` | W0 ab=>c (b=1) |
| Q12 (after BX5) | `abe/cfg;G` | `g->j` | `abe/cfj;B` | W0 ab=>c (b=1) |
| Q13 (BX7) | `beh/dij;B` | `b->a` | `aeh/dij;G` | W0 ij=>h (b=1) |
| Q13 (BX7) | `beh/dij;B` | `b->c` | `ceh/dij;G` | W0 ij=>h (b=1) |
| Q13 (BX7) | `beh/dij;B` | `b->f` | `efh/dij;G` | W0 ij=>h (b=1) |
| Q13 (BX7) | `beh/dij;B` | `be->cf` | `cfh/dij;G` | W0 ij=>h (b=1) |
| Q13 (BX7) | `beh/dij;B` | `e->a` | `abh/dij;G` | W0 ij=>h (b=1) |
| Q13 (BX7) | `beh/dij;B` | `e->f` | `bfh/dij;G` | W0 ij=>h (b=1) |

Total yielding-state moves checked: **74** across 13 states (12 orbits).

## 2. Exceptional Set K_E (EL1-EL6, 40 Black Moves)

Every Black move at EL1-EL6 either allows Gray W0 or W1, or is the unique centre escape
answered by Gray's move from Table 8 into a yielding state (or H_L for EL3).

| ID | State (B to move) | Black move | Arrival (G to move) | Gray response | Outcome |
|---|---|---|---|---|---|
| EL1 | `abh/gij;B` | `a->d` | `bdh/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL1 | `abh/gij;B` | `a->e` | `beh/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL1 | `abh/gij;B` | `ab->bc` | `bch/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL1 | `abh/gij;B` | `ab->de` | `deh/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL1 | `abh/gij;B` | `ab->ef` | `efh/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL1 | `abh/gij;B` | `b->c` | `ach/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL1 | `abh/gij;B` | `b->e` | `aeh/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL1 | `abh/gij;B` | `b->f` | `afh/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL1 | `abh/gij;B` | `h->d` | `abd/gij;G` | W1 ij->ef (->efg) | Gray wins (b=9) |
| EL1 | `abh/gij;B` | `h->e` | `abe/gij;G` | `i->f` -> `abe/fgj;B` | Q1 `abe/fgj;B` |
| EL2 | `abj/dhi;B` | `a->e` | `bej/dhi;G` | W0 hi=>j | Gray wins (b=1) |
| EL2 | `abj/dhi;B` | `ab->bc` | `bcj/dhi;G` | W0 hi=>j | Gray wins (b=1) |
| EL2 | `abj/dhi;B` | `ab->ef` | `efj/dhi;G` | W0 hi=>j | Gray wins (b=1) |
| EL2 | `abj/dhi;B` | `b->c` | `acj/dhi;G` | W0 hi=>j | Gray wins (b=1) |
| EL2 | `abj/dhi;B` | `b->e` | `aej/dhi;G` | W0 hi=>j | Gray wins (b=1) |
| EL2 | `abj/dhi;B` | `b->f` | `afj/dhi;G` | W0 hi=>j | Gray wins (b=1) |
| EL2 | `abj/dhi;B` | `j->f` | `abf/dhi;G` | `d->e` -> `abf/ehi;B` | Q2 `abf/ehi;B` |
| EL2 | `abj/dhi;B` | `j->g` | `abg/dhi;G` | W1 hi->ef (->def) | Gray wins (b=9) |
| EL3 | `ach/gij;B` | `a->b` | `bch/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL3 | `ach/gij;B` | `a->d` | `cdh/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL3 | `ach/gij;B` | `a->e` | `ceh/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL3 | `ach/gij;B` | `c->b` | `abh/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL3 | `ach/gij;B` | `c->f` | `afh/gij;G` | W0 ij=>h | Gray wins (b=1) |
| EL3 | `ach/gij;B` | `h->d` | `acd/gij;G` | W1 ij->ef (->efg) | Gray wins (b=9) |
| EL3 | `ach/gij;B` | `h->e` | `ace/gij;G` | `i->f` -> `ace/fgj;B` | H_L `ace/fgj;B` |
| EL4 | `adj/bhi;B` | `a->e` | `dej/bhi;G` | W0 hi=>j | Gray wins (b=1) |
| EL4 | `adj/bhi;B` | `d->e` | `aej/bhi;G` | W0 hi=>j | Gray wins (b=1) |
| EL4 | `adj/bhi;B` | `j->f` | `adf/bhi;G` | `b->e` -> `adf/ehi;B` | Q3 `adf/ehi;B` |
| EL4 | `adj/bhi;B` | `j->g` | `adg/bhi;G` | W1 hi->ef (->bef) | Gray wins (b=7) |
| EL5 | `adj/chi;B` | `a->b` | `bdj/chi;G` | W0 hi=>j | Gray wins (b=1) |
| EL5 | `adj/chi;B` | `a->e` | `dej/chi;G` | W0 hi=>j | Gray wins (b=1) |
| EL5 | `adj/chi;B` | `ad->be` | `bej/chi;G` | W0 hi=>j | Gray wins (b=1) |
| EL5 | `adj/chi;B` | `d->e` | `aej/chi;G` | W0 hi=>j | Gray wins (b=1) |
| EL5 | `adj/chi;B` | `j->f` | `adf/chi;G` | `i->e` -> `adf/ceh;B` | Q4 `adf/ceh;B` |
| EL5 | `adj/chi;B` | `j->g` | `adg/chi;G` | W1 hi->ef (->cef) | Gray wins (b=5) |
| EL6 | `adj/ghi;B` | `a->b` | `bdj/ghi;G` | W0 hi=>j | Gray wins (b=1) |
| EL6 | `adj/ghi;B` | `a->e` | `dej/ghi;G` | W0 hi=>j | Gray wins (b=1) |
| EL6 | `adj/ghi;B` | `ad->be` | `bej/ghi;G` | W0 hi=>j | Gray wins (b=1) |
| EL6 | `adj/ghi;B` | `d->e` | `aej/ghi;G` | W0 hi=>j | Gray wins (b=1) |
| EL6 | `adj/ghi;B` | `j->f` | `adf/ghi;G` | `i->e` -> `adf/egh;B` | Q5 `adf/egh;B` |

Total K_E Black moves checked: **40** (counts by orbit: 10, 8, 7, 4, 6, 5).

## 3. Class E EE Rule Arrival Check (Table 7, All 11 EE Shapes)

For every EE shape in Table 7 and every outer Gray triple (both centres empty) with no
Black W0 and not in K_E, Table 7's prescribed move is legal and arrives at a brace
foundation or a gate of height at most 2.

| Shape | State (B to move) | EE move | Arrival (G to move) | Classification |
|---|---|---|---|---|
| `acd` | `acd/bgh;B` | `d->e` | `ace/bgh;G` | gate `<ace>_1` |
| `acd` | `acd/bgi;B` | `d->e` | `ace/bgi;G` | gate `<ace>_1` |
| `acd` | `acd/bgj;B` | `c->f` | `adf/bgj;G` | brace foundation adf |
| `acd` | `acd/bhi;B` | `d->e` | `ace/bhi;G` | gate `<ace>_1` |
| `acd` | `acd/bhj;B` | `d->e` | `ace/bhj;G` | gate `<ace>_1` |
| `acd` | `acd/bij;B` | `d->e` | `ace/bij;G` | gate `<ace>_1` |
| `acd` | `acd/ghi;B` | `d->e` | `ace/ghi;G` | gate `<ace>_1` |
| `acd` | `acd/ghj;B` | `d->e` | `ace/ghj;G` | gate `<ace>_1` |
| `acd` | `acd/gij;B` | `c->f` | `adf/gij;G` | brace foundation adf |
| `acd` | `acd/hij;B` | `d->e` | `ace/hij;G` | gate `<ace>_1` |
| `ach` | `ach/bdg;B` | `h->e` | `ace/bdg;G` | gate `<ace>_1` |
| `ach` | `ach/bdi;B` | `h->e` | `ace/bdi;G` | gate `<ace>_1` |
| `ach` | `ach/bdj;B` | `h->e` | `ace/bdj;G` | gate `<ace>_1` |
| `ach` | `ach/bgi;B` | `h->e` | `ace/bgi;G` | gate `<ace>_1` |
| `ach` | `ach/bgj;B` | `a->e` | `ceh/bgj;G` | gate `<aej>_2` (top-bottom) |
| `ach` | `ach/bij;B` | `h->e` | `ace/bij;G` | gate `<ace>_1` |
| `ach` | `ach/dgi;B` | `h->e` | `ace/dgi;G` | gate `<ace>_1` |
| `ach` | `ach/dgj;B` | `h->e` | `ace/dgj;G` | gate `<ace>_1` |
| `ach` | `ach/dij;B` | `h->e` | `ace/dij;G` | gate `<ace>_1` |
| `aci` | `aci/bdg;B` | `i->e` | `ace/bdg;G` | gate `<ace>_1` |
| `aci` | `aci/bdh;B` | `i->e` | `ace/bdh;G` | gate `<ace>_1` |
| `aci` | `aci/bdj;B` | `i->e` | `ace/bdj;G` | gate `<ace>_1` |
| `aci` | `aci/bgh;B` | `i->e` | `ace/bgh;G` | gate `<ace>_1` |
| `aci` | `aci/bgj;B` | `i->f` | `acf/bgj;G` | gate `<ace>_1` (left-right) |
| `aci` | `aci/bhj;B` | `i->e` | `ace/bhj;G` | gate `<ace>_1` |
| `aci` | `aci/dgh;B` | `i->e` | `ace/dgh;G` | gate `<ace>_1` |
| `aci` | `aci/dgj;B` | `i->e` | `ace/dgj;G` | gate `<ace>_1` |
| `aci` | `aci/dhj;B` | `i->e` | `ace/dhj;G` | gate `<ace>_1` |
| `aci` | `aci/ghj;B` | `i->e` | `ace/ghj;G` | gate `<ace>_1` |
| `adg` | `adg/bch;B` | `a->e` | `deg/bch;G` | brace foundation deg |
| `adg` | `adg/bci;B` | `a->e` | `deg/bci;G` | brace foundation deg |
| `adg` | `adg/bcj;B` | `a->e` | `deg/bcj;G` | brace foundation deg |
| `adg` | `adg/bhi;B` | `a->e` | `deg/bhi;G` | brace foundation deg |
| `adg` | `adg/bhj;B` | `a->e` | `deg/bhj;G` | brace foundation deg |
| `adg` | `adg/bij;B` | `a->e` | `deg/bij;G` | brace foundation deg |
| `adg` | `adg/chi;B` | `a->e` | `deg/chi;G` | brace foundation deg |
| `adg` | `adg/chj;B` | `a->e` | `deg/chj;G` | brace foundation deg |
| `adg` | `adg/cij;B` | `a->e` | `deg/cij;G` | brace foundation deg |
| `adg` | `adg/hij;B` | `a->e` | `deg/hij;G` | brace foundation deg |
| `bdg` | `bdg/ach;B` | `b->e` | `deg/ach;G` | brace foundation deg |
| `bdg` | `bdg/aci;B` | `b->e` | `deg/aci;G` | brace foundation deg |
| `bdg` | `bdg/acj;B` | `b->e` | `deg/acj;G` | brace foundation deg |
| `bdg` | `bdg/ahi;B` | `b->e` | `deg/ahi;G` | brace foundation deg |
| `bdg` | `bdg/ahj;B` | `b->e` | `deg/ahj;G` | brace foundation deg |
| `bdg` | `bdg/aij;B` | `b->e` | `deg/aij;G` | brace foundation deg |
| `bdg` | `bdg/chi;B` | `b->e` | `deg/chi;G` | brace foundation deg |
| `bdg` | `bdg/chj;B` | `b->e` | `deg/chj;G` | brace foundation deg |
| `bdg` | `bdg/cij;B` | `b->e` | `deg/cij;G` | brace foundation deg |
| `bdg` | `bdg/hij;B` | `b->e` | `deg/hij;G` | brace foundation deg |
| `bdh` | `bdh/acg;B` | `h->e` | `bde/acg;G` | brace foundation bde |
| `bdh` | `bdh/aci;B` | `h->e` | `bde/aci;G` | brace foundation bde |
| `bdh` | `bdh/acj;B` | `h->e` | `bde/acj;G` | brace foundation bde |
| `bdh` | `bdh/agi;B` | `h->e` | `bde/agi;G` | brace foundation bde |
| `bdh` | `bdh/agj;B` | `h->e` | `bde/agj;G` | brace foundation bde |
| `bdh` | `bdh/aij;B` | `h->e` | `bde/aij;G` | brace foundation bde |
| `bdh` | `bdh/cgi;B` | `h->e` | `bde/cgi;G` | brace foundation bde |
| `bdh` | `bdh/cgj;B` | `h->e` | `bde/cgj;G` | brace foundation bde |
| `bdh` | `bdh/cij;B` | `h->e` | `bde/cij;G` | brace foundation bde |
| `bdh` | `bdh/gij;B` | `h->e` | `bde/gij;G` | brace foundation bde |
| `bdi` | `bdi/acg;B` | `i->e` | `bde/acg;G` | brace foundation bde |
| `bdi` | `bdi/ach;B` | `i->e` | `bde/ach;G` | brace foundation bde |
| `bdi` | `bdi/acj;B` | `i->e` | `bde/acj;G` | brace foundation bde |
| `bdi` | `bdi/agh;B` | `i->e` | `bde/agh;G` | brace foundation bde |
| `bdi` | `bdi/agj;B` | `i->e` | `bde/agj;G` | brace foundation bde |
| `bdi` | `bdi/ahj;B` | `i->e` | `bde/ahj;G` | brace foundation bde |
| `bdi` | `bdi/cgh;B` | `i->e` | `bde/cgh;G` | brace foundation bde |
| `bdi` | `bdi/cgj;B` | `i->e` | `bde/cgj;G` | brace foundation bde |
| `bdi` | `bdi/chj;B` | `i->e` | `bde/chj;G` | brace foundation bde |
| `bdi` | `bdi/ghj;B` | `i->e` | `bde/ghj;G` | brace foundation bde |
| `bdj` | `bdj/acg;B` | `j->f` | `bdf/acg;G` | brace foundation bdf |
| `bdj` | `bdj/ach;B` | `j->f` | `bdf/ach;G` | brace foundation bdf |
| `bdj` | `bdj/aci;B` | `j->f` | `bdf/aci;G` | brace foundation bdf |
| `bdj` | `bdj/agh;B` | `j->f` | `bdf/agh;G` | brace foundation bdf |
| `bdj` | `bdj/agi;B` | `j->f` | `bdf/agi;G` | brace foundation bdf |
| `bdj` | `bdj/ahi;B` | `j->f` | `bdf/ahi;G` | brace foundation bdf |
| `bdj` | `bdj/cgh;B` | `j->f` | `bdf/cgh;G` | brace foundation bdf |
| `bdj` | `bdj/cgi;B` | `j->f` | `bdf/cgi;G` | brace foundation bdf |
| `bdj` | `bdj/chi;B` | `j->f` | `bdf/chi;G` | brace foundation bdf |
| `bdj` | `bdj/ghi;B` | `j->f` | `bdf/ghi;G` | brace foundation bdf |
| `cdj` | `cdj/abg;B` | `c->f` | `dfj/abg;G` | brace foundation cdf (top-bottom) |
| `cdj` | `cdj/abh;B` | `c->f` | `dfj/abh;G` | brace foundation cdf (top-bottom) |
| `cdj` | `cdj/abi;B` | `c->f` | `dfj/abi;G` | brace foundation cdf (top-bottom) |
| `cdj` | `cdj/agh;B` | `j->f` | `cdf/agh;G` | brace foundation cdf |
| `cdj` | `cdj/agi;B` | `j->f` | `cdf/agi;G` | brace foundation cdf |
| `cdj` | `cdj/ahi;B` | `j->f` | `cdf/ahi;G` | brace foundation cdf |
| `cdj` | `cdj/bgh;B` | `j->f` | `cdf/bgh;G` | brace foundation cdf |
| `cdj` | `cdj/bgi;B` | `j->f` | `cdf/bgi;G` | brace foundation cdf |
| `cdj` | `cdj/bhi;B` | `j->f` | `cdf/bhi;G` | brace foundation cdf |
| `cdj` | `cdj/ghi;B` | `j->f` | `cdf/ghi;G` | brace foundation cdf |
| `adh` | `adh/bcg;B` | `a->e` | `deh/bcg;G` | brace foundation ade (top-bottom) |
| `adh` | `adh/bci;B` | `a->e` | `deh/bci;G` | brace foundation ade (top-bottom) |
| `adh` | `adh/bcj;B` | `a->e` | `deh/bcj;G` | brace foundation ade (top-bottom) |
| `adh` | `adh/bgi;B` | `h->e` | `ade/bgi;G` | brace foundation ade |
| `adh` | `adh/bgj;B` | `a->e` | `deh/bgj;G` | brace foundation ade (top-bottom) |
| `adh` | `adh/bij;B` | `h->e` | `ade/bij;G` | brace foundation ade |
| `adh` | `adh/cgi;B` | `h->e` | `ade/cgi;G` | brace foundation ade |
| `adh` | `adh/cgj;B` | `h->e` | `ade/cgj;G` | brace foundation ade |
| `adh` | `adh/cij;B` | `h->e` | `ade/cij;G` | brace foundation ade |
| `adh` | `adh/gij;B` | `h->e` | `ade/gij;G` | brace foundation ade |
| `cdh` | `cdh/agi;B` | `h->e` | `cde/agi;G` | brace foundation cde |
| `cdh` | `cdh/agj;B` | `h->e` | `cde/agj;G` | brace foundation cde |
| `cdh` | `cdh/aij;B` | `h->e` | `cde/aij;G` | brace foundation cde |
| `cdh` | `cdh/bgi;B` | `dh->ae` | `ace/bgi;G` | gate `<ace>_1` |
| `cdh` | `cdh/bgj;B` | `c->f` | `dfh/bgj;G` | brace foundation adf (top-bottom) |
| `cdh` | `cdh/bij;B` | `dh->ae` | `ace/bij;G` | gate `<ace>_1` |
| `cdh` | `cdh/gij;B` | `h->e` | `cde/gij;G` | brace foundation cde |

Total framed EE non-W0, non-K_E constellations checked: **106** (all land on a brace foundation or gate of height <= 2).

## 4. Class B Exceptions BX1-BX7 (Table 8)

At BX2, BX3, BX4, BX6 Black's single move arrives immediately at a yielding Gray turn (Q7-Q10).
At BX1 and BX5 Black's move reaches an intermediate Gray turn with 8 legal Gray replies;
all 8+8 replies give Black W0, W1, or a move to Q11/Q12 (see also Ledger 05 for ply bounds).
BX7 is itself the yielding state Q13.

| ID | State (B to move) | Black move | Gray reply | Black answer / witness | Outcome |
|---|---|---|---|---|---|
| BX2 | `aeh/cdg;B` | `eh->fi` | (all moves) | arrives at `afi/cdg;G` | Q7 `afi/cdg;G` (q=6) |
| BX3 | `aeh/cdj;B` | `eh->fi` | (all moves) | arrives at `afi/cdj;G` | Q8 `afi/cdj;G` (q=6) |
| BX4 | `aeh/cgj;B` | `e->f` | (all moves) | arrives at `afh/cgj;G` | Q9 `afh/cgj;G` (q=6) |
| BX6 | `ceh/aij;B` | `eh->be` | (all moves) | arrives at `bce/aij;G` | Q10 `bce/aij;G` (q=6) |
| BX1 | `ade/bcj;B` | `ae->ei` | `b->a` | W0 ei=>a | Black wins (b=1) |
| BX1 | `ade/bcj;B` | `ae->ei` | `b->f` | W1 de->ef (->efi) | Black wins (b=7) |
| BX1 | `ade/bcj;B` | `ae->ei` | `bc->ab` | W0 ei=>a | Black wins (b=1) |
| BX1 | `ade/bcj;B` | `ae->ei` | `bc->fg` | `d->h` -> `ehi/fgj;G` | Q11 `ehi/fgj;G` (q=2) |
| BX1 | `ade/bcj;B` | `ae->ei` | `c->f` | W1 de->ef (->efi) | Black wins (b=7) |
| BX1 | `ade/bcj;B` | `ae->ei` | `c->g` | W1 de->ef (->efi) | Black wins (b=7) |
| BX1 | `ade/bcj;B` | `ae->ei` | `j->f` | W1 de->ef (->efi) | Black wins (b=7) |
| BX1 | `ade/bcj;B` | `ae->ei` | `j->g` | W1 de->ef (->efi) | Black wins (b=7) |
| BX5 | `beh/cij;B` | `h->d` | `c->f` | W1 de->ef (->bef) | Black wins (b=7) |
| BX5 | `beh/cij;B` | `h->d` | `c->g` | W1 de->ef (->bef) | Black wins (b=7) |
| BX5 | `beh/cij;B` | `h->d` | `i->f` | W1 de->ef (->bef) | Black wins (b=7) |
| BX5 | `beh/cij;B` | `h->d` | `i->h` | W0 be=>h | Black wins (b=1) |
| BX5 | `beh/cij;B` | `h->d` | `ij->fg` | `d->a` -> `abe/cfg;G` | Q12 `abe/cfg;G` (q=2) |
| BX5 | `beh/cij;B` | `h->d` | `ij->hi` | W0 be=>h | Black wins (b=1) |
| BX5 | `beh/cij;B` | `h->d` | `j->f` | W1 de->ef (->bef) | Black wins (b=7) |
| BX5 | `beh/cij;B` | `h->d` | `j->g` | W1 de->ef (->bef) | Black wins (b=7) |
| BX7 | `beh/dij;B` | (all 6 moves) | - | itself yielding Q13 (q=2) | Gray wins |

## 5. Class B Nine Candidates (B9: Black's Rule and Gray's Rule)

### 5.1 Black's B9 Closing Move (`a->d` if `d` empty, else `ae->ei`)

| Candidate (B to move) | Black B9 move | Arrival (G to move) | Classification |
|---|---|---|---|
| `ade/bcg;B` | `ae->ei` | `dei/bcg;G` | brace foundation bde (top-bottom) |
| `ade/bch;B` | `ae->ei` | `dei/bch;G` | brace foundation bde (top-bottom) |
| `aeg/bcd;B` | `ae->ei` | `egi/bcd;G` | brace foundation bdf (half-turn) |
| `aeg/bch;B` | `a->d` | `deg/bch;G` | brace foundation deg |
| `aeg/bcj;B` | `a->d` | `deg/bcj;G` | brace foundation deg |
| `aei/bcg;B` | `a->d` | `dei/bcg;G` | brace foundation bde (top-bottom) |
| `aei/bch;B` | `a->d` | `dei/bch;G` | brace foundation bde (top-bottom) |
| `aej/bcd;B` | `ae->ei` | `eij/bcd;G` | gate `<abf>_1` (half-turn) |
| `aej/bcg;B` | `a->d` | `dej/bcg;G` | brace foundation cde (top-bottom) |

### 5.2 All Safe Black Moves at the Nine Candidates (15 Moves, 13 Arrivals) and Gray's B9 Answers

Any Black move leaving `a` occupied allows Gray's W0 `bc=>a`. The 15 Black moves that vacate `a`
(`a->d`, `ae->ei`, `ae->dh`) reach 13 distinct Gray turns, where Gray's rule (`bc->ef` after `ae->dh`;
`bc->fg` at `dei/bch;G`; else `b->f`) reaches a Gray W1 or a closing for Gray (read after colour swap).

| Candidate (B to move) | Safe Black move | Arrival (G to move) | Gray B9 answer | After Gray (B to move) | Closing for Gray (after swap) |
|---|---|---|---|---|---|
| `ade/bcg;B` | `ae->ei` | `dei/bcg;G` | `b->f` | `dei/cfg;B` | brace foundation ade (left-right) |
| `ade/bch;B` | `ae->ei` | `dei/bch;G` | `bc->fg` | `dei/fgh;B` | shuttle K1 / brace foundation (top-bottom) |
| `aeg/bcd;B` | `ae->ei` | `egi/bcd;G` | `b->f` | `egi/cdf;B` | brace foundation cdf |
| `aeg/bch;B` | `a->d` | `deg/bch;G` | `b->f` | `deg/cfh;B` | gate `<aej>_2` (left-right) |
| `aeg/bch;B` | `ae->ei` | `egi/bch;G` | `b->f` | `egi/cfh;B` | gate `<aej>_2` (left-right) |
| `aeg/bcj;B` | `a->d` | `deg/bcj;G` | `b->f` | `deg/cfj;B` | gate `<aeh>_3` (left-right) |
| `aeg/bcj;B` | `ae->dh` | `dgh/bcj;G` | `bc->ef` | `dgh/efj;B` | W1 (Black efj, b_wait=4) |
| `aeg/bcj;B` | `ae->ei` | `egi/bcj;G` | `b->f` | `egi/cfj;B` | gate `<aeh>_3` (left-right) |
| `aei/bcg;B` | `a->d` | `dei/bcg;G` | `b->f` | `dei/cfg;B` | brace foundation ade (left-right) |
| `aei/bcg;B` | `ae->dh` | `dhi/bcg;G` | `bc->ef` | `dhi/efg;B` | W1 (Black efg, b_wait=8) |
| `aei/bch;B` | `a->d` | `dei/bch;G` | `bc->fg` | `dei/fgh;B` | shuttle K1 / brace foundation (top-bottom) |
| `aej/bcd;B` | `ae->ei` | `eij/bcd;G` | `b->f` | `eij/cdf;B` | brace foundation cdf |
| `aej/bcg;B` | `a->d` | `dej/bcg;G` | `b->f` | `dej/cfg;B` | brace foundation ade (left-right) |
| `aej/bcg;B` | `ae->dh` | `dhj/bcg;G` | `bc->ef` | `dhj/efg;B` | W1 (Black efg, b_wait=8) |
| `aej/bcg;B` | `ae->ei` | `eij/bcg;G` | `b->f` | `eij/cfg;B` | brace foundation ade (left-right) |

Total safe Black moves across the 9 candidates: **15** (**13** distinct Gray turns); all other Black moves leave `a` to `bc=>a`.
