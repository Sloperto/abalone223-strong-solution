# English Reply Ledger 04: Lower Bound at the Three Roots (Budget Recursion and 6 Floors)

Corresponds to Section 4.2 (Propositions 4.7-4.8, Theorem 4.9), Table 25 (Appendix D.3),
and `proofs_v2/DISTANCE_LOWER.ko.md` (Sections 1-6; Lean module `Abalone.LowerHuman`).
Every Gray turn in the proof tree is expanded below with all legal Gray moves and Black's
Table 25 answer (giving the row number and symmetry frame).

## 1. The Six Floor States (All 42 Gray Moves, Closing at [4])

At each floor state (`[4]`), Gray has no W0. After each Gray move, Black either has W0 or plays
a dodge from Table 25 after which Gray has no W0 (closing the Black turn at `[3]` by the floor
clause of Lemma 4.5, which takes precedence).

| Floor | Gray turn `[4]` | Gray move | Black turn `[3]` | Black answer (Table 25) | Arrival | Clause / check |
|---|---|---|---|---|---|---|
| Floor 1: V3 | `aci/bef;G` | `be->eh` | `aci/efh;B` | `i->j` (#4, id) | `acj/efh;G` | floor dodge (no Gray W0) |
| Floor 1: V3 | `aci/bef;G` | `bf->fj` | `aci/efj;B` | `i->h` (#4, left-right) | `ach/efj;G` | floor dodge (no Gray W0) |
| Floor 1: V3 | `aci/bef;G` | `e->d` | `aci/bdf;B` | `i->e` (#2, id) | `ace/bdf;G` | floor dodge (no Gray W0) |
| Floor 1: V3 | `aci/bef;G` | `e->h` | `aci/bfh;B` | `i->e` (#3, id) | `ace/bfh;G` | floor dodge (no Gray W0) |
| Floor 1: V3 | `aci/bef;G` | `ef->de` | `aci/bde;B` | `i->f` (#1, id) | `acf/bde;G` | floor dodge (no Gray W0) |
| Floor 1: V3 | `aci/bef;G` | `ef->fg` | `aci/bfg;B` | `i->e` (#1, left-right) | `ace/bfg;G` | floor dodge (no Gray W0) |
| Floor 1: V3 | `aci/bef;G` | `f->g` | `aci/beg;B` | `i->f` (#2, left-right) | `acf/beg;G` | floor dodge (no Gray W0) |
| Floor 1: V3 | `aci/bef;G` | `f->j` | `aci/bej;B` | `i->f` (#3, left-right) | `acf/bej;G` | floor dodge (no Gray W0) |
| Floor 2: V5-F1 | `abi/def;G` | `d->h` | `abi/efh;B` | `b->c` (#10, id) | `aci/efh;G` | floor dodge (immune `aci`) |
| Floor 2: V5-F1 | `abi/def;G` | `def->efg` | `abi/efg;B` | `b->c` (#8, id) | `aci/efg;G` | floor dodge (immune `aci`) |
| Floor 2: V5-F1 | `abi/def;G` | `e->h` | `abi/dfh;B` | `b->c` (#9, id) | `aci/dfh;G` | floor dodge (immune `aci`) |
| Floor 2: V5-F1 | `abi/def;G` | `ef->fg` | `abi/dfg;B` | `b->c` (#7, id) | `aci/dfg;G` | floor dodge (immune `aci`) |
| Floor 2: V5-F1 | `abi/def;G` | `f->c` | `abi/cde;B` | `ab=>c` | terminal | W0 |
| Floor 2: V5-F1 | `abi/def;G` | `f->g` | `abi/deg;B` | `b->c` (#6, id) | `aci/deg;G` | floor dodge (immune `aci`) |
| Floor 2: V5-F1 | `abi/def;G` | `f->j` | `abi/dej;B` | `b->c` (#11, id) | `aci/dej;G` | floor dodge (immune `aci`) |
| Floor 3: V5-F2 | `abi/fgh;G` | `f->c` | `abi/cgh;B` | `ab=>c` | terminal | W0 |
| Floor 3: V5-F2 | `abi/fgh;G` | `f->e` | `abi/egh;B` | `b->c` (#15, id) | `aci/egh;G` | floor dodge (immune `aci`) |
| Floor 3: V5-F2 | `abi/fgh;G` | `f->j` | `abi/ghj;B` | `b->c` (#17, id) | `aci/ghj;G` | floor dodge (immune `aci`) |
| Floor 3: V5-F2 | `abi/fgh;G` | `fg->ef` | `abi/efh;B` | `b->c` (#10, id) | `aci/efh;G` | floor dodge (immune `aci`) |
| Floor 3: V5-F2 | `abi/fgh;G` | `g->c` | `abi/cfh;B` | `ab=>c` | terminal | W0 |
| Floor 3: V5-F2 | `abi/fgh;G` | `g->j` | `abi/fhj;B` | `b->c` (#16, id) | `aci/fhj;G` | floor dodge (immune `aci`) |
| Floor 3: V5-F2 | `abi/fgh;G` | `h->d` | `abi/dfg;B` | `b->c` (#7, id) | `aci/dfg;G` | floor dodge (immune `aci`) |
| Floor 3: V5-F2 | `abi/fgh;G` | `h->e` | `abi/efg;B` | `b->c` (#8, id) | `aci/efg;G` | floor dodge (immune `aci`) |
| Floor 4: V5-F3 | `bdj/egi;G` | `e->a` | `bdj/agi;B` | `d->h` (#24, id) | `bhj/agi;G` | floor dodge (immune `bhj`) |
| Floor 4: V5-F3 | `bdj/egi;G` | `e->f` | `bdj/fgi;B` | `d->h` (#25, id) | `bhj/fgi;G` | floor dodge (immune `bhj`) |
| Floor 4: V5-F3 | `bdj/egi;G` | `e->h` | `bdj/ghi;B` | `j->f` (#26, id) | `bdf/ghi;G` | floor dodge (no Gray W0) |
| Floor 4: V5-F3 | `bdj/egi;G` | `ei->ae` | `bdj/aeg;B` | `d->h` (#19, id) | `bhj/aeg;G` | floor dodge (immune `bhj`) |
| Floor 4: V5-F3 | `bdj/egi;G` | `g->c` | `bdj/cei;B` | `d->h` (#22, id) | `bhj/cei;G` | floor dodge (immune `bhj`) |
| Floor 4: V5-F3 | `bdj/egi;G` | `g->f` | `bdj/efi;B` | `d->h` (#23, id) | `bhj/efi;G` | floor dodge (immune `bhj`) |
| Floor 4: V5-F3 | `bdj/egi;G` | `i->f` | `bdj/efg;B` | `d->a` (#20, id) | `abj/efg;G` | floor dodge (no Gray W0) |
| Floor 4: V5-F3 | `bdj/egi;G` | `i->h` | `bdj/egh;B` | `b->f` (#21, id) | `dfj/egh;G` | floor dodge (no Gray W0) |
| Floor 5: M1-F | `abh/cde;G` | `c->f` | `abh/def;B` | `ab->bc` (#31, id) | `bch/def;G` | floor dodge (no Gray W0) |
| Floor 5: M1-F | `abh/cde;G` | `c->g` | `abh/deg;B` | `b->f` (#29, id) | `afh/deg;G` | floor dodge (no Gray W0) |
| Floor 5: M1-F | `abh/cde;G` | `de->ef` | `abh/cef;B` | `ab=>c` | terminal | W0 |
| Floor 5: M1-F | `abh/cde;G` | `e->f` | `abh/cdf;B` | `ab=>c` | terminal | W0 |
| Floor 5: M1-F | `abh/cde;G` | `e->i` | `abh/cdi;B` | `ab=>c` | terminal | W0 |
| Floor 6: M2-F | `fgh/dej;G` | `d->a` | `fgh/aej;B` | `h->d` (#49, id) | `dfg/aej;G` | floor dodge (immune `dfg`) |
| Floor 6: M2-F | `fgh/dej;G` | `de->ab` | `fgh/abj;B` | `h->d` (#46, id) | `dfg/abj;G` | floor dodge (immune `dfg`) |
| Floor 6: M2-F | `fgh/dej;G` | `e->a` | `fgh/adj;B` | `h->e` (#47, id) | `efg/adj;G` | floor dodge (immune `efg`) |
| Floor 6: M2-F | `fgh/dej;G` | `e->b` | `fgh/bdj;B` | `h->e` (#48, id) | `efg/bdj;G` | floor dodge (immune `efg`) |
| Floor 6: M2-F | `fgh/dej;G` | `e->i` | `fgh/dij;B` | `h->e` (#50, id) | `efg/dij;G` | floor dodge (immune `efg`) |
| Floor 6: M2-F | `fgh/dej;G` | `j->i` | `fgh/dei;B` | `f->b` (#40, id) | `bgh/dei;G` | floor dodge (no Gray W0) |

Floor totals: **42** Gray moves = **6** Black W0 + **36** dodges (**22** reaching an immune Black shape).

## 2. Upper Proof Tree: V5 `[6]`, M1 `[8]`/`[10]`, M2 `[6]`/`[8]`/`[10]`, and Three Roots `[11]`

| Node | Gray turn `[n]` | Gray move | Black turn `[n-1]` | Black answer (Table 25) | Arrival | Closing clause |
|---|---|---|---|---|---|---|
| V5 | `abj/efg;G` `[6]` | `e->d` | `abj/dfg;B` `[5]` | `b->e` (#13, id) | `aej/dfg;G` | entry: gate `<aej>_2` |
| V5 | `abj/efg;G` `[6]` | `e->h` | `abj/fgh;B` `[5]` | `j->i` (#14, id) | `abi/fgh;G` | row -> V5-F2 `[4]` |
| V5 | `abj/efg;G` `[6]` | `e->i` | `abj/fgi;B` `[5]` | `ab->de` (#27, id) | `dej/fgi;G` | entry: shuttle K1 / brace foundation (half-turn) |
| V5 | `abj/efg;G` `[6]` | `ef->de` | `abj/deg;B` `[5]` | `j->f` (#12, id) | `abf/deg;G` | entry: gate `<abf>_1` |
| V5 | `abj/efg;G` `[6]` | `ef->hi` | `abj/ghi;B` `[5]` | `j->f` (#28, id) | `abf/ghi;G` | entry: gate `<abf>_1` |
| V5 | `abj/efg;G` `[6]` | `efg->def` | `abj/def;B` `[5]` | `j->i` (#5, id) | `abi/def;G` | row -> V5-F1 `[4]` |
| V5 | `abj/efg;G` `[6]` | `f->c` | `abj/ceg;B` `[5]` | `ab=>c` | terminal | W0 |
| V5 | `abj/efg;G` `[6]` | `f->i` | `abj/egi;B` `[5]` | `a->d` (#18, id) | `bdj/egi;G` | row -> V5-F3 `[4]` |
| V5 | `abj/efg;G` `[6]` | `g->c` | `abj/cef;B` `[5]` | `ab=>c` | terminal | W0 |
| M1-mid (`abh/cde;G` at [8]) | `abh/cde;G` `[8]` | `c->f` | `abh/def;B` `[7]` | `ab->bc` (#31, id) | `bch/def;G` | row -> V5 (left-right) `[6]` |
| M1-mid (`abh/cde;G` at [8]) | `abh/cde;G` `[8]` | `c->g` | `abh/deg;B` `[7]` | `b->f` (#29, id) | `afh/deg;G` | row -> M1 `[6]` |
| M1-mid (`abh/cde;G` at [8]) | `abh/cde;G` `[8]` | `de->ef` | `abh/cef;B` `[7]` | `ab=>c` | terminal | W0 |
| M1-mid (`abh/cde;G` at [8]) | `abh/cde;G` `[8]` | `e->f` | `abh/cdf;B` `[7]` | `ab=>c` | terminal | W0 |
| M1-mid (`abh/cde;G` at [8]) | `abh/cde;G` `[8]` | `e->i` | `abh/cdi;B` `[7]` | `ab=>c` | terminal | W0 |
| M1 (`afh/deg;G` at [10]) | `afh/deg;G` `[10]` | `e->b` | `afh/bdg;B` `[9]` | `h->e` (#32, id) | `aef/bdg;G` | entry: W1 (Black aef, b_wait=4) |
| M1 (`afh/deg;G` at [10]) | `afh/deg;G` `[10]` | `e->i` | `afh/dgi;B` `[9]` | `a->e` (#32, top-bottom) | `efh/dgi;G` | entry: W1 (Black efh, b_wait=4) |
| M1 (`afh/deg;G` at [10]) | `afh/deg;G` `[10]` | `g->c` | `afh/cde;B` `[9]` | `f->b` (#30, id) | `abh/cde;G` | row -> M1-mid/F `[8]` |
| M1 (`afh/deg;G` at [10]) | `afh/deg;G` `[10]` | `g->j` | `afh/dej;B` `[9]` | `f->i` (#30, top-bottom) | `ahi/dej;G` | row -> M1-mid/F (top-bottom) `[8]` |
| M2-L6 (`bgh/dei;G` at [6]) | `bgh/dei;G` `[6]` | `d->a` | `bgh/aei;B` `[5]` | `g->c` (#43, id) | `bch/aei;G` | entry: shuttle K2 (top-bottom) |
| M2-L6 (`bgh/dei;G` at [6]) | `bgh/dei;G` `[6]` | `de->ef` | `bgh/efi;B` `[5]` | `g->j` (#23, left-right) | `bhj/efi;G` | row -> V3 (top-bottom) `[4]` |
| M2-L6 (`bgh/dei;G` at [6]) | `bgh/dei;G` `[6]` | `e->a` | `bgh/adi;B` `[5]` | `h->e` (#42, id) | `beg/adi;G` | entry: brace foundation bdf (left-right) |
| M2-L6 (`bgh/dei;G` at [6]) | `bgh/dei;G` `[6]` | `e->f` | `bgh/dfi;B` `[5]` | `h->e` (#44, id) | `beg/dfi;G` | entry: brace foundation bdf (left-right) |
| M2-L6 (`bgh/dei;G` at [6]) | `bgh/dei;G` `[6]` | `ei->ae` | `bgh/ade;B` `[5]` | `g->c` (#41, id) | `bch/ade;G` | entry: shuttle K0 (top-bottom) |
| M2-L6 (`bgh/dei;G` at [6]) | `bgh/dei;G` `[6]` | `ei->fj` | `bgh/dfj;B` `[5]` | `b->e` (#21, left-right) | `egh/dfj;G` | entry: brace foundation cdf (half-turn) |
| M2-L6 (`bgh/dei;G` at [6]) | `bgh/dei;G` `[6]` | `i->f` | `bgh/def;B` `[5]` | `g->c` (#20, left-right) | `bch/def;G` | row -> V5 (left-right) `[4]` |
| M2-L6 (`bgh/dei;G` at [6]) | `bgh/dei;G` `[6]` | `i->j` | `bgh/dej;B` `[5]` | `b->f` (#45, id) | `fgh/dej;G` | row -> M2-F `[4]` |
| M2-L8 (`fgh/ade;G` at [8]) | `fgh/ade;G` `[8]` | `a->b` | `fgh/bde;B` `[7]` | `h->i` (#38, id) | `fgi/bde;G` | entry: brace foundation bde (half-turn) |
| M2-L8 (`fgh/ade;G` at [8]) | `fgh/ade;G` `[8]` | `ae->ei` | `fgh/dei;B` `[7]` | `f->b` (#40, id) | `bgh/dei;G` | row -> M2-L6 `[6]` |
| M2-L8 (`fgh/ade;G` at [8]) | `fgh/ade;G` `[8]` | `e->b` | `fgh/abd;B` `[7]` | `h->e` (#37, id) | `efg/abd;G` | entry: W1 (Black efg, b_wait=8) |
| M2-L8 (`fgh/ade;G` at [8]) | `fgh/ade;G` `[8]` | `e->i` | `fgh/adi;B` `[7]` | `h->e` (#39, id) | `efg/adi;G` | entry: W1 (Black efg, b_wait=8) |
| M2 (`fhj/abd;G` at [10]) | `fhj/abd;G` `[10]` | `a->e` | `fhj/bde;B` `[9]` | `fj=>b` | terminal | W0 |
| M2 (`fhj/abd;G` at [10]) | `fhj/abd;G` `[10]` | `ab->bc` | `fhj/bcd;B` `[9]` | `fj=>b` | terminal | W0 |
| M2 (`fhj/abd;G` at [10]) | `fhj/abd;G` `[10]` | `b->c` | `fhj/acd;B` `[9]` | `h->e` (#35, id) | `efj/acd;G` | entry: W1 (Black efj, b_wait=4) |
| M2 (`fhj/abd;G` at [10]) | `fhj/abd;G` `[10]` | `b->e` | `fhj/ade;B` `[9]` | `j->g` (#36, id) | `fgh/ade;G` | row -> M2-L8 `[8]` |
| M2 (`fhj/abd;G` at [10]) | `fhj/abd;G` `[10]` | `d->e` | `fhj/abe;B` `[9]` | `fj=>b` | terminal | W0 |

### Three Roots at `[11]` (Theorem 4.9)

| Root (B to move) | Table 25 move | Arrival (G to move) | Closes at `[10]` via |
|---|---|---|---|
| `abh/deg;B` | `b->f` (#29, id) | `afh/deg;G` | M1 `[10]` |
| `ach/deg;B` | `c->f` (#33, id) | `afh/deg;G` | M1 `[10]` |
| `chj/abd;B` | `c->f` (#34, id) | `fhj/abd;G` | M2 `[10]` |
