# English Reply Ledger 05: Upper Bound Without Distance Tables (Lemma 4.3, BX/SD, Backward Enumerations, QE1-QE3)

Corresponds to Section 4.1 (Lemmas 4.2-4.3, Tables 13-15, Theorem 4.4)
and `proofs_v2/DISTANCE_UPPER.ko.md` (Sections 1-9; Lean module `Abalone.UpperHuman`).

## 1. Lemma 4.3 (Q8): Slow-Word S-Yielding States (`cej/afg;B` and `bej/afg;B`)

Among the 29 yielding constellations of class S (11 BR2 blockades + 18 N0), matching Gray's
triple against the 10 slow words of Lemma 4.2 leaves `cej/afg;B` (with its top-bottom copy
`cej/fgh;B`, the colour swap of Q*) and `bej/afg;B`. All Black moves at both are checked below.

| State (B to move) | Black move | Arrival (G to move) | Cheapest Gray witness | Cost b |
|---|---|---|---|---|
| `cej/afg;B` | `c->b` | `bej/afg;G` | W1 fg->ef (->aef) | 5 |
| `cej/afg;B` | `e->b` | `bcj/afg;G` | W1 a->e (->efg) | 9 |
| `cej/afg;B` | `e->d` | `cdj/afg;G` | W1 fg->ef (->aef) | 5 |
| `cej/afg;B` | `e->h` | `chj/afg;G` | W1 fg->ef (->aef) | 5 |
| `cej/afg;B` | `e->i` | `cij/afg;G` | W1 fg->ef (->aef) | 5 |
| `cej/afg;B` | `j->i` | `cei/afg;G` | W1 fg->ef (->aef) | 5 |
| `bej/afg;B` | `b->c` | `cej/afg;G` | W1 fg->ef (->aef) | 5 |
| `bej/afg;B` | `be->eh` | `ehj/afg;G` | W1 fg->ef (->aef) | 5 |
| `bej/afg;B` | `e->d` | `bdj/afg;G` | W1 fg->ef (->aef) | 5 |
| `bej/afg;B` | `e->h` | `bhj/afg;G` | W1 fg->ef (->aef) | 5 |
| `bej/afg;B` | `e->i` | `bij/afg;G` | W1 fg->ef (->aef) | 5 |
| `bej/afg;B` | `j->i` | `bei/afg;G` | W1 fg->ef (->aef) | 5 |

Result: `cej/afg;B` (swap of Q*) has `q = 1 + 9 = 10` (uniquely via `e->b`), while `bej/afg;B` has `q = 1 + 5 = 6 <= 8`.

## 2. Exact Cost q of the Small Yielding States Used in Class B and H_L

| State | Label | Yielding side moves | Max opponent b | Cost q = 1 + max b |
|---|---|---|---|---|
| `afh/cgj;G` | SQ0 | 2 | 5 | 6 |
| `abe/cfg;G` | SQ1 (=BX5 arrival) | 6 | 1 | 2 |
| `ehi/fgj;G` | BX1 arrival (TB of SQ1) | 6 | 1 | 2 |
| `afi/cdg;G` | BX2 arrival | 4 | 5 | 6 |
| `afi/cdj;G` | BX3 arrival | 5 | 5 | 6 |
| `afh/cgj;G` | BX4 arrival | 2 | 5 | 6 |
| `bce/aij;G` | BX6 arrival | 7 | 5 | 6 |
| `beh/dij;B` | BX7 | 6 | 1 | 2 |

### BX6 (`ceh/aij;B` -> `eh->be` -> `bce/aij;G`): All Gray Moves and Cost Bounds

| Gray move at `bce/aij;G` | Arrival (B to move) | Cheapest Black witness (cost b) | Note |
|---|---|---|---|
| `a->d` | `bce/dij;B` | W1 b->f (->cef) (b=5) | archive/Lean plays `c->f` (b=7, total 9); cheapest `b->f` gives b=5 (total 7) |
| `i->f` | `bce/afj;B` | W0 bc=>a (b=1) |  |
| `i->h` | `bce/ahj;B` | W0 bc=>a (b=1) |  |
| `ij->fg` | `bce/afg;B` | W0 bc=>a (b=1) |  |
| `ij->hi` | `bce/ahi;B` | W0 bc=>a (b=1) |  |
| `j->f` | `bce/afi;B` | W0 bc=>a (b=1) |  |
| `j->g` | `bce/agi;B` | W0 bc=>a (b=1) |  |

## 3. SD1-SD3 Yielding States Reached from `aeh/cfj;B` (Table 15)

| SD | Yielding state (B to move) | Black move | Arrival (G to move) | Gray witness | Cost b |
|---|---|---|---|---|---|
| SD1 | `ade/bcf;B` | `ae->ei` | `dei/bcf;G` | W0 cf=>i | 1 |
| SD1 | `ade/bcf;B` | `d->h` | `aeh/bcf;G` | W0 bc=>a | 1 |
| SD1 | `ade/bcf;B` | `de->ef` | `aef/bcg;G` | W0 bc=>a | 1 |
| SD1 | `ade/bcf;B` | `de->hi` | `ahi/bcf;G` | W0 bc=>a | 1 |
| SD1 | `ade/bcf;B` | `e->h` | `adh/bcf;G` | W0 bc=>a | 1 |
| SD1 | `ade/bcf;B` | `e->i` | `adi/bcf;G` | W0 bc=>a | 1 |
| SD2 | `adh/cej;B` | `a->b` | `bdh/cej;G` | W1 j->f (->cef) | 5 |
| SD2 | `adh/cej;B` | `h->i` | `adi/cej;G` | W1 j->f (->cef) | 5 |
| SD3 | `deh/fij;B` | `d->a` | `aeh/fij;G` | W0 ij=>h | 1 |
| SD3 | `deh/fij;B` | `de->ab` | `abh/fij;G` | W0 fj=>b | 1 |
| SD3 | `deh/fij;B` | `de->ef` | `efh/gij;G` | W0 ij=>h | 1 |
| SD3 | `deh/fij;B` | `e->a` | `adh/fij;G` | W0 ij=>h | 1 |
| SD3 | `deh/fij;B` | `e->b` | `bdh/fij;G` | W0 fj=>b | 1 |
| SD3 | `deh/fij;B` | `eh->be` | `bde/fij;G` | W0 fj=>b | 1 |

## 4. Three Short Backward Enumerations (Table 13)

### 4.1 Class-S Predecessors of Q* (`afg/cej;G`, Black to move)

| Predecessor (B to move) | Black move to Q* | Status |
|---|---|---|
| `bfg/cej;B` | `b->a` | already has Black W0 `bf=>j` (b=1) |
| `dfg/cej;B` | `d->a` | left-right copy of X* (`deg/afh;B`); bound `1 + 10 = 11` |

### 4.2 Class-N Predecessors NX1-NX4 of X* (`deg/afh;B`, Gray to move)

| ID | Predecessor (G to move) | Gray move to X* | Colour swap (T1 / T2) |
|---|---|---|---|
| NX1 | `deg/abh;G` | `b->f` | T1 `abh/deg;B` |
| NX2 | `deg/ach;G` | `c->f` | T2 `ach/deg;B` |
| NX3 | `deg/ahi;G` | `i->f` | top-bottom copy of T1 |
| NX4 | `deg/ahj;G` | `j->f` | top-bottom copy of T2 |

### 4.3 Class-E Predecessors EB1-EB3 of T1/T2 and Yielding Alternatives QE1-QE3 (14 Black Moves)

At each of EB1-EB3 (Gray to move), rather than entering T1/T2, Gray plays `d->e` to reach
the N-class yielding state QE1-QE3 (outside T1/T2). All 5+4+5 = 14 Black moves are checked below.

| ID | E-state (G to move) | Alternative Gray move | QE state (B to move) | Black move | Arrival (G to move) | Gray witness (cost b) |
|---|---|---|---|---|---|---|
| EB1/QE1 | `abh/dgi;G` | `d->e` | `abh/egi;B` (q=8) | `a->d` | `bdh/egi;G` | W1 g->f (->efi) (b=7) |
| EB1/QE1 | `abh/dgi;G` | `d->e` | `abh/egi;B` (q=8) | `ab->bc` | `bch/egi;G` | W1 g->f (->efi) (b=7) |
| EB1/QE1 | `abh/dgi;G` | `d->e` | `abh/egi;B` (q=8) | `b->c` | `ach/egi;G` | W0 ei=>a (b=1) |
| EB1/QE1 | `abh/dgi;G` | `d->e` | `abh/egi;B` (q=8) | `b->f` | `afh/egi;G` | W0 ei=>a (b=1) |
| EB1/QE1 | `abh/dgi;G` | `d->e` | `abh/egi;B` (q=8) | `h->d` | `abd/egi;G` | W0 ei=>a (b=1) |
| EB2/QE2 | `ach/bdg;G` | `d->e` | `ach/beg;B` (q=8) | `a->d` | `cdh/beg;G` | W0 be=>h (b=1) |
| EB2/QE2 | `ach/bdg;G` | `d->e` | `ach/beg;B` (q=8) | `c->f` | `afh/beg;G` | W0 be=>h (b=1) |
| EB2/QE2 | `ach/bdg;G` | `d->e` | `ach/beg;B` (q=8) | `h->d` | `acd/beg;G` | W1 g->f (->bef) (b=7) |
| EB2/QE2 | `ach/bdg;G` | `d->e` | `ach/beg;B` (q=8) | `h->i` | `aci/beg;G` | W1 g->f (->bef) (b=7) |
| EB3/QE3 | `ach/dgi;G` | `d->e` | `ach/egi;B` (q=8) | `a->b` | `bch/egi;G` | W1 g->f (->efi) (b=7) |
| EB3/QE3 | `ach/dgi;G` | `d->e` | `ach/egi;B` (q=8) | `a->d` | `cdh/egi;G` | W1 g->f (->efi) (b=7) |
| EB3/QE3 | `ach/dgi;G` | `d->e` | `ach/egi;B` (q=8) | `c->b` | `abh/egi;G` | W0 ei=>a (b=1) |
| EB3/QE3 | `ach/dgi;G` | `d->e` | `ach/egi;B` (q=8) | `c->f` | `afh/egi;G` | W0 ei=>a (b=1) |
| EB3/QE3 | `ach/dgi;G` | `d->e` | `ach/egi;B` (q=8) | `h->d` | `acd/egi;G` | W0 ei=>a (b=1) |

Total QE1-QE3 Black moves checked: **14** (5 + 4 + 5; every reply yields Gray W0 or W1 with q <= 10).
