# English Tabular Reply Ledgers (`proofs_v2_en/`)

This directory provides complete, self-contained **English tabular reply ledgers**
matching every finite opponent-reply check indexed in Table 12 (Section 3.5) of the
manuscript *A Strong Solution of 2x2x3 Abalone: Human-Readable Geometric Proof,
Lean 4 Certification, and Repetition Histories*.

Whereas `proofs_v2/` preserves the original six Korean chapters (SHA-256 pinned by
the Lean 4 unit checkers and library audit), `proofs_v2_en/` makes every reply-by-reply
verification ledger accessible directly in English and adds a standalone verifier
(`verify_ledgers.py`) that checks every table row from the Section 2.1 rules and the
paper's rule tables, without reading `results/` or `formal/`.

## Contents

| File | Paper section & Table 12 row | Scope |
|---|---|---|
| `01_BRACE_AND_GATES.md` | Section 3.2 (Theorems 3.3, 3.4; Tables 5, 6, 24) | Worked walkthrough of `<aeh>_3`; all 11 BR2 blockades; all BR3 braced Black turns; all 26 BR4 pre-blockades; shuttles K0-K2, A0-A1; all 122 admissible non-foundation gate turns (648 Gray reply incidences: 647 geometric + 1 immobile pass `bei/adh;G`). |
| `02_EB_DEFENSE.md` | Section 3.3 Classes E & B (Theorem 3.6; Tables 7, 8) | All 13 yielding states (74 moves); K_E (EL1-EL6, 40 moves); complete EE arrival check (all 11 EE shapes); BX1-BX7 (incl. 8+8 replies); B9 nine candidates (Black moves + all 15 safe Black moves / 13 Gray arrivals). |
| `03_S_STRONG_SOLUTION.md` | Sections 3.3-3.4 Class S & Start (Theorems 3.7, 3.10; Tables 9, 11) | Complete SP 81-constellation ledger (60 closings + 18 N0 with all moves + 3 H_L); SQ0-SQ3 (20 moves); H_L (24 moves, SD1-SD6) & H_W; DN-S (DS1-DS10); standard start reduction. |
| `04_DISTANCE_LOWER.md` | Section 4.2 Lower Bound (Theorem 4.9; Table 25) | Complete budget-recursion reply ledger for all 6 floors (42 Gray moves: 6 W0 + 36 dodges, 22 immune) and upper tree (V5[6], M1[8]/[10], M2[6]/[8]/[10], three roots [11]). |
| `05_DISTANCE_UPPER.md` | Section 4.1 Upper Bound (Lemmas 4.2-4.3, Theorem 4.4; Tables 13-15) | Lemma 4.3 Q8 / Q* checks (`cej/afg;B`, `bej/afg;B`); small yielding-state costs q; BX6 cost bounds; SD1-SD3 yielding states; backward enumerations (into Q*, NX1-NX4, EB1-EB3) and QE1-QE3 (14 Black moves). |
| `verify_ledgers.py` | Standalone ledger verifier | Parses every cell of the five Markdown ledgers above by full-string grammars and recomputes it from the Section 2.1 rules and from its own transcription of the paper's rule tables (Tables 5, 6, 7, 8, 9, 11, 15, 24, 25 and the B9 rules; `verification/appendix_d/verify_appD.py` compares that transcription with the paper and the Lean sources): legality (exact paired unit-step direction), exhaustiveness of every opponent-reply list, every prescribed move, closing label, cost `b`/`q`, outcome, row identifier and Table 25 row/frame reference. Gate names are printed as inline code (`` `<abe>_2` ``) so that Markdown renderers keep them; the verifier rejects `<` followed by a letter outside an inline code span and any bare carriage return. Text outside the table rows is pinned by SHA-256. The run ends with built-in negative controls: in-memory mutations of the ledgers that must each be rejected (nothing is written). |

*(Theorem 3.1's 22 + 9 = 31 replies are already printed in full in English in Section 3.1 and Table 4 of the manuscript.)*

## Verification Command

From the archive root (Python 3.10+, standard library only; works identically under `-O` and `-OO`):

```bash
python -X utf8 -B proofs_v2_en/verify_ledgers.py
```
