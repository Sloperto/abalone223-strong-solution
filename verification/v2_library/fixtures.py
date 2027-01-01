"""Fixtures for the eight proofs_v2 modules as part of the library.

Each entry is (expected exit code, complete Lean source, diagnostic substring). Every source imports the
library root `Abalone` and nothing else, so it compiles only if the root reaches the modules. The positive
entry calls theorems of seven of the modules by their full names and puts three of them together; it also
proves that both rejected claims are false. A `decide +kernel` rejection must be the verdict "proved that
the proposition ... is false"; a bound stronger than a theorem gives must fail to typecheck.
"""

PREFIX = """import Abalone
open AbstractGame Abalone Abalone.Cell10
set_option maxRecDepth 100000
"""

FALSE = 'proved that the proposition'

FIXTURES = {
    'root_together': (0, PREFIX + """
/-! Theorems of the proofs_v2 modules, called through the library root alone. -/

/-- `RBaseGates`: Theorem B, and the non-loss at a gate (from Theorem G). -/
example (s : Rules.Position) (h : RBaseGates.base s.val = true) : Nonloss Rules.game .first s :=
  RBaseGates.theorem_B s h
example (s : Rules.Position) (one : 1 ≤ RBaseGates.level s.val)
    (lt : RBaseGates.level s.val < RBaseGates.outside) : Nonloss Rules.game .first s :=
  RBaseGates.gate_nonloss s one lt

/-- `RStartOuter` (on `RStartCentral`): Black does not lose from a start of R. -/
example (s : Rules.Position) (h : RSource.Source s) : Nonloss Rules.game .first s :=
  RStartOuter.nonloss s h

/-- `LowerHuman`: Gray has no win within 11 plies at the three roots. -/
example : (¬ ∃ σ : Strategy Rules.game .second, WinWithin σ LowerHuman.h01 11) ∧
    (¬ ∃ σ : Strategy Rules.game .second, WinWithin σ LowerHuman.h02 11) ∧
    (¬ ∃ σ : Strategy Rules.game .second, WinWithin σ LowerHuman.h03 11) :=
  ⟨LowerHuman.h01_no_eleven, LowerHuman.h02_no_eleven, LowerHuman.h03_no_eleven⟩

/-- `EBDefense`: Black to move with both centres empty does not lose outside K_E. -/
example (s : Rules.Position) (h : EBDefense.isE s.val = true) (out : EBDefense.inKE s.val = false) :
    Nonloss Rules.game .first s := EBDefense.e_nonloss s h out

/-- `SDefense`: Black to move in S does not lose outside Q and H_L. -/
example (s : Rules.Position) (h : SDefense.isS s.val = true) (nq : EBDefense.quiet s.val = false)
    (nh : SDefense.hlBoards.contains s.val = false) : Nonloss Rules.game .first s :=
  SDefense.s_nonloss s h nq nh

/-- `StrongHuman`: the counts and the drawn start. -/
example : StrongHuman.allBoards.length = 8400 ∧ (StrongHuman.allBoards.filter StrongHuman.W).length = 4880 ∧
    (StrongHuman.allBoards.filter StrongHuman.L).length = 1700 ∧
    (StrongHuman.allBoards.filter fun x => !StrongHuman.W x && !StrongHuman.L x).length = 1820 :=
  StrongHuman.counts
example (s : Rules.Position) (h : s.val ∈ StrongHuman.starts) :
    Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s := (StrongHuman.start_draw s h).2

/-- `UpperHuman`: the roots are exactly 12, and the longest win is 12. -/
example : (∃ σ : Strategy Rules.game .second, WinWithin σ LowerHuman.h01 12) ∧
    ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ LowerHuman.h01 11 :=
  UpperHuman.root_exact LowerHuman.h01 (Or.inl rfl)
example : UpperHuman.AllWinsWithin 12 ∧ ∀ n, UpperHuman.AllWinsWithin n → 12 ≤ n :=
  UpperHuman.maximum_twelve

/-- Together: every live position is a win within 11 plies for the side to move, a win within 12 plies for
the other side, or a position where neither side loses (`StrongHuman.strong_solution` with the bounds of
`UpperHuman`). -/
example (s : Rules.Position) (live : Rules.winner s = none) :
    (StrongHuman.W s.val = true ∧ ∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 11) ∨
    (StrongHuman.L s.val = true ∧ ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 12) ∨
    (Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s) := by
  rcases StrongHuman.strong_solution s live with ⟨w, _⟩ | ⟨l, _⟩ | ⟨_, n1, n2⟩
  · exact Or.inl ⟨w, UpperHuman.W_win_eleven s live w⟩
  · exact Or.inr (Or.inl ⟨l, UpperHuman.L_win_twelve s live l⟩)
  · exact Or.inr (Or.inr ⟨n1, n2⟩)

/-- The same root still reaches the old library: the new longest win is the old statement. -/
example : MaximumTwelve.AllWinsWithin 12 ∧ ∀ n, MaximumTwelve.AllWinsWithin n → 12 ≤ n :=
  UpperHuman.maximum_twelve

/-- The two rejected claims are false: no bound 11, and the standard start (Black to move) is not W.
None of the four standard starts is W. -/
example : ¬ UpperHuman.AllWinsWithin 11 := fun h => absurd (UpperHuman.twelve_needed h) (by decide)
example : EBDefense.board [c,g,j] [a,d,h] .first ∈ StrongHuman.starts := List.Mem.head _
example : StrongHuman.W (EBDefense.board [c,g,j] [a,d,h] .first) = false := by decide +kernel
example : (StrongHuman.starts.any StrongHuman.W) = false := by decide +kernel
""", None),
    # The standard start cgj/adh with Black to move is a win for Black (the claim of s_strong's fixture).
    'false:start_is_w': (1, PREFIX + """
example : StrongHuman.W (EBDefense.board [c,g,j] [a,d,h] .first) = true := by decide +kernel
""", FALSE),
    # Every finite win is within 11 plies: a bound stronger than the theorem gives.
    'false:maximum_eleven': (1, PREFIX + """
example : UpperHuman.AllWinsWithin 11 := UpperHuman.all_wins_within_twelve
""", 'type mismatch'),
}
