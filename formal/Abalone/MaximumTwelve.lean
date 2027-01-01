import Abalone.LowerDodge
import Abalone.UpperSearch

/-!
# The longest forced win takes exactly 12 plies

From a live position, a side that can force a win at all can force it within 12
plies (`all_wins_within_twelve`), and no smaller bound works (`twelve_needed`).
The upper half comes from `UpperSearch`: a bit-parallel retrograde search of the rules,
whose layers stop growing after 12 plies, with the boards outside them drawn (since
2026-11-13; before, the machine-found claims of `StructuralDistanceMap`). The lower half
comes from `LowerDodge` (Gray's dodge rule and searched replies; no reply table, and of the
15 DL rows only the losing side's first move at each root). Neither half uses (by the constants
it reaches) the strong solution, the level table, the distance certificate or the DB-G claim
list; through imports `StrongSolution` is still loaded.

That exactly 24 positions need 12 plies is shown on the certificate side
(`SymmetryInvariance.twelve_iff_orbit`) and, from the search alone, by
`SearchSolution.exactly_twelve` (since 2026-11-15).
-/

namespace Abalone.MaximumTwelve
open AbstractGame Abalone Abalone.Cell10

/-- From every live position, a side that can force a win at all can do so within `n` plies. -/
def AllWinsWithin (n : Nat) : Prop :=
  ∀ (s : Rules.Position) (p : Player), Rules.winner s = none →
    FiniteWin Rules.game p s → ∃ σ : Strategy Rules.game p, WinWithin σ s n

/-- Two sides cannot both force a win. -/
theorem winner_unique {s : Rules.Position} {p q : Player}
    (hp : FiniteWin Rules.game p s) (hq : FiniteWin Rules.game q s) : p = q := by
  obtain ⟨τ, win⟩ := hq
  cases p <;> cases q
  · rfl
  · exact absurd ⟨τ, win.1⟩ hp.not_nonloss_other
  · exact absurd ⟨τ, win.1⟩ hp.not_nonloss_other
  · rfl

/-- The upper half: 12 plies are always enough. -/
theorem all_wins_within_twelve : AllWinsWithin 12 := fun s p live fw =>
  UpperSearch.twelve s p live fw

/-! ## The three roots of v1.1 12.2 -/

def root1 := StructuralNamed.pos [a,b,h] [d,e,g] .first (by decide)
def root2 := StructuralNamed.pos [a,c,h] [d,e,g] .first (by decide)
def root3 := StructuralNamed.pos [c,h,j] [a,b,d] .first (by decide)

set_option maxRecDepth 100000 in
/-- Each root is in the search's mask of losses within 12 plies. -/
theorem root1_lost : (UpperSearch.masks 12).2.testBit (UpperSearch.idx root1.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem root2_lost : (UpperSearch.masks 12).2.testBit (UpperSearch.idx root2.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem root3_lost : (UpperSearch.masks 12).2.testBit (UpperSearch.idx root3.val) = true := by
  decide +kernel

/-- At each root Gray (the opponent of Black to move) wins within 12 plies but not within 11. -/
theorem root_exact (s : Rules.Position) (h : s = root1 ∨ s = root2 ∨ s = root3) :
    (∃ σ : Strategy Rules.game .second, WinWithin σ s 12) ∧
    ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ s 11 := by
  rcases h with rfl | rfl | rfl
  · exact ⟨UpperSearch.loss_of_mask root1 (by decide) root1_lost, LowerDodge.h01_no_eleven⟩
  · exact ⟨UpperSearch.loss_of_mask root2 (by decide) root2_lost, LowerDodge.h02_no_eleven⟩
  · exact ⟨UpperSearch.loss_of_mask root3 (by decide) root3_lost, LowerDodge.h03_no_eleven⟩

/-- The lower half: a bound that holds for every forced win is at least 12. -/
theorem twelve_needed {n : Nat} (bound : AllWinsWithin n) : 12 ≤ n := by
  obtain ⟨⟨σ, win⟩, slow⟩ := root_exact root1 (Or.inl rfl)
  refine Nat.le_of_not_lt fun lt => slow ?_
  exact exists_winWithin_weaken (bound root1 .second (by decide) ⟨σ, win.winFrom⟩) (by omega)

/-- 12 is the least bound on the forced wins of the game. -/
theorem maximum_twelve : AllWinsWithin 12 ∧ ∀ n, AllWinsWithin n → 12 ≤ n :=
  ⟨all_wins_within_twelve, fun _ => twelve_needed⟩

end Abalone.MaximumTwelve
