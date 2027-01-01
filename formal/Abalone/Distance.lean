import Abalone.DistanceColorRep
import Abalone.DistanceProof

/-!
# Exact termination distance and the maximum 12

For every live W or L position the table entry `dist` is exactly the least
budget within which the winner (the side to move in W, its opponent in L) can
force a win: `optimal_W`, `optimal_L`. Every entry is at most 12
(`distance_le_twelve`), and 24 positions have distance 12 (`twelve_count`),
among them v1.1 12.2's three roots, where Gray wins within 12 but not within 11.
The table is a certificate checked position by position; the proof does not
follow v1.1 section 12's slow-concession and delay-table arguments.
-/

namespace Abalone.DistanceCheck
open AbstractGame Abalone.Cell10

/-- The distance check on every live position. Since 2026-10-27 this comes from the
eight-image representative certificate (`DistanceSymmetry.checked_pos8`), which
checks the equation only at positions whose index is least among their images
under the board symmetries and the color swap, and transfers it by symmetry. -/
theorem checked_pos (s : Rules.Position) (live : Rules.winner s = none) : checkPos s = true :=
  DistanceSymmetry.checked_pos8 s live

end Abalone.DistanceCheck

namespace Abalone.Distance
open AbstractGame Abalone.Cell10 Abalone.StructuralWin Abalone.DistanceCheck Abalone.StrongSolution

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

/-- In a W position the side to move can force a win within n plies exactly when n ≥ dist. -/
theorem optimal_W (s : Rules.Position) (live : Rules.winner s = none) (w : W s = true) (n : Nat) :
    (∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s n) ↔ dist s.val ≤ n := by
  constructor
  · rintro ⟨σ, win⟩
    exact lower checked_pos n s s.val.turn live (Or.inl ⟨w, rfl⟩) σ win
  · intro le
    have up := (upper checked_pos (dist s.val) s live rfl).1 s.val.turn rfl w
    exact exists_winWithin_weaken up le

/-- In an L position the opponent can force a win within n plies exactly when n ≥ dist. -/
theorem optimal_L (s : Rules.Position) (live : Rules.winner s = none) (l : L s = true) (n : Nat) :
    (∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s n) ↔ dist s.val ≤ n := by
  have turn : s.val.turn = s.val.turn.other.other := (Player.other_other _).symm
  constructor
  · rintro ⟨σ, win⟩
    exact lower checked_pos n s s.val.turn.other live (Or.inr ⟨l, turn⟩) σ win
  · intro le
    have up := (upper checked_pos (dist s.val) s live rfl).2 s.val.turn.other turn l
    exact exists_winWithin_weaken up le

theorem distance_le_twelve (s : Rules.Position) (live : Rules.winner s = none)
    (decided : W s = true ∨ L s = true) : dist s.val ≤ 12 := by
  rcases decided with w | l
  · exact (range_bounds (check_W (checked_pos s live) ((W_eq s).symm.trans w)).1).2
  · exact (range_bounds (check_L (checked_pos s live) (notW_of_L l) ((L_eq s).symm.trans l)).1).2

/-- Every decided position is won within 12 plies by its winner. -/
theorem win_within_twelve (s : Rules.Position) (live : Rules.winner s = none) :
    (W s = true → ∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 12) ∧
    (L s = true → ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 12) :=
  ⟨fun w => (optimal_W s live w 12).mpr (distance_le_twelve s live (Or.inl w)),
   fun l => (optimal_L s live l 12).mpr (distance_le_twelve s live (Or.inr l))⟩

/-! ## The three roots of v1.1 12.2 -/

def root1 := StructuralNamed.pos [a,b,h] [d,e,g] .first (by decide)
def root2 := StructuralNamed.pos [a,c,h] [d,e,g] .first (by decide)
def root3 := StructuralNamed.pos [c,h,j] [a,b,d] .first (by decide)

theorem roots_lost : L root1 = true ∧ L root2 = true ∧ L root3 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [L_eq] <;> decide

theorem roots_twelve : dist root1.val = 12 ∧ dist root2.val = 12 ∧ dist root3.val = 12 := by decide

/-- At each root Gray (the opponent of Black to move) wins within 12 plies but not within 11. -/
theorem root_exact (s : Rules.Position) (h : s = root1 ∨ s = root2 ∨ s = root3) :
    (∃ σ : Strategy Rules.game .second, WinWithin σ s 12) ∧
    ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ s 11 := by
  have facts : L s = true ∧ dist s.val = 12 ∧ Rules.winner s = none ∧ s.val.turn = .first := by
    rcases h with rfl | rfl | rfl
    · exact ⟨roots_lost.1, roots_twelve.1, by decide, rfl⟩
    · exact ⟨roots_lost.2.1, roots_twelve.2.1, by decide, rfl⟩
    · exact ⟨roots_lost.2.2, roots_twelve.2.2, by decide, rfl⟩
  obtain ⟨l, d12, live, turn⟩ := facts
  have opt := optimal_L s live l
  rw [turn] at opt
  exact ⟨(opt 12).mpr (by omega), fun win => absurd ((opt 11).mp win) (by omega)⟩

/-! ## Counting the distance-12 positions -/

def decidedTwelve (b : Board) : Bool := (isW b || isL b) && dist b == 12
def codeTwelve (b : Board) : Bool := (codeW b || codeL b) && dist b == 12

private def colexBlk (k : Nat) : List CellSet := (colexTriples.drop (6 * k)).take 6

private theorem colexTriples_eq_blks :
    colexTriples =
      colexBlk 0 ++ colexBlk 1 ++ colexBlk 2 ++ colexBlk 3 ++ colexBlk 4 ++
      colexBlk 5 ++ colexBlk 6 ++ colexBlk 7 ++ colexBlk 8 ++ colexBlk 9 ++
      colexBlk 10 ++ colexBlk 11 ++ colexBlk 12 ++ colexBlk 13 ++ colexBlk 14 ++
      colexBlk 15 ++ colexBlk 16 ++ colexBlk 17 ++ colexBlk 18 ++ colexBlk 19 := by
  decide +kernel

private def rowOfBlack (black : CellSet) : List Board :=
  colexTriples.flatMap fun gray => [⟨black, gray, .first⟩, ⟨black, gray, .second⟩]

private def boardsBlk (k : Nat) : List Board :=
  ((colexBlk k).flatMap rowOfBlack).filter Rules.liveBoard

private theorem allBoards_eq_append :
    allBoards =
      boardsBlk 0 ++ boardsBlk 1 ++ boardsBlk 2 ++ boardsBlk 3 ++ boardsBlk 4 ++
      boardsBlk 5 ++ boardsBlk 6 ++ boardsBlk 7 ++ boardsBlk 8 ++ boardsBlk 9 ++
      boardsBlk 10 ++ boardsBlk 11 ++ boardsBlk 12 ++ boardsBlk 13 ++ boardsBlk 14 ++
      boardsBlk 15 ++ boardsBlk 16 ++ boardsBlk 17 ++ boardsBlk 18 ++ boardsBlk 19 := by
  change (colexTriples.flatMap rowOfBlack).filter Rules.liveBoard = _
  rw [colexTriples_eq_blks]
  simp only [List.flatMap_append, List.filter_append]
  rfl

private theorem twelve_blk_0 : ((boardsBlk 0).filter codeTwelve).length = 1 := by decide +kernel
private theorem twelve_blk_1 : ((boardsBlk 1).filter codeTwelve).length = 0 := by decide +kernel
private theorem twelve_blk_2 : ((boardsBlk 2).filter codeTwelve).length = 0 := by decide +kernel
private theorem twelve_blk_3 : ((boardsBlk 3).filter codeTwelve).length = 1 := by decide +kernel
private theorem twelve_blk_4 : ((boardsBlk 4).filter codeTwelve).length = 4 := by decide +kernel
private theorem twelve_blk_5 : ((boardsBlk 5).filter codeTwelve).length = 5 := by decide +kernel
private theorem twelve_blk_6 : ((boardsBlk 6).filter codeTwelve).length = 2 := by decide +kernel
private theorem twelve_blk_7 : ((boardsBlk 7).filter codeTwelve).length = 0 := by decide +kernel
private theorem twelve_blk_8 : ((boardsBlk 8).filter codeTwelve).length = 0 := by decide +kernel
private theorem twelve_blk_9 : ((boardsBlk 9).filter codeTwelve).length = 0 := by decide +kernel
private theorem twelve_blk_10 : ((boardsBlk 10).filter codeTwelve).length = 0 := by decide +kernel
private theorem twelve_blk_11 : ((boardsBlk 11).filter codeTwelve).length = 0 := by decide +kernel
private theorem twelve_blk_12 : ((boardsBlk 12).filter codeTwelve).length = 1 := by decide +kernel
private theorem twelve_blk_13 : ((boardsBlk 13).filter codeTwelve).length = 1 := by decide +kernel
private theorem twelve_blk_14 : ((boardsBlk 14).filter codeTwelve).length = 3 := by decide +kernel
private theorem twelve_blk_15 : ((boardsBlk 15).filter codeTwelve).length = 0 := by decide +kernel
private theorem twelve_blk_16 : ((boardsBlk 16).filter codeTwelve).length = 0 := by decide +kernel
private theorem twelve_blk_17 : ((boardsBlk 17).filter codeTwelve).length = 4 := by decide +kernel
private theorem twelve_blk_18 : ((boardsBlk 18).filter codeTwelve).length = 0 := by decide +kernel
private theorem twelve_blk_19 : ((boardsBlk 19).filter codeTwelve).length = 2 := by decide +kernel

theorem code_twelve_count : (allBoards.filter codeTwelve).length = 24 := by
  rw [allBoards_eq_append]
  simp only [List.filter_append, List.length_append,
    twelve_blk_0, twelve_blk_1, twelve_blk_2, twelve_blk_3, twelve_blk_4,
    twelve_blk_5, twelve_blk_6, twelve_blk_7, twelve_blk_8, twelve_blk_9,
    twelve_blk_10, twelve_blk_11, twelve_blk_12, twelve_blk_13, twelve_blk_14,
    twelve_blk_15, twelve_blk_16, twelve_blk_17, twelve_blk_18, twelve_blk_19]

/-- Exactly 24 of the 8,400 live positions have distance 12. -/
theorem twelve_count : (allBoards.filter decidedTwelve).length = 24 := by
  rw [List.filter_congr (q := codeTwelve) fun b member => by
    simp only [decidedTwelve, codeTwelve, isW_code b (allBoards_live member),
      isL_code b (allBoards_live member)]]
  exact code_twelve_count

end Abalone.Distance
