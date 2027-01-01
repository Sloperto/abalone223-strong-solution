import Abalone.DistanceSymmetry

/-!
# The distance check is also symmetric under the color swap

The color swap exchanges both occupancies and the player to move. If the level
and distance tables take the same value at every live board and its color swap
(`TableSwap`), the one-step distance check has the same value at a position and
at its color swap (`checkPos_swap`), by the same argument as for the board
symmetries (`DistanceSymmetry.checkPos_pos`), using the actual-game color swap
`ColorSwap.move_iff`. The eight images, representatives and the orbit argument
come from `BoardImages`: if both tables are constant on the orbit of every
representative (`orbitOK`), they are invariant under the board symmetries
(`TableSym`) and the color swap (`TableSwap`) everywhere (`table_of_orbits`).
-/

namespace Abalone.DistanceSymmetry
open AbstractGame Abalone.DistanceCheck Abalone.LevelCheck Abalone.BoardImages

/-- At a representative, both tables take one value on the whole orbit. -/
def orbitOK (b : Board) : Bool := orbitConst (fun t => (code t, dist t)) b

def repCheckO (b : Board) : Bool :=
  !Rules.liveBoard b || (!canonical8 b || (orbitOK b && DistanceCheck.checkBoard b))

def repFamilyO (black : CellSet) : Bool := (candidates black).all repCheckO

def TableSwap : Prop :=
  ∀ b : Board, Rules.liveBoard b = true → code b.swapColors = code b ∧ dist b.swapColors = dist b

theorem codeSwap_of (tsw : TableSwap) : CodeSwap := fun b live => (tsw b live).1

/-- Orbit constancy at every representative gives table invariance everywhere. -/
theorem table_of_orbits (h : ∀ b, Rules.liveBoard b = true → repCheckO b = true)
    (b : Board) (live : Rules.liveBoard b = true) (f : Frame4) (c : Bool) :
    code (img f c b) = code b ∧ dist (img f c b) = dist b := by
  have inv := invariant_of_orbits (fun t => (code t, dist t)) (fun r rlive canon => by
    have check := h r rlive
    simp only [repCheckO, rlive, canon, Bool.not_true, Bool.false_or, Bool.and_eq_true] at check
    exact check.1) b live f c
  exact Prod.mk.inj inv

/-! ## Lookups at the color swap -/

theorem ended_swap (t : Rules.Position) : ended (ColorSwap.swap t) = ended t := by
  unfold ended
  have h := ColorSwap.swap_winner t
  change Rules.winner (ColorSwap.swap t) = (Rules.winner t).map Player.other at h
  rw [h]
  cases Rules.winner t <;> rfl

theorem isWb_swap (tsw : TableSwap) (t : Rules.Position) : isWb (ColorSwap.swap t) = isWb t := by
  simp only [isWb, wlev_swap (codeSwap_of tsw)]

theorem isLb_swap (tsw : TableSwap) (t : Rules.Position) : isLb (ColorSwap.swap t) = isLb t := by
  simp only [isLb, llev_swap (codeSwap_of tsw)]

theorem dist_swap (tsw : TableSwap) {t : Rules.Position} (live : Rules.winner t = none) :
    dist (ColorSwap.swap t).val = dist t.val :=
  (tsw t.val (Rules.live_of_no_winner t live)).2

theorem goodW_swap (tsw : TableSwap) (k : Nat) (t : Rules.Position) :
    goodW k (ColorSwap.swap t) = goodW k t := by
  unfold goodW
  rw [ended_swap, isLb_swap tsw]
  by_cases h : isLb t = true
  · rw [dist_swap tsw (live_of_isLb h)]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_and]

theorem okW_swap (tsw : TableSwap) (k : Nat) (t : Rules.Position) :
    okW k (ColorSwap.swap t) = okW k t := by
  unfold okW
  rw [ended_swap, isLb_swap tsw]
  by_cases h : isLb t = true
  · rw [dist_swap tsw (live_of_isLb h)]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, Bool.true_or]

theorem goodL_swap (tsw : TableSwap) (k : Nat) (t : Rules.Position) :
    goodL k (ColorSwap.swap t) = goodL k t := by
  unfold goodL
  rw [isWb_swap tsw]
  by_cases h : isWb t = true
  · rw [dist_swap tsw (live_of_isWb h)]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_and]

theorem okL_swap (tsw : TableSwap) (k : Nat) (t : Rules.Position) :
    okL k (ColorSwap.swap t) = okL k t := by
  unfold okL
  rw [ended_swap, isWb_swap tsw]
  by_cases h : isWb t = true
  · rw [dist_swap tsw (live_of_isWb h)]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.and_false, Bool.false_and]

/-- The one-step distance check has the same value at a live position and its color swap. -/
theorem checkPos_swap (tsw : TableSwap) (s : Rules.Position) (live : Rules.winner s = none) :
    DistanceCheck.checkPos (ColorSwap.swap s) = DistanceCheck.checkPos s := by
  unfold DistanceCheck.checkPos
  rw [isWb_swap tsw, isLb_swap tsw, dist_swap tsw live, foldW, foldW, foldL, foldL,
    any_swap live, all_swap live, any_swap live, all_swap live]
  simp only [goodW_swap tsw, okW_swap tsw, goodL_swap tsw, okL_swap tsw]

end Abalone.DistanceSymmetry
