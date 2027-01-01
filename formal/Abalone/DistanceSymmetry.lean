import Abalone.DistanceCheck
import Abalone.BoardImages

/-!
# The distance check is symmetric

If the level table and the distance table take the same value at every live
board and its three images (`TableSym`, derived from the kernel's orbit checks
in `DistanceColorRepFamilies`), then the one-step check `checkPos` takes the
same value at a position and at each of its images (`checkPos_pos`). The proof
uses the game symmetry of `BoardSymmetry` and the fact that `checkPos` only asks
whether some successor is good and whether all successors are acceptable. It
does not use any invariance derived from the distance certificate. Images,
representatives and successor correspondences come from `BoardImages`;
`DistanceColorSymmetry` adds the color swap.
-/

namespace Abalone.DistanceSymmetry
open AbstractGame Abalone.DistanceCheck Abalone.LevelCheck Abalone.BoardImages

/-! ## Table symmetry under the four board symmetries -/

def TableSym : Prop :=
  ∀ b : Board, Rules.liveBoard b = true → ∀ f : Frame4,
    code (transform f b) = code b ∧ dist (transform f b) = dist b

theorem codeSym_of (sym : TableSym) : CodeSym := fun b live f => (sym b live f).1

/-! ## Lookups at images -/

theorem live_of_isLb {t : Rules.Position} (h : isLb t = true) : Rules.winner t = none := by
  apply Classical.byContradiction
  intro hw
  simp [isLb, llev, hw] at h

theorem live_of_isWb {t : Rules.Position} (h : isWb t = true) : Rules.winner t = none := by
  apply Classical.byContradiction
  intro hw
  simp [isWb, wlev, hw] at h

theorem dist_pos (sym : TableSym) (f : Frame4) {t : Rules.Position} (live : Rules.winner t = none) :
    dist (BoardSymmetry.pos f t).val = dist t.val :=
  (sym t.val (Rules.live_of_no_winner t live) f).2

theorem ended_pos (f : Frame4) (t : Rules.Position) : ended (BoardSymmetry.pos f t) = ended t := by
  simp only [ended, winner_pos]

theorem isWb_pos (sym : TableSym) (f : Frame4) (t : Rules.Position) : isWb (BoardSymmetry.pos f t) = isWb t := by
  simp only [isWb, wlev_pos (codeSym_of sym)]

theorem isLb_pos (sym : TableSym) (f : Frame4) (t : Rules.Position) : isLb (BoardSymmetry.pos f t) = isLb t := by
  simp only [isLb, llev_pos (codeSym_of sym)]

theorem goodW_pos (sym : TableSym) (f : Frame4) (k : Nat) (t : Rules.Position) : goodW k (BoardSymmetry.pos f t) = goodW k t := by
  unfold goodW
  rw [ended_pos, isLb_pos sym]
  by_cases h : isLb t = true
  · rw [dist_pos sym f (live_of_isLb h)]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_and]

theorem okW_pos (sym : TableSym) (f : Frame4) (k : Nat) (t : Rules.Position) : okW k (BoardSymmetry.pos f t) = okW k t := by
  unfold okW
  rw [ended_pos, isLb_pos sym]
  by_cases h : isLb t = true
  · rw [dist_pos sym f (live_of_isLb h)]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, Bool.true_or]

theorem goodL_pos (sym : TableSym) (f : Frame4) (k : Nat) (t : Rules.Position) : goodL k (BoardSymmetry.pos f t) = goodL k t := by
  unfold goodL
  rw [isWb_pos sym]
  by_cases h : isWb t = true
  · rw [dist_pos sym f (live_of_isWb h)]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_and]

theorem okL_pos (sym : TableSym) (f : Frame4) (k : Nat) (t : Rules.Position) : okL k (BoardSymmetry.pos f t) = okL k t := by
  unfold okL
  rw [ended_pos, isWb_pos sym]
  by_cases h : isWb t = true
  · rw [dist_pos sym f (live_of_isWb h)]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.and_false, Bool.false_and]

/-! ## The fold only asks "some good, all acceptable" -/

theorem foldW (k : Nat) : ∀ (ts : List Rules.Position) (g ok : Bool),
    ts.foldl (stepW k) (g, ok) = (g || ts.any (goodW k), ok && ts.all (okW k))
  | [], g, ok => by simp
  | t :: ts, g, ok => by
      simp only [List.foldl_cons, stepW, foldW k ts, List.any_cons, List.all_cons,
        Bool.or_assoc, Bool.and_assoc]

theorem foldL (k : Nat) : ∀ (ts : List Rules.Position) (g ok : Bool),
    ts.foldl (stepL k) (g, ok) = (g || ts.any (goodL k), ok && ts.all (okL k))
  | [], g, ok => by simp
  | t :: ts, g, ok => by
      simp only [List.foldl_cons, stepL, foldL k ts, List.any_cons, List.all_cons,
        Bool.or_assoc, Bool.and_assoc]

/-- The one-step distance check has the same value at a live position and its image. -/
theorem checkPos_pos (sym : TableSym) (f : Frame4) (s : Rules.Position) (live : Rules.winner s = none) :
    DistanceCheck.checkPos (BoardSymmetry.pos f s) = DistanceCheck.checkPos s := by
  unfold DistanceCheck.checkPos
  rw [isWb_pos sym, isLb_pos sym, dist_pos sym f live, foldW, foldW, foldL, foldL,
    any_pos f live, all_pos f live, any_pos f live, all_pos f live]
  simp only [goodW_pos sym, okW_pos sym, goodL_pos sym, okL_pos sym]

end Abalone.DistanceSymmetry
