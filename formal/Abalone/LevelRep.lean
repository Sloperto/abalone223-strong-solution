import Abalone.LevelRepFamilies

/-!
# The level check on every live position, from eight-image representatives

`LevelRepFamilies` checks, at every live board whose index is least among its
eight images, that the level table and the base predicates are constant on its
orbit and that the one-step level check holds. `invariant_of_orbits` turns the
orbit checks into `KeyInv`; with `checkPos_pos` and `checkPos_swap` this gives
the check on every live position (`checked_pos`), the hypothesis that
`LevelCorr.corr` needs for the strong solution.
-/

namespace Abalone.LevelSymmetry
open AbstractGame Abalone.BoardImages

theorem repCheckL_live (b : Board) (live : Rules.liveBoard b = true) : repCheckL b = true := by
  have counts := live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at counts
  have black := XFoundation.triple_cover b.black counts.1.2
  exact List.all_eq_true.mp (lrep_family b.black black) b (member_candidates b live)

theorem keyInv : KeyInv := fun b live f c =>
  invariant_of_orbits keyL (fun r rlive canon => by
    have check := repCheckL_live r rlive
    simp only [repCheckL, rlive, canon, Bool.not_true, Bool.false_or, Bool.and_eq_true] at check
    exact check.1) b live f c

theorem checked_canonical (r : Rules.Position) (live : Rules.winner r = none)
    (canon : canonical8 r.val = true) : LevelCheck.checkPos r = true := by
  have board := Rules.live_of_no_winner r live
  have check := repCheckL_live r.val board
  simp only [repCheckL, board, canon, Bool.not_true, Bool.false_or, Bool.and_eq_true] at check
  have cb := check.2
  unfold LevelCheck.checkBoard at cb
  split at cb
  next => exact cb
  next h => exact absurd board h

/-- The level check on every live position, checked only at eight-image representatives. -/
theorem checked_pos (s : Rules.Position) (live : Rules.winner s = none) :
    LevelCheck.checkPos s = true := by
  obtain ⟨f, canon | canon⟩ := exists_canonical8 s.val
  · have live' : Rules.winner (BoardSymmetry.pos f s) = none := (winner_pos f s).trans live
    have checked := checked_canonical (BoardSymmetry.pos f s) live' canon
    rw [checkPos_pos keyInv f s live] at checked
    exact checked
  · have liveS : Rules.winner (ColorSwap.swap s) = none := (winner_swap_none s).mpr live
    have live' : Rules.winner (BoardSymmetry.pos f (ColorSwap.swap s)) = none :=
      (winner_pos f _).trans liveS
    have checked := checked_canonical (BoardSymmetry.pos f (ColorSwap.swap s)) live' canon
    rw [checkPos_pos keyInv f _ liveS, checkPos_swap keyInv s live] at checked
    exact checked

end Abalone.LevelSymmetry
