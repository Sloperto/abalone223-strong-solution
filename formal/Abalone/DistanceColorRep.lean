import Abalone.DistanceColorRepFamilies

/-!
# The distance check on every live position, from eight-image representatives

`DistanceColorRepFamilies` checks, at every live board whose index is least
among its eight images, that both tables are constant on its orbit and that the
one-step distance check holds. `table_of_orbits` turns the orbit checks into
table invariance under the board symmetries (`TableSym`) and the color swap
(`TableSwap`); with `checkPos_pos` and `checkPos_swap` this gives the check on
every live position (`checked_pos8`), the statement `Distance` uses as `DistanceCheck.checked_pos`.
-/

namespace Abalone.DistanceSymmetry
open AbstractGame Abalone.BoardImages

theorem repCheckO_live (b : Board) (live : Rules.liveBoard b = true) : repCheckO b = true := by
  have counts := live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at counts
  have black := XFoundation.triple_cover b.black counts.1.2
  exact List.all_eq_true.mp (orb_family b.black black) b (member_candidates b live)

theorem tableSymO : TableSym := by
  intro b live f
  simpa [img] using table_of_orbits repCheckO_live b live f false

theorem tableSwapO : TableSwap := by
  intro b live
  simpa [img] using table_of_orbits repCheckO_live b live .I true

theorem checked_canonical8 (r : Rules.Position) (live : Rules.winner r = none)
    (canon : canonical8 r.val = true) : DistanceCheck.checkPos r = true := by
  have board := Rules.live_of_no_winner r live
  have check := repCheckO_live r.val board
  simp only [repCheckO, board, canon, Bool.not_true, Bool.false_or, Bool.and_eq_true] at check
  have cb := check.2
  unfold DistanceCheck.checkBoard at cb
  split at cb
  next => exact cb
  next h => exact absurd board h

/-- The distance check on every live position, checked only at eight-image representatives. -/
theorem checked_pos8 (s : Rules.Position) (live : Rules.winner s = none) :
    DistanceCheck.checkPos s = true := by
  obtain ⟨f, canon | canon⟩ := exists_canonical8 s.val
  · have live' : Rules.winner (BoardSymmetry.pos f s) = none := (winner_pos f s).trans live
    have checked := checked_canonical8 (BoardSymmetry.pos f s) live' canon
    rw [checkPos_pos tableSymO f s live] at checked
    exact checked
  · have liveS : Rules.winner (ColorSwap.swap s) = none := (winner_swap_none s).mpr live
    have live' : Rules.winner (BoardSymmetry.pos f (ColorSwap.swap s)) = none :=
      (winner_pos f _).trans liveS
    have checked := checked_canonical8 (BoardSymmetry.pos f (ColorSwap.swap s)) live' canon
    rw [checkPos_pos tableSymO f _ liveS, checkPos_swap tableSwapO s live] at checked
    exact checked

end Abalone.DistanceSymmetry
