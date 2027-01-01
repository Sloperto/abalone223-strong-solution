import Abalone.RSourceFamilies
import Abalone.RWholeComplete

/-!
# Lean's R equals the Python R₀ ∪ C, position by position

On every live board `RSource.admitted` equals the committed bit table `rbit`
(`admitted_eq`). There are 1,784 such sources (`source_count`), and Black does
not lose from any live table source (`python_r_nonloss`, from `RWhole.nonloss`).
That the table is the output of the Python implementation of v1's R₀ ∪ C is a
regeneration check outside the proof; that the Python implementation reads v1's
prose is a human-reviewed boundary.
-/

namespace Abalone.RSourceCheck
open AbstractGame

theorem checked_board (s : Board) (live : Rules.liveBoard s = true) : checkBoard s = true := by
  have counts := live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at counts
  have black := XFoundation.triple_cover s.black counts.1.2
  have gray := XFoundation.triple_cover s.gray counts.2
  have member : s ∈ LevelCheck.candidates s.black := by
    refine List.mem_flatMap.mpr ⟨s.gray, gray, ?_⟩
    cases turn : s.turn with
    | first => exact List.mem_cons.mpr (Or.inl (by cases s; simp_all))
    | second => exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by cases s; simp_all)))
  exact List.all_eq_true.mp (checked_family s.black black) s member

/-- Lean's R membership equals the Python v1 definition on every live board. -/
theorem admitted_eq (s : Board) (live : Rules.liveBoard s = true) : RSource.admitted s = rbit s := by
  have checked := checked_board s live
  simp only [checkBoard, live, ↓reduceIte, beq_iff_eq] at checked
  exact checked

/-- Off the live boards Lean's R is empty. -/
theorem admitted_dead (s : Board) (dead : Rules.liveBoard s = false) : RSource.admitted s = false := by
  simp [RSource.admitted, dead]

private def colexBlk (k : Nat) : List CellSet := (StrongSolution.colexTriples.drop (6 * k)).take 6

private theorem colexTriples_eq_blks :
    StrongSolution.colexTriples =
      colexBlk 0 ++ colexBlk 1 ++ colexBlk 2 ++ colexBlk 3 ++ colexBlk 4 ++
      colexBlk 5 ++ colexBlk 6 ++ colexBlk 7 ++ colexBlk 8 ++ colexBlk 9 ++
      colexBlk 10 ++ colexBlk 11 ++ colexBlk 12 ++ colexBlk 13 ++ colexBlk 14 ++
      colexBlk 15 ++ colexBlk 16 ++ colexBlk 17 ++ colexBlk 18 ++ colexBlk 19 := by
  decide +kernel

private def rowOfBlack (black : CellSet) : List Board :=
  StrongSolution.colexTriples.flatMap fun gray => [⟨black, gray, .first⟩, ⟨black, gray, .second⟩]

private def boardsBlk (k : Nat) : List Board :=
  ((colexBlk k).flatMap rowOfBlack).filter Rules.liveBoard

private theorem allBoards_eq_append :
    StrongSolution.allBoards =
      boardsBlk 0 ++ boardsBlk 1 ++ boardsBlk 2 ++ boardsBlk 3 ++ boardsBlk 4 ++
      boardsBlk 5 ++ boardsBlk 6 ++ boardsBlk 7 ++ boardsBlk 8 ++ boardsBlk 9 ++
      boardsBlk 10 ++ boardsBlk 11 ++ boardsBlk 12 ++ boardsBlk 13 ++ boardsBlk 14 ++
      boardsBlk 15 ++ boardsBlk 16 ++ boardsBlk 17 ++ boardsBlk 18 ++ boardsBlk 19 := by
  change (StrongSolution.colexTriples.flatMap rowOfBlack).filter Rules.liveBoard = _
  rw [colexTriples_eq_blks]
  simp only [List.flatMap_append, List.filter_append]
  rfl

private theorem rbit_blk_0 : ((boardsBlk 0).filter rbit).length = 67 := by decide +kernel
private theorem rbit_blk_1 : ((boardsBlk 1).filter rbit).length = 106 := by decide +kernel
private theorem rbit_blk_2 : ((boardsBlk 2).filter rbit).length = 69 := by decide +kernel
private theorem rbit_blk_3 : ((boardsBlk 3).filter rbit).length = 48 := by decide +kernel
private theorem rbit_blk_4 : ((boardsBlk 4).filter rbit).length = 144 := by decide +kernel
private theorem rbit_blk_5 : ((boardsBlk 5).filter rbit).length = 112 := by decide +kernel
private theorem rbit_blk_6 : ((boardsBlk 6).filter rbit).length = 62 := by decide +kernel
private theorem rbit_blk_7 : ((boardsBlk 7).filter rbit).length = 129 := by decide +kernel
private theorem rbit_blk_8 : ((boardsBlk 8).filter rbit).length = 85 := by decide +kernel
private theorem rbit_blk_9 : ((boardsBlk 9).filter rbit).length = 111 := by decide +kernel
private theorem rbit_blk_10 : ((boardsBlk 10).filter rbit).length = 110 := by decide +kernel
private theorem rbit_blk_11 : ((boardsBlk 11).filter rbit).length = 94 := by decide +kernel
private theorem rbit_blk_12 : ((boardsBlk 12).filter rbit).length = 99 := by decide +kernel
private theorem rbit_blk_13 : ((boardsBlk 13).filter rbit).length = 42 := by decide +kernel
private theorem rbit_blk_14 : ((boardsBlk 14).filter rbit).length = 62 := by decide +kernel
private theorem rbit_blk_15 : ((boardsBlk 15).filter rbit).length = 144 := by decide +kernel
private theorem rbit_blk_16 : ((boardsBlk 16).filter rbit).length = 64 := by decide +kernel
private theorem rbit_blk_17 : ((boardsBlk 17).filter rbit).length = 110 := by decide +kernel
private theorem rbit_blk_18 : ((boardsBlk 18).filter rbit).length = 80 := by decide +kernel
private theorem rbit_blk_19 : ((boardsBlk 19).filter rbit).length = 46 := by decide +kernel

theorem rbit_count : (StrongSolution.allBoards.filter rbit).length = 1784 := by
  rw [allBoards_eq_append]
  simp only [List.filter_append, List.length_append,
    rbit_blk_0, rbit_blk_1, rbit_blk_2, rbit_blk_3, rbit_blk_4,
    rbit_blk_5, rbit_blk_6, rbit_blk_7, rbit_blk_8, rbit_blk_9,
    rbit_blk_10, rbit_blk_11, rbit_blk_12, rbit_blk_13, rbit_blk_14,
    rbit_blk_15, rbit_blk_16, rbit_blk_17, rbit_blk_18, rbit_blk_19]

/-- There are 1,784 R sources among the 8,400 live positions. -/
theorem source_count : (StrongSolution.allBoards.filter RSource.admitted).length = 1784 := by
  rw [List.filter_congr (q := rbit) fun b member => admitted_eq b (StrongSolution.allBoards_live member)]
  exact rbit_count

/-- Black does not lose from any live position of the Python v1 R₀ ∪ C. -/
theorem python_r_nonloss (s : Rules.Position) (live : Rules.winner s = none) (h : rbit s.val = true) :
    Nonloss Rules.game .first s :=
  RWhole.nonloss s ((admitted_eq s.val (Rules.live_of_no_winner s live)).trans h)

end Abalone.RSourceCheck
