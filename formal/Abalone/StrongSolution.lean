import Abalone.LevelRep
import Abalone.LevelCorr
import AbstractGame.DrawClosure

/-!
# The strong solution in Lean

The kernel-checked level table equals the stage-1 levels (`LevelCorr.corr`).
Its levels stop at W 5 and L 6, so one more level adds nothing: a move into L
makes the source W (DN), and all moves into W make the source L. Hence every
residual position (live, neither W nor L) has a move into the residual set, and
the general draw closure `DrawClosure.both_nonloss` gives both players a
nonlosing strategy there. With stage 1, every live position is exactly one of:
W (the side to move wins), L (the opponent wins), Z (both sides avoid losing),
and the kernel counts W 4,880 / L 1,700 / Z 1,820.
This draw argument certifies closure position by position; it does not follow
the human R / S-defense geometry of v1.
-/

namespace Abalone.LevelCheck
open AbstractGame Abalone.Cell10

/-- The level check holds at every live position. The kernel checks it only at
eight-image representatives (`LevelRepFamilies`); `LevelSymmetry.checked_pos` carries it
to every live position. -/
theorem checked_pos (s : Rules.Position) (live : Rules.winner s = none) : LevelCheck.checkPos s = true :=
  LevelSymmetry.checked_pos s live

end Abalone.LevelCheck

namespace Abalone.StrongSolution
open AbstractGame Abalone.Cell10 Abalone.StructuralWin Abalone.LevelCheck

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

theorem levels (k : Nat) (s : Rules.Position) :
    wle k s = le? (wlev s) k ∧ lle k s = le? (llev s) k :=
  corr checked_pos k s

theorem decodeW_le {v j : Nat} (h : decodeW v = some j) : j ≤ 5 := by
  unfold decodeW at h
  split at h <;> first | (injection h with h; omega) | contradiction

theorem decodeL_le {v j : Nat} (h : decodeL v = some j) : j ≤ 6 := by
  unfold decodeL at h
  split at h <;> first | (injection h with h; omega) | contradiction

theorem wlev_le {s : Rules.Position} {j : Nat} (h : wlev s = some j) : j ≤ 5 := by
  unfold wlev at h
  split at h
  · exact decodeW_le h
  · contradiction

theorem llev_le {s : Rules.Position} {j : Nat} (h : llev s = some j) : j ≤ 6 := by
  unfold llev at h
  split at h
  · exact decodeL_le h
  · contradiction

/-- Above level 5 the win levels stop growing. -/
theorem wle_stable (s : Rules.Position) {k : Nat} (le : 5 ≤ k) : wle k s = W s := by
  unfold W
  rw [(levels k s).1, (levels 5 s).1]
  cases h : wlev s with
  | none => rfl
  | some j =>
    have := wlev_le h
    simp only [le?]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

theorem lle_stable (s : Rules.Position) {k : Nat} (le : 6 ≤ k) : lle k s = L s := by
  unfold L
  rw [(levels k s).2, (levels 6 s).2]
  cases h : llev s with
  | none => rfl
  | some j =>
    have := llev_le h
    simp only [le?]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

/-- DN: a move into L makes the source W. -/
theorem dn {s t : Rules.Position} (legal : Rules.game.Move s t) (lost : L t = true) : W s = true := by
  have live : (Rules.winner s == none) = true := by simp [legal.1]
  have up : wle 7 s = true := by
    simp only [wle, Bool.or_eq_true, Bool.and_eq_true]
    right
    refine ⟨live, List.any_eq_true.mpr ⟨t, legal.2, ?_⟩⟩
    rw [lle_stable t (by decide)]
    exact lost
  rwa [wle_stable s (by decide)] at up

/-- If every move leads into W, the source is L. -/
theorem l_closure {s : Rules.Position} (live : Rules.winner s = none)
    (every : ∀ t, t ∈ Rules.successors s → W t = true) : L s = true := by
  have liveB : (Rules.winner s == none) = true := by simp [live]
  have up : lle 7 s = true := by
    simp only [lle, Bool.or_eq_true, Bool.and_eq_true]
    right
    refine ⟨liveB, List.all_eq_true.mpr fun t member => ?_⟩
    rw [wle_stable t (by decide)]
    exact every t member
  rwa [lle_stable s (by decide)] at up

theorem immediate_W {s t : Rules.Position} (legal : Rules.game.Move s t)
    (won : Rules.game.winner t = some (Rules.game.turn s)) : W s = true := by
  have immediate := (ImmediateWin.winning_move_iff s legal.1).mp ⟨t, legal, won⟩
  apply StructuralNamed.wle_to_W (k := 0) (by decide)
  have live : Rules.winner s = none := legal.1
  simp [wle, live, immediate]

def Wp (s : Rules.Position) : Prop := W s = true
def Lp (s : Rules.Position) : Prop := L s = true

/-- The residual set: live, neither W nor L. -/
abbrev Z (s : Rules.Position) : Prop := DrawClosure.Z Rules.game Wp Lp s

theorem boundary : DrawClosure.Boundary Rules.game Wp Lp where
  alternating legal _ := Rules.move_turn legal
  immediate legal won := immediate_W legal won
  dn legal _ lost := dn legal lost

theorem keep (s : Rules.Position) (residual : Z s) : ∃ t, Rules.game.Move s t ∧ Z t := by
  obtain ⟨live, notW, notL⟩ := residual
  have exists_out : ∃ t, t ∈ Rules.successors s ∧ W t ≠ true := by
    apply Classical.byContradiction
    intro none_out
    apply notL
    exact l_closure live fun t member =>
      Classical.byContradiction fun h => none_out ⟨t, member, h⟩
  obtain ⟨t, member, tnotW⟩ := exists_out
  have legal : Rules.game.Move s t := ⟨live, member⟩
  refine ⟨t, legal, ?_, tnotW, fun tL => notW (dn legal tL)⟩
  apply Classical.byContradiction
  intro dead
  exact notW (immediate_W legal (Rules.ejection_winner_is_mover legal dead))

theorem w_nonloss (s : Rules.Position) (win : Wp s) : Nonloss Rules.game (Rules.game.turn s) s :=
  let ⟨σ, w⟩ := W_finiteWin s win
  ⟨σ, w.1⟩

/-- Every residual position is drawn: both players have a nonlosing strategy. -/
theorem draw (s : Rules.Position) (residual : Z s) :
    Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s :=
  DrawClosure.both_nonloss boundary keep w_nonloss residual

/-- The strong solution: every live position is W, L or Z. -/
theorem strong_solution (s : Rules.Position) (live : Rules.winner s = none) :
    (W s = true ∧ FiniteWin Rules.game s.val.turn s) ∨
    (L s = true ∧ FiniteWin Rules.game s.val.turn.other s) ∨
    (Z s ∧ Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s) := by
  by_cases w : W s = true
  · exact Or.inl ⟨w, W_finiteWin s w⟩
  · by_cases l : L s = true
    · exact Or.inr (Or.inl ⟨l, L_finiteWin s l⟩)
    · have residual : Z s := ⟨live, w, l⟩
      exact Or.inr (Or.inr ⟨residual, draw s residual⟩)

/-- The three cases are exclusive (Z excludes W and L by definition). -/
theorem exclusive (s : Rules.Position) : ¬ (W s = true ∧ L s = true) := fun ⟨w, l⟩ => by
  rw [W_L_disjoint s w] at l
  contradiction

/-! ## Counting the 8,400 live positions -/

def colexWords : List (List Cell10) :=
  [[a,b,c],
   [a,b,d],
   [a,c,d],
   [b,c,d],
   [a,b,e],
   [a,c,e],
   [b,c,e],
   [a,d,e],
   [b,d,e],
   [c,d,e],
   [a,b,f],
   [a,c,f],
   [b,c,f],
   [a,d,f],
   [b,d,f],
   [c,d,f],
   [a,e,f],
   [b,e,f],
   [c,e,f],
   [d,e,f],
   [a,b,g],
   [a,c,g],
   [b,c,g],
   [a,d,g],
   [b,d,g],
   [c,d,g],
   [a,e,g],
   [b,e,g],
   [c,e,g],
   [d,e,g],
   [a,f,g],
   [b,f,g],
   [c,f,g],
   [d,f,g],
   [e,f,g],
   [a,b,h],
   [a,c,h],
   [b,c,h],
   [a,d,h],
   [b,d,h],
   [c,d,h],
   [a,e,h],
   [b,e,h],
   [c,e,h],
   [d,e,h],
   [a,f,h],
   [b,f,h],
   [c,f,h],
   [d,f,h],
   [e,f,h],
   [a,g,h],
   [b,g,h],
   [c,g,h],
   [d,g,h],
   [e,g,h],
   [f,g,h],
   [a,b,i],
   [a,c,i],
   [b,c,i],
   [a,d,i],
   [b,d,i],
   [c,d,i],
   [a,e,i],
   [b,e,i],
   [c,e,i],
   [d,e,i],
   [a,f,i],
   [b,f,i],
   [c,f,i],
   [d,f,i],
   [e,f,i],
   [a,g,i],
   [b,g,i],
   [c,g,i],
   [d,g,i],
   [e,g,i],
   [f,g,i],
   [a,h,i],
   [b,h,i],
   [c,h,i],
   [d,h,i],
   [e,h,i],
   [f,h,i],
   [g,h,i],
   [a,b,j],
   [a,c,j],
   [b,c,j],
   [a,d,j],
   [b,d,j],
   [c,d,j],
   [a,e,j],
   [b,e,j],
   [c,e,j],
   [d,e,j],
   [a,f,j],
   [b,f,j],
   [c,f,j],
   [d,f,j],
   [e,f,j],
   [a,g,j],
   [b,g,j],
   [c,g,j],
   [d,g,j],
   [e,g,j],
   [f,g,j],
   [a,h,j],
   [b,h,j],
   [c,h,j],
   [d,h,j],
   [e,h,j],
   [f,h,j],
   [g,h,j],
   [a,i,j],
   [b,i,j],
   [c,i,j],
   [d,i,j],
   [e,i,j],
   [f,i,j],
   [g,i,j],
   [h,i,j]]

def colexTriples : List CellSet := colexWords.map CellSet.ofList

def allBoards : List Board :=
  (colexTriples.flatMap fun black => colexTriples.flatMap fun gray =>
    [⟨black, gray, .first⟩, ⟨black, gray, .second⟩]).filter Rules.liveBoard

def posOf (b : Board) (h : Rules.liveBoard b = true) : Rules.Position :=
  ⟨b, by simp only [Rules.validBoard, h, Bool.true_or]⟩

def isW (b : Board) : Bool := if h : Rules.liveBoard b = true then W (posOf b h) else false
def isL (b : Board) : Bool := if h : Rules.liveBoard b = true then L (posOf b h) else false
def isZ (b : Board) : Bool := Rules.liveBoard b && !isW b && !isL b

def codeW (b : Board) : Bool := (decodeW (code b)).isSome
def codeL (b : Board) : Bool := (decodeL (code b)).isSome

theorem wlev_posOf (b : Board) (h : Rules.liveBoard b = true) :
    wlev (posOf b h) = decodeW (code b) := by
  have live : Rules.winner (posOf b h) = none := Rules.live_board_no_winner b h
  unfold wlev
  rw [live]
  rfl

theorem llev_posOf (b : Board) (h : Rules.liveBoard b = true) :
    llev (posOf b h) = decodeL (code b) := by
  have live : Rules.winner (posOf b h) = none := Rules.live_board_no_winner b h
  unfold llev
  rw [live]
  rfl

theorem isW_code (b : Board) (h : Rules.liveBoard b = true) : isW b = codeW b := by
  have lw := (levels 5 (posOf b h)).1
  simp only [isW, h, ↓reduceDIte]
  unfold W
  rw [lw, wlev_posOf]
  unfold codeW
  cases hv : decodeW (code b) with
  | none => rfl
  | some j => simp [le?, decodeW_le hv]

theorem isL_code (b : Board) (h : Rules.liveBoard b = true) : isL b = codeL b := by
  have ll := (levels 6 (posOf b h)).2
  simp only [isL, h, ↓reduceDIte]
  unfold L
  rw [ll, llev_posOf]
  unfold codeL
  cases hv : decodeL (code b) with
  | none => rfl
  | some j => simp [le?, decodeL_le hv]

theorem allBoards_live {b : Board} (h : b ∈ allBoards) : Rules.liveBoard b = true :=
  (List.mem_filter.mp h).2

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

private def tallyStep (acc : Nat × Nat × Nat × Nat) (b : Board) : Nat × Nat × Nat × Nat :=
  let w := codeW b
  let l := codeL b
  (acc.1 + 1,
   acc.2.1 + (if w then 1 else 0),
   acc.2.2.1 + (if l then 1 else 0),
   acc.2.2.2 + (if !w && !l then 1 else 0))

private def tallyCounts (bs : List Board) : Nat × Nat × Nat × Nat :=
  bs.foldl tallyStep (0, 0, 0, 0)

private theorem tallyCounts_fold : ∀ (bs : List Board) (a1 a2 a3 a4 : Nat),
    bs.foldl tallyStep (a1, a2, a3, a4) =
      (a1 + bs.length,
       a2 + (bs.filter codeW).length,
       a3 + (bs.filter codeL).length,
       a4 + (bs.filter fun b => !codeW b && !codeL b).length)
  | [], a1, a2, a3, a4 => by simp
  | bd :: bs, a1, a2, a3, a4 => by
    rw [List.foldl_cons, tallyStep, tallyCounts_fold]
    simp only [List.length_cons, List.filter_cons]
    cases codeW bd <;> cases codeL bd <;> simp [List.length_cons] <;> omega

private theorem tallyCounts_spec (bs : List Board) :
    tallyCounts bs =
      (bs.length, (bs.filter codeW).length, (bs.filter codeL).length,
       (bs.filter fun b => !codeW b && !codeL b).length) := by
  simpa [tallyCounts] using tallyCounts_fold bs 0 0 0 0

private theorem counts_blk_0 : tallyCounts (boardsBlk 0) = (420, 259, 82, 79) := by decide +kernel
private theorem counts_blk_1 : tallyCounts (boardsBlk 1) = (420, 238, 91, 91) := by decide +kernel
private theorem counts_blk_2 : tallyCounts (boardsBlk 2) = (420, 223, 115, 82) := by decide +kernel
private theorem counts_blk_3 : tallyCounts (boardsBlk 3) = (420, 247, 121, 52) := by decide +kernel
private theorem counts_blk_4 : tallyCounts (boardsBlk 4) = (420, 213, 56, 151) := by decide +kernel
private theorem counts_blk_5 : tallyCounts (boardsBlk 5) = (420, 227, 94, 99) := by decide +kernel
private theorem counts_blk_6 : tallyCounts (boardsBlk 6) = (420, 259, 96, 65) := by decide +kernel
private theorem counts_blk_7 : tallyCounts (boardsBlk 7) = (420, 248, 58, 114) := by decide +kernel
private theorem counts_blk_8 : tallyCounts (boardsBlk 8) = (420, 236, 104, 80) := by decide +kernel
private theorem counts_blk_9 : tallyCounts (boardsBlk 9) = (420, 255, 59, 106) := by decide +kernel
private theorem counts_blk_10 : tallyCounts (boardsBlk 10) = (420, 240, 73, 107) := by decide +kernel
private theorem counts_blk_11 : tallyCounts (boardsBlk 11) = (420, 227, 97, 96) := by decide +kernel
private theorem counts_blk_12 : tallyCounts (boardsBlk 12) = (420, 247, 72, 101) := by decide +kernel
private theorem counts_blk_13 : tallyCounts (boardsBlk 13) = (420, 268, 82, 70) := by decide +kernel
private theorem counts_blk_14 : tallyCounts (boardsBlk 14) = (420, 240, 92, 88) := by decide +kernel
private theorem counts_blk_15 : tallyCounts (boardsBlk 15) = (420, 256, 56, 108) := by decide +kernel
private theorem counts_blk_16 : tallyCounts (boardsBlk 16) = (420, 244, 98, 78) := by decide +kernel
private theorem counts_blk_17 : tallyCounts (boardsBlk 17) = (420, 236, 93, 91) := by decide +kernel
private theorem counts_blk_18 : tallyCounts (boardsBlk 18) = (420, 250, 72, 98) := by decide +kernel
private theorem counts_blk_19 : tallyCounts (boardsBlk 19) = (420, 267, 89, 64) := by decide +kernel

private theorem blk_counts (k : Nat) {n w l z : Nat} (h : tallyCounts (boardsBlk k) = (n, w, l, z)) :
    (boardsBlk k).length = n ∧ ((boardsBlk k).filter codeW).length = w ∧
    ((boardsBlk k).filter codeL).length = l ∧
    ((boardsBlk k).filter fun b => !codeW b && !codeL b).length = z := by
  rw [tallyCounts_spec] at h
  simp only [Prod.mk.injEq] at h
  exact h

theorem code_counts :
    allBoards.length = 8400 ∧ (allBoards.filter codeW).length = 4880 ∧
    (allBoards.filter codeL).length = 1700 ∧
    (allBoards.filter fun b => !codeW b && !codeL b).length = 1820 := by
  have c0 := blk_counts 0 counts_blk_0
  have c1 := blk_counts 1 counts_blk_1
  have c2 := blk_counts 2 counts_blk_2
  have c3 := blk_counts 3 counts_blk_3
  have c4 := blk_counts 4 counts_blk_4
  have c5 := blk_counts 5 counts_blk_5
  have c6 := blk_counts 6 counts_blk_6
  have c7 := blk_counts 7 counts_blk_7
  have c8 := blk_counts 8 counts_blk_8
  have c9 := blk_counts 9 counts_blk_9
  have c10 := blk_counts 10 counts_blk_10
  have c11 := blk_counts 11 counts_blk_11
  have c12 := blk_counts 12 counts_blk_12
  have c13 := blk_counts 13 counts_blk_13
  have c14 := blk_counts 14 counts_blk_14
  have c15 := blk_counts 15 counts_blk_15
  have c16 := blk_counts 16 counts_blk_16
  have c17 := blk_counts 17 counts_blk_17
  have c18 := blk_counts 18 counts_blk_18
  have c19 := blk_counts 19 counts_blk_19
  rw [allBoards_eq_append]
  simp only [List.filter_append, List.length_append,
    c0.1, c1.1, c2.1, c3.1, c4.1, c5.1, c6.1, c7.1, c8.1, c9.1,
    c10.1, c11.1, c12.1, c13.1, c14.1, c15.1, c16.1, c17.1, c18.1, c19.1,
    c0.2.1, c1.2.1, c2.2.1, c3.2.1, c4.2.1, c5.2.1, c6.2.1, c7.2.1, c8.2.1, c9.2.1,
    c10.2.1, c11.2.1, c12.2.1, c13.2.1, c14.2.1, c15.2.1, c16.2.1, c17.2.1, c18.2.1, c19.2.1,
    c0.2.2.1, c1.2.2.1, c2.2.2.1, c3.2.2.1, c4.2.2.1, c5.2.2.1, c6.2.2.1, c7.2.2.1, c8.2.2.1, c9.2.2.1,
    c10.2.2.1, c11.2.2.1, c12.2.2.1, c13.2.2.1, c14.2.2.1, c15.2.2.1, c16.2.2.1, c17.2.2.1, c18.2.2.1, c19.2.2.1,
    c0.2.2.2, c1.2.2.2, c2.2.2.2, c3.2.2.2, c4.2.2.2, c5.2.2.2, c6.2.2.2, c7.2.2.2, c8.2.2.2, c9.2.2.2,
    c10.2.2.2, c11.2.2.2, c12.2.2.2, c13.2.2.2, c14.2.2.2, c15.2.2.2, c16.2.2.2, c17.2.2.2, c18.2.2.2, c19.2.2.2]
  decide

/-- The kernel counts W 4,880, L 1,700 and Z 1,820 among the 8,400 live boards. -/
theorem counts :
    allBoards.length = 8400 ∧ (allBoards.filter isW).length = 4880 ∧
    (allBoards.filter isL).length = 1700 ∧ (allBoards.filter isZ).length = 1820 := by
  obtain ⟨n, w, l, z⟩ := code_counts
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [List.filter_congr fun b member => isW_code b (allBoards_live member)]
    exact w
  · rw [List.filter_congr fun b member => isL_code b (allBoards_live member)]
    exact l
  · rw [List.filter_congr (q := fun x => !codeW x && !codeL x) fun x member => by
      simp only [isZ, allBoards_live member, isW_code x (allBoards_live member),
        isL_code x (allBoards_live member), Bool.true_and]]
    exact z

/-! ## The list is exactly the live positions -/

theorem triples_in_colex : ∀ x ∈ XFoundation.triples, x ∈ colexTriples := by decide

theorem allBoards_cover (s : Rules.Position) (live : Rules.winner s = none) : s.val ∈ allBoards := by
  have board := Rules.live_of_no_winner s live
  have counts := board
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at counts
  have black := triples_in_colex _ (XFoundation.triple_cover s.val.black counts.1.2)
  have gray := triples_in_colex _ (XFoundation.triple_cover s.val.gray counts.2)
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s.val.black, black,
    List.mem_flatMap.mpr ⟨s.val.gray, gray, ?_⟩⟩, board⟩
  cases turn : s.val.turn with
  | first => exact List.mem_cons.mpr (Or.inl (by rcases s with ⟨⟨_, _, _⟩, _⟩; simp_all))
  | second => exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by rcases s with ⟨⟨_, _, _⟩, _⟩; simp_all)))

def chainLt : List Nat → Bool
  | x :: y :: rest => decide (x < y) && chainLt (y :: rest)
  | _ => true

theorem chainLt_head {x : Nat} {l : List Nat} (h : chainLt (x :: l) = true) : ∀ z ∈ l, x < z := by
  induction l generalizing x with
  | nil => intro z hz; cases hz
  | cons y rest ih =>
    simp only [chainLt, Bool.and_eq_true, decide_eq_true_eq] at h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 z hz)

theorem chainLt_pairwise : ∀ {l : List Nat}, chainLt l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, sorted => by
    have tail : chainLt (y :: rest) = true := by
      simp only [chainLt, Bool.and_eq_true] at sorted
      exact sorted.2
    exact List.Pairwise.cons (chainLt_head sorted) (chainLt_pairwise tail)

private theorem chainLt_append {l1 l2 : List Nat}
    (h1 : chainLt l1 = true) (h2 : chainLt l2 = true)
    (hjoin : ∀ a ∈ l1.getLast?, ∀ b ∈ l2.head?, a < b) :
    chainLt (l1 ++ l2) = true := by
  induction l1 with
  | nil => exact h2
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons y ys =>
        simp only [List.cons_append, List.nil_append, chainLt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hjoin x (by simp) y (by simp), h2⟩
    | cons y ys =>
      simp only [List.cons_append, chainLt, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2 fun a ha b hb => hjoin a (by simpa using ha) b hb⟩

private def blkSorted (k lo hi : Nat) : Bool :=
  let idxs := (boardsBlk k).map LevelCheck.index
  chainLt idxs && (idxs.head? == some lo) && (idxs.getLast? == some hi)

private theorem sorted_of_blk {k lo hi : Nat} (h : blkSorted k lo hi = true) :
    chainLt ((boardsBlk k).map LevelCheck.index) = true ∧
    ((boardsBlk k).map LevelCheck.index).head? = some lo ∧
    ((boardsBlk k).map LevelCheck.index).getLast? = some hi := by
  simp only [blkSorted, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem getLast?_append_cons {α : Type} (l1 : List α) (y : α) (ys : List α) :
    (l1 ++ y :: ys).getLast? = (y :: ys).getLast? := by
  induction l1 with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => simp [List.getLast?]
    | cons z zs => simpa [List.getLast?] using ih

private theorem sorted_join {l1 l2 : List Nat} {lo1 hi1 lo2 hi2 : Nat}
    (p1 : chainLt l1 = true ∧ l1.head? = some lo1 ∧ l1.getLast? = some hi1)
    (p2 : chainLt l2 = true ∧ l2.head? = some lo2 ∧ l2.getLast? = some hi2)
    (lt : hi1 < lo2) :
    chainLt (l1 ++ l2) = true ∧ (l1 ++ l2).head? = some lo1 ∧ (l1 ++ l2).getLast? = some hi2 := by
  refine ⟨chainLt_append p1.1 p2.1 ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [p1.2.2] at ha; rw [p2.2.1] at hb
    simp only [Option.mem_def, Option.some.injEq] at ha hb
    subst ha hb; exact lt
  · cases l1 with
    | nil => simp at p1
    | cons _ _ => simpa using p1.2.1
  · cases l2 with
    | nil => simp at p2
    | cons y ys => rw [getLast?_append_cons]; exact p2.2.2

private theorem sorted_blk_0 : blkSorted 0 38 1439 = true := by decide +kernel
private theorem sorted_blk_1 : blkSorted 1 1466 2879 = true := by decide +kernel
private theorem sorted_blk_2 : blkSorted 2 2894 4319 = true := by decide +kernel
private theorem sorted_blk_3 : blkSorted 3 4322 5759 = true := by decide +kernel
private theorem sorted_blk_4 : blkSorted 4 5770 7199 = true := by decide +kernel
private theorem sorted_blk_5 : blkSorted 5 7206 8637 = true := by decide +kernel
private theorem sorted_blk_6 : blkSorted 6 8656 10077 = true := by decide +kernel
private theorem sorted_blk_7 : blkSorted 7 10084 11517 = true := by decide +kernel
private theorem sorted_blk_8 : blkSorted 8 11520 12955 = true := by decide +kernel
private theorem sorted_blk_9 : blkSorted 9 12960 14383 = true := by decide +kernel
private theorem sorted_blk_10 : blkSorted 10 14410 15823 = true := by decide +kernel
private theorem sorted_blk_11 : blkSorted 11 15846 17261 = true := by decide +kernel
private theorem sorted_blk_12 : blkSorted 12 17284 18689 = true := by decide +kernel
private theorem sorted_blk_13 : blkSorted 13 18724 20117 = true := by decide +kernel
private theorem sorted_blk_14 : blkSorted 14 20178 21527 = true := by decide +kernel
private theorem sorted_blk_15 : blkSorted 15 21606 22967 = true := by decide +kernel
private theorem sorted_blk_16 : blkSorted 16 23042 24405 = true := by decide +kernel
private theorem sorted_blk_17 : blkSorted 17 24480 25833 = true := by decide +kernel
private theorem sorted_blk_18 : blkSorted 18 25920 27231 = true := by decide +kernel
private theorem sorted_blk_19 : blkSorted 19 27362 28629 = true := by decide +kernel

theorem index_sorted : chainLt (allBoards.map LevelCheck.index) = true := by
  rw [allBoards_eq_append]
  simp only [List.map_append]
  have s := sorted_of_blk sorted_blk_0
  have s := sorted_join s (sorted_of_blk sorted_blk_1) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_2) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_3) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_4) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_5) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_6) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_7) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_8) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_9) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_10) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_11) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_12) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_13) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_14) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_15) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_16) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_17) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_18) (by omega)
  have s := sorted_join s (sorted_of_blk sorted_blk_19) (by omega)
  exact s.1

/-- No board is listed twice. -/
theorem allBoards_nodup : allBoards.Nodup := by
  have sorted := List.pairwise_map.mp (chainLt_pairwise index_sorted)
  exact sorted.imp fun lt eq => by rw [eq] at lt; exact Nat.lt_irrefl _ lt

end Abalone.StrongSolution
