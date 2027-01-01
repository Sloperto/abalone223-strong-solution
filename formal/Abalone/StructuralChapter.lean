import Abalone.StructuralChapterFamilies

/-!
# The DB-G chapter: its costs are win budgets, and its route closes at 12

`proofs/STRUCTURAL_DISTANCE_BOUND.md` bounds every structural win by 12 plies through
the costs b, q and the Q-entry cost and through a few exceptional orbits. This file
proves that each cost is a real budget (`base_won`, `q_won`, `entry_won`), lifts the
one-step table check from representatives to all positions (`step_all`), ties the table
to the definitions (`baseLe_iff`, `concession_iff`, `qLe_iff`, `entryLe_iff`) and proves
the chapter's budget for every structural win and loss (`chapter_won`). No distance
certificate and no machine-found claim list is used; who wins comes from the level table.
-/

namespace Abalone.StructuralChapter
open AbstractGame Abalone Abalone.Cell10 Abalone.BoardImages Abalone.StructuralWin
  Abalone.StrongSolution Abalone.LevelCheck Abalone.CenterWin

abbrev Won (p : Player) (s : Rules.Position) (n : Nat) : Prop :=
  ∃ σ : Strategy Rules.game p, WinWithin σ s n

theorem won_up {p : Player} {s : Rules.Position} {n m : Nat} (h : Won p s n) (le : n ≤ m) : Won p s m :=
  exists_winWithin_weaken h le

/-! ## Every cost is a real budget -/

theorem table_black (b : Board) : CenterWin.table b = tableOf b.black := rfl

/-- The side to move with an ejection or both centers wins within `kappa`. -/
theorem own_won (s : Rules.Position) (live : Rules.winner s = none) (h : c0 s.val = true) :
    Won s.val.turn s (kappa s.val) := by
  by_cases imm : RMemory.immediate s.val = true
  · have win := ImmediateWin.immediate_winWithin_one s live imm
    exact ⟨_, by simpa [kappa, imm] using win⟩
  · have owns : RMemory.bothCenters (RMemory.own s.val) = true := by
      simpa [c0, imm] using h
    have cost : kappa s.val = tableOf (RMemory.own s.val) := by simp [kappa, imm, owns]
    rw [cost]
    cases turn : s.val.turn with
    | first =>
      have owned : RMemory.bothCenters s.val.black = true := by
        simpa [RMemory.own, turn] using owns
      obtain ⟨⟨σ, win⟩, le⟩ := black_owner_to_move s live turn owned
      have same : tableOf (RMemory.own s.val) = CenterWin.table s.val := by
        simp [RMemory.own, turn]; rfl
      exact won_up ⟨σ, win⟩ (by omega)
    | second =>
      apply transfer_second
      have owned : RMemory.bothCenters s.val.gray = true := by
        simpa [RMemory.own, turn] using owns
      have live' := ImmediateWin.swap_live s live
      have turn' : (ColorSwap.swap s).val.turn = .first := by
        change s.val.turn.other = .first
        rw [turn]
        rfl
      obtain ⟨⟨σ, win⟩, le⟩ := black_owner_to_move (ColorSwap.swap s) live' turn' owned
      have same : tableOf (RMemory.own s.val) = CenterWin.table (ColorSwap.swap s).val := by
        simp only [RMemory.own, turn]
        rfl
      exact won_up ⟨σ, win⟩ (by omega)

/-- Both centers of the side that moved, no ejection: it wins within `tableOf + 1`. -/
theorem wait_won (s : Rules.Position) (live : Rules.winner s = none) (safe : safeArrival s.val = true) :
    Won s.val.turn.other s (tableOf (RMemory.other s.val) + 1) := by
  simp only [safeArrival, Bool.and_eq_true, Bool.not_eq_true'] at safe
  obtain ⟨owns, quiet⟩ := safe
  cases turn : s.val.turn with
  | first =>
    have owned : RMemory.bothCenters s.val.gray = true := by
      simpa [RMemory.other, turn] using owns
    apply transfer_second
    have live' := ImmediateWin.swap_live s live
    have turn' : (ColorSwap.swap s).val.turn = .second := by
      change s.val.turn.other = .second
      rw [turn]
      rfl
    have quiet' : RMemory.immediate (ColorSwap.swap s).val = false := by
      rw [ImmediateWin.immediate_swap s live, quiet]
    obtain ⟨⟨σ, win⟩, le⟩ := black_owner_waiting (ColorSwap.swap s) live' turn' owned quiet'
    have same : tableOf (RMemory.other s.val) = CenterWin.table (ColorSwap.swap s).val := by
      simp only [RMemory.other, turn]
      rfl
    exact won_up ⟨σ, win⟩ (by omega)
  | second =>
    have owned : RMemory.bothCenters s.val.black = true := by
      simpa [RMemory.other, turn] using owns
    obtain ⟨⟨σ, win⟩, le⟩ := black_owner_waiting s live turn owned quiet
    have same : tableOf (RMemory.other s.val) = CenterWin.table s.val := by
      simp [RMemory.other, turn]; rfl
    exact won_up ⟨σ, win⟩ (by omega)

/-- `baseLe` is a budget, given that no board has both centers on both sides. -/
theorem kappa_safe {t : Rules.Position} (safe : safeArrival t.val = true)
    (two : RMemory.bothCenters (RMemory.own t.val) = false) :
    kappa t.val = tableOf (RMemory.other t.val) + 1 := by
  simp only [safeArrival, Bool.and_eq_true, Bool.not_eq_true'] at safe
  simp [kappa, safe.1, safe.2, two]

theorem turn_of_move {s t : Rules.Position} (legal : Rules.game.Move s t) :
    t.val.turn.other = s.val.turn := by
  rw [move_turn s t legal, Player.other_other]

/-! ## From representatives to all positions -/

theorem rep_live (b : Board) (live : Rules.liveBoard b = true) : repCheck b = true := by
  have counts := live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at counts
  have black := XFoundation.triple_cover b.black counts.1.2
  exact List.all_eq_true.mp (rep_family b.black black) b (member_candidates b live)

theorem word_img (b : Board) (live : Rules.liveBoard b = true) (f : Frame4) (c : Bool) :
    word (img f c b) = word b :=
  invariant_of_orbits word (fun r rlive canon => by
    have check := rep_live r rlive
    simp only [repCheck, rlive, canon, Bool.not_true, Bool.false_or, Bool.and_eq_true] at check
    exact check.1) b live f c

theorem word_pos (f : Frame4) {t : Rules.Position} (live : Rules.winner t = none) :
    word (BoardSymmetry.pos f t).val = word t.val := by
  simpa [img] using word_img t.val (Rules.live_of_no_winner t live) f false

theorem word_swap {t : Rules.Position} (live : Rules.winner t = none) :
    word (ColorSwap.swap t).val = word t.val := by
  simpa [img] using word_img t.val (Rules.live_of_no_winner t live) .I true

theorem wp_pos (f : Frame4) (t : Rules.Position) : wp (BoardSymmetry.pos f t) = wp t := by
  unfold wp
  rw [winner_pos]
  by_cases live : Rules.winner t = none
  · have same := word_pos f live
    simp only [live, beq_self_eq_true, ↓reduceIte]
    exact same
  · simp [live]

theorem wp_swap (t : Rules.Position) : wp (ColorSwap.swap t) = wp t := by
  unfold wp
  by_cases live : Rules.winner t = none
  · have live' := (winner_swap_none t).mpr live
    have same := word_swap live
    simp only [live, live', beq_self_eq_true, ↓reduceIte]
    exact same
  · have live' : ¬ Rules.winner (ColorSwap.swap t) = none := fun h => live ((winner_swap_none t).mp h)
    simp [live, live']

theorem step_pos (f : Frame4) (s : Rules.Position) (live : Rules.winner s = none) :
    step (BoardSymmetry.pos f s) = step s := by
  simp only [step, stepB, stepQ, stepE, stepU, stepEnter, winRule, lossRule, word_pos f live,
    any_pos f live, all_pos f live, wp_pos]

theorem step_swap (s : Rules.Position) (live : Rules.winner s = none) :
    step (ColorSwap.swap s) = step s := by
  simp only [step, stepB, stepQ, stepE, stepU, stepEnter, winRule, lossRule, word_swap live,
    any_swap live, all_swap live, wp_swap]

theorem step_canonical (r : Rules.Position) (live : Rules.winner r = none)
    (canon : canonical8 r.val = true) : step r = true := by
  have board := Rules.live_of_no_winner r live
  have check := rep_live r.val board
  simp only [repCheck, board, canon, Bool.not_true, Bool.false_or, Bool.and_eq_true] at check
  have cb := check.2
  unfold checkBoard at cb
  split at cb
  next => exact cb
  next h => exact absurd board h

/-- The one-step check on every live position. -/
theorem step_all (s : Rules.Position) (live : Rules.winner s = none) : step s = true := by
  obtain ⟨f, canon | canon⟩ := exists_canonical8 s.val
  · have live' : Rules.winner (BoardSymmetry.pos f s) = none := (winner_pos f s).trans live
    have checked := step_canonical (BoardSymmetry.pos f s) live' canon
    rwa [step_pos f s live] at checked
  · have liveS : Rules.winner (ColorSwap.swap s) = none := (winner_swap_none s).mpr live
    have live' : Rules.winner (BoardSymmetry.pos f (ColorSwap.swap s)) = none :=
      (winner_pos f _).trans liveS
    have checked := step_canonical (BoardSymmetry.pos f (ColorSwap.swap s)) live' canon
    rwa [step_pos f _ liveS, step_swap s live] at checked

/-! ## The board scan: the table agrees with the definitions at every live board -/

def noTwo (b : Board) : Bool := !(RMemory.bothCenters b.black && RMemory.bothCenters b.gray)

def scanBoard (b : Board) : Bool :=
  fK (word b) == kappa b && isC0 (word b) == c0 b && isSafe (word b) == safeArrival b &&
    isWin (word b) == codeW b && isLoss (word b) == codeL b && noTwo b &&
    (!isC0 (word b) || fK (word b) != 0) &&
    (fTag (word b) != tagDeepB || (fU (word b) == 12 && le? (decodeW (code b)) 4))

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

section
set_option maxRecDepth 100000
private theorem scan_blk_0 : (boardsBlk 0).all scanBoard = true := by decide +kernel
private theorem scan_blk_1 : (boardsBlk 1).all scanBoard = true := by decide +kernel
private theorem scan_blk_2 : (boardsBlk 2).all scanBoard = true := by decide +kernel
private theorem scan_blk_3 : (boardsBlk 3).all scanBoard = true := by decide +kernel
private theorem scan_blk_4 : (boardsBlk 4).all scanBoard = true := by decide +kernel
private theorem scan_blk_5 : (boardsBlk 5).all scanBoard = true := by decide +kernel
private theorem scan_blk_6 : (boardsBlk 6).all scanBoard = true := by decide +kernel
private theorem scan_blk_7 : (boardsBlk 7).all scanBoard = true := by decide +kernel
private theorem scan_blk_8 : (boardsBlk 8).all scanBoard = true := by decide +kernel
private theorem scan_blk_9 : (boardsBlk 9).all scanBoard = true := by decide +kernel
private theorem scan_blk_10 : (boardsBlk 10).all scanBoard = true := by decide +kernel
private theorem scan_blk_11 : (boardsBlk 11).all scanBoard = true := by decide +kernel
private theorem scan_blk_12 : (boardsBlk 12).all scanBoard = true := by decide +kernel
private theorem scan_blk_13 : (boardsBlk 13).all scanBoard = true := by decide +kernel
private theorem scan_blk_14 : (boardsBlk 14).all scanBoard = true := by decide +kernel
private theorem scan_blk_15 : (boardsBlk 15).all scanBoard = true := by decide +kernel
private theorem scan_blk_16 : (boardsBlk 16).all scanBoard = true := by decide +kernel
private theorem scan_blk_17 : (boardsBlk 17).all scanBoard = true := by decide +kernel
private theorem scan_blk_18 : (boardsBlk 18).all scanBoard = true := by decide +kernel
private theorem scan_blk_19 : (boardsBlk 19).all scanBoard = true := by decide +kernel
end

theorem scan_ok : allBoards.all scanBoard = true := by
  rw [allBoards_eq_append]
  simp only [List.all_append,
    scan_blk_0, scan_blk_1, scan_blk_2, scan_blk_3, scan_blk_4,
    scan_blk_5, scan_blk_6, scan_blk_7, scan_blk_8, scan_blk_9,
    scan_blk_10, scan_blk_11, scan_blk_12, scan_blk_13, scan_blk_14,
    scan_blk_15, scan_blk_16, scan_blk_17, scan_blk_18, scan_blk_19, Bool.and_self]

theorem scan_at (s : Rules.Position) (live : Rules.winner s = none) : scanBoard s.val = true :=
  List.all_eq_true.mp scan_ok s.val (allBoards_cover s live)

theorem scan_kappa (s : Rules.Position) (live : Rules.winner s = none) : fK (word s.val) = kappa s.val := by
  have h := scan_at s live
  simp only [scanBoard, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1

theorem scan_c0 (s : Rules.Position) (live : Rules.winner s = none) : isC0 (word s.val) = c0 s.val := by
  have h := scan_at s live
  simp only [scanBoard, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.2

theorem scan_safe (s : Rules.Position) (live : Rules.winner s = none) : isSafe (word s.val) = safeArrival s.val := by
  have h := scan_at s live
  simp only [scanBoard, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.2

theorem scan_win (s : Rules.Position) (live : Rules.winner s = none) : isWin (word s.val) = codeW s.val := by
  have h := scan_at s live
  simp only [scanBoard, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

theorem scan_loss (s : Rules.Position) (live : Rules.winner s = none) : isLoss (word s.val) = codeL s.val := by
  have h := scan_at s live
  simp only [scanBoard, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

theorem scan_noTwo (s : Rules.Position) (live : Rules.winner s = none) : noTwo s.val = true := by
  have h := scan_at s live
  simp only [scanBoard, Bool.and_eq_true] at h
  exact h.1.1.2

theorem scan_c0_kappa (s : Rules.Position) (live : Rules.winner s = none) (h : isC0 (word s.val) = true) :
    fK (word s.val) ≠ 0 := by
  have ok := scan_at s live
  simp only [scanBoard, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at ok
  rcases ok.1.2 with no | yes
  · simp [h] at no
  · exact yes

theorem scan_deep (s : Rules.Position) (live : Rules.winner s = none) (h : fTag (word s.val) = tagDeepB) :
    fU (word s.val) = 12 ∧ wle 4 s = true := by
  have ok := scan_at s live
  simp only [scanBoard, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at ok
  rcases ok.2 with no | ⟨twelve, lev⟩
  · exact absurd h no
  · refine ⟨twelve, ?_⟩
    rw [(levels 4 s).1]
    simpa [wlev, live] using lev

/-! ## Reading the table at a successor -/

theorem fields_zero : fK 0 = 0 ∧ fB 0 = 0 ∧ fQ 0 = 0 ∧ fE 0 = 0 ∧ fU 0 = 0 ∧ fTag 0 = 0 ∧
    isSafe 0 = false ∧ isWin 0 = false ∧ isLoss 0 = false ∧ isC0 0 = false := by decide

theorem wp_live {t : Rules.Position} (live : Rules.winner t = none) : wp t = word t.val := by
  simp [wp, live]

theorem wp_ended {t : Rules.Position} (ended : ¬ Rules.winner t = none) : wp t = 0 := by
  simp [wp, ended]

theorem live_of_fB {t : Rules.Position} (h : fB (wp t) ≠ 0) : Rules.winner t = none :=
  Classical.byContradiction fun e => h (by rw [wp_ended e]; exact fields_zero.2.1)

theorem live_of_fQ {t : Rules.Position} (h : fQ (wp t) ≠ 0) : Rules.winner t = none :=
  Classical.byContradiction fun e => h (by rw [wp_ended e]; exact fields_zero.2.2.1)

theorem live_of_safe {t : Rules.Position} (h : isSafe (wp t) = true) : Rules.winner t = none :=
  Classical.byContradiction fun e => by
    rw [wp_ended e, fields_zero.2.2.2.2.2.2.1] at h
    cases h

theorem live_of_win {t : Rules.Position} (h : isWin (wp t) = true) : Rules.winner t = none :=
  Classical.byContradiction fun e => by
    rw [wp_ended e, fields_zero.2.2.2.2.2.2.2.1] at h
    cases h

theorem live_of_loss {t : Rules.Position} (h : isLoss (wp t) = true) : Rules.winner t = none :=
  Classical.byContradiction fun e => by
    rw [wp_ended e, fields_zero.2.2.2.2.2.2.2.2.1] at h
    cases h

theorem safe_wp (t : Rules.Position) : isSafe (wp t) = safeEntry t := by
  by_cases live : Rules.winner t = none
  · rw [wp_live live, scan_safe t live]
    simp [safeEntry, live]
  · rw [wp_ended live, fields_zero.2.2.2.2.2.2.1]
    simp [safeEntry, live]

theorem step_parts (s : Rules.Position) (live : Rules.winner s = none) :
    stepB (word s.val) (Rules.successors s) = true ∧ stepQ (word s.val) (Rules.successors s) = true ∧
      stepE (word s.val) (Rules.successors s) = true ∧ stepU (word s.val) (Rules.successors s) = true ∧
      stepEnter (word s.val) (Rules.successors s) = true := by
  have h := step_all s live
  simp only [step, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## The table gives exactly the definitions -/

theorem baseLe_iff (n : Nat) (s : Rules.Position) (live : Rules.winner s = none) :
    baseLe n s = true ↔ fB (word s.val) ≠ 0 ∧ fB (word s.val) ≤ n := by
  have st := (step_parts s live).1
  unfold stepB at st
  unfold baseLe
  rw [scan_c0 s live] at st
  by_cases h : c0 s.val = true
  · have k := scan_c0_kappa s live (by rw [scan_c0 s live]; exact h)
    simp only [h, ↓reduceIte, beq_iff_eq] at st
    simp only [h, ↓reduceIte, decide_eq_true_eq]
    rw [st, scan_kappa s live]
    rw [scan_kappa s live] at k
    exact ⟨fun le => ⟨k, le⟩, fun p => p.2⟩
  · have h0 : c0 s.val = false := by simpa using h
    simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      bne_iff_ne, decide_eq_true_eq, beq_iff_eq, List.any_eq_true] at st ⊢
    obtain ⟨every, some⟩ := st
    constructor
    · rintro ⟨t, mem, safe, le⟩
      have safeT : isSafe (wp t) = true := by rw [safe_wp]; exact safe
      have tlive := live_of_safe safeT
      rcases every t mem with no | ⟨ne, bound⟩
      · rw [no] at safeT
        cases safeT
      · rw [wp_live tlive, scan_kappa t tlive] at bound
        exact ⟨ne, by omega⟩
    · rintro ⟨ne, le⟩
      rcases some with zero | ⟨t, mem, safe, eq⟩
      · exact absurd zero ne
      · have tlive := live_of_safe safe
        rw [wp_live tlive, scan_kappa t tlive] at eq
        exact ⟨t, mem, by rw [← safe_wp]; exact safe, by omega⟩

theorem base_nonzero (t : Rules.Position) :
    (Rules.winner t == none && (c0 t.val || (Rules.successors t).any safeEntry)) = (fB (wp t) != 0) := by
  by_cases live : Rules.winner t = none
  · rw [wp_live live]
    simp only [live, beq_self_eq_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, bne_iff_ne]
    have st := (step_parts t live).1
    unfold stepB at st
    rw [scan_c0 t live] at st
    by_cases c : c0 t.val = true
    · simp only [c, ↓reduceIte, beq_iff_eq] at st
      rw [st]
      exact ⟨fun _ => scan_c0_kappa t live (by rw [scan_c0 t live]; exact c), fun _ => Or.inl c⟩
    · have c0f : c0 t.val = false := by simpa using c
      simp only [c0f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', bne_iff_ne, beq_iff_eq, List.any_eq_true] at st
      constructor
      · rintro (h | h)
        · exact absurd h c
        · obtain ⟨u, mem, safe⟩ := List.any_eq_true.mp h
          rcases st.1 u mem with no | ⟨ne, _⟩
          · rw [safe_wp, safe] at no
            cases no
          · exact ne
      · intro ne
        rcases st.2 with zero | ⟨u, mem, safe, _⟩
        · exact absurd zero ne
        · exact Or.inr (List.any_eq_true.mpr ⟨u, mem, by rw [← safe_wp]; exact safe⟩)
  · rw [wp_ended live]
    have zero : fB 0 = 0 := fields_zero.2.1
    simp [live, zero]

theorem concession_iff (s : Rules.Position) (live : Rules.winner s = none) :
    concession s = true ↔ fQ (word s.val) ≠ 0 := by
  have st := (step_parts s live).2.1
  unfold stepQ at st
  rw [scan_c0 s live] at st
  have same : concession s = (!c0 s.val && (Rules.successors s).all fun t => fB (wp t) != 0) := by
    unfold concession
    simp only [base_nonzero]
  rw [same]
  by_cases cond : (!c0 s.val && (Rules.successors s).all fun t => fB (wp t) != 0) = true
  · simp only [cond, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, true_iff] at st ⊢
    exact st.1.1
  · have off : (!c0 s.val && (Rules.successors s).all fun t => fB (wp t) != 0) = false := by
      simpa using cond
    simp only [off, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, false_iff] at st ⊢
    simpa using st

theorem qLe_iff (n : Nat) (s : Rules.Position) (live : Rules.winner s = none) :
    qLe n s = true ↔ fQ (word s.val) ≠ 0 ∧ fQ (word s.val) ≤ n := by
  cases n with
  | zero =>
    simp only [qLe, Bool.false_eq_true, false_iff]
    omega
  | succ n =>
    simp only [qLe, Bool.and_eq_true, List.all_eq_true, concession_iff s live]
    have st := (step_parts s live).2.1
    unfold stepQ at st
    have cond (ne : fQ (word s.val) ≠ 0) :
        (!isC0 (word s.val) && (Rules.successors s).all fun t => fB (wp t) != 0) = true := by
      apply Classical.byContradiction
      intro off
      simp only [off, ↓reduceIte, beq_iff_eq] at st
      exact ne st
    constructor
    · rintro ⟨ne, every⟩
      have on := cond ne
      simp only [on, ↓reduceIte, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at st
      obtain ⟨t, mem, eq⟩ := st.2
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at on
      have tlive := live_of_fB (on.2 t mem)
      have tb := (baseLe_iff n t tlive).mp (every t mem)
      rw [wp_live tlive] at eq
      exact ⟨ne, by omega⟩
    · rintro ⟨ne, le⟩
      have on := cond ne
      simp only [on, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at st
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at on
      refine ⟨ne, fun t mem => ?_⟩
      have tb := on.2 t mem
      have tlive := live_of_fB tb
      have bound := st.1.2 t mem
      rw [wp_live tlive] at tb bound
      exact (baseLe_iff n t tlive).mpr ⟨tb, by omega⟩

theorem entryLe_iff (n : Nat) (s : Rules.Position) (live : Rules.winner s = none) :
    entryLe n s = true ↔ fE (word s.val) ≠ 0 ∧ fE (word s.val) ≤ n := by
  have st := (step_parts s live).2.2.1
  unfold stepE at st
  cases n with
  | zero =>
    simp only [entryLe, Bool.false_eq_true, false_iff]
    omega
  | succ n =>
    simp only [entryLe, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨t, mem, tlive, tq⟩
      have q := (qLe_iff n t tlive).mp tq
      have some : (Rules.successors s).any (fun t => fQ (wp t) != 0) = true :=
        List.any_eq_true.mpr ⟨t, mem, by simpa [wp_live tlive] using q.1⟩
      simp only [some, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq] at st
      refine ⟨st.1.1, ?_⟩
      rcases st.1.2 t mem with zero | bound
      · rw [wp_live tlive] at zero
        exact absurd zero q.1
      · rw [wp_live tlive] at bound
        omega
    · rintro ⟨ne, le⟩
      have some : (Rules.successors s).any (fun t => fQ (wp t) != 0) = true := by
        apply Classical.byContradiction
        intro off
        simp only [off, ↓reduceIte, beq_iff_eq] at st
        exact ne (by simpa using st)
      simp only [some, ↓reduceIte, Bool.and_eq_true, List.any_eq_true, bne_iff_ne, beq_iff_eq] at st
      obtain ⟨t, mem, tq, eq⟩ := st.2
      have tlive := live_of_fQ tq
      rw [wp_live tlive] at tq eq
      exact ⟨t, mem, tlive, (qLe_iff n t tlive).mpr ⟨tq, by omega⟩⟩

/-! ## Every cost is a budget -/

theorem kappa_of_safe (t : Rules.Position) (live : Rules.winner t = none) (safe : safeArrival t.val = true) :
    kappa t.val = tableOf (RMemory.other t.val) + 1 := by
  apply kappa_safe safe
  have two := scan_noTwo t live
  simp only [safeArrival, Bool.and_eq_true] at safe
  have owns := safe.1
  simp only [noTwo, Bool.not_eq_true', Bool.and_eq_false_iff] at two
  cases turn : t.val.turn with
  | first =>
    simp only [RMemory.other, turn] at owns
    simp only [RMemory.own, turn]
    rcases two with no | no
    · exact no
    · rw [no] at owns
      cases owns
  | second =>
    simp only [RMemory.other, turn] at owns
    simp only [RMemory.own, turn]
    rcases two with no | no
    · rw [no] at owns
      cases owns
    · exact no

theorem base_won (n : Nat) (s : Rules.Position) (live : Rules.winner s = none) (h : baseLe n s = true) :
    Won s.val.turn s n := by
  unfold baseLe at h
  by_cases c : c0 s.val = true
  · simp only [c, ↓reduceIte, decide_eq_true_eq] at h
    exact won_up (own_won s live c) h
  · have c0f : c0 s.val = false := by simpa using c
    simp only [c0f, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨t, mem, entry, le⟩ := h
    simp only [safeEntry, Bool.and_eq_true, beq_iff_eq] at entry
    have legal : Rules.game.Move s t := ⟨live, mem⟩
    have win := wait_won t entry.1 entry.2
    rw [turn_of_move legal] at win
    rw [kappa_of_safe t entry.1 entry.2] at le
    exact won_up (move_winWithin rfl legal win) le

theorem q_won (n : Nat) (s : Rules.Position) (live : Rules.winner s = none) (h : qLe n s = true) :
    Won s.val.turn.other s n := by
  cases n with
  | zero => simp [qLe] at h
  | succ n =>
    simp only [qLe, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨conc, every⟩ := h
    refine all_moves_winWithin live (fun e => Player.other_ne _ e.symm) fun t legal => ?_
    have tlive : Rules.winner t = none := by
      unfold concession at conc
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at conc
      exact (conc.2 t legal.2).1
    have win := base_won n t tlive (every t legal.2)
    rwa [move_turn s t legal] at win

theorem entry_won (n : Nat) (s : Rules.Position) (live : Rules.winner s = none) (h : entryLe n s = true) :
    Won s.val.turn s n := by
  cases n with
  | zero => simp [entryLe] at h
  | succ n =>
    simp only [entryLe, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨t, mem, tlive, tq⟩ := h
    have legal : Rules.game.Move s t := ⟨live, mem⟩
    have win := q_won n t tlive tq
    rw [turn_of_move legal] at win
    exact move_winWithin rfl legal win

/-! ## The chapter's budget of every structural win and loss -/

/-- By induction on the budget: each rule reaches positions with a smaller budget. -/
theorem budget_won : ∀ (n : Nat) (s : Rules.Position), Rules.winner s = none → fU (word s.val) < n →
    (isWin (word s.val) = true → Won s.val.turn s (fU (word s.val))) ∧
    (isLoss (word s.val) = true → Won s.val.turn.other s (fU (word s.val))) := by
  intro n
  induction n with
  | zero => exact fun _ _ lt => absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    intro s live lt
    have st := (step_parts s live).2.2.2.1
    simp only [stepU, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at st
    constructor
    · intro win
      rcases st.1 with no | ⟨_, rule⟩
      · rw [no] at win
        cases win
      · simp only [winRule, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
          List.any_eq_true] at rule
        rcases rule with ((⟨ne, eq⟩ | ⟨ne, eq⟩) | deep) | ⟨t, mem, loss, eq⟩
        · exact base_won _ s live ((baseLe_iff _ s live).mpr ⟨ne, by omega⟩)
        · exact entry_won _ s live ((entryLe_iff _ s live).mpr ⟨ne, by omega⟩)
        · obtain ⟨twelve, lev⟩ := scan_deep s live deep
          rw [twelve]
          exact won_up ((sound 4).1 s.val.turn s rfl lev) (by decide)
        · have tlive := live_of_loss loss
          rw [wp_live tlive] at loss eq
          have legal : Rules.game.Move s t := ⟨live, mem⟩
          have win := (ih t tlive (by omega)).2 loss
          rw [turn_of_move legal] at win
          rw [← eq]
          exact move_winWithin rfl legal win
    · intro loss
      rcases st.2 with no | ⟨ne, rule⟩
      · rw [no] at loss
        cases loss
      · simp only [lossRule, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
          Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at rule
        rcases rule with (⟨nq, eq⟩ | ⟨⟨nc, nk⟩, eq⟩) | every
        · exact q_won _ s live ((qLe_iff _ s live).mpr ⟨nq, by omega⟩)
        · rw [scan_c0 s live] at nc
          rw [scan_kappa s live] at nk eq
          have imm : RMemory.immediate s.val = false := by
            simp only [c0, Bool.or_eq_false_iff] at nc
            exact nc.1
          have own : RMemory.bothCenters (RMemory.own s.val) = false := by
            simp only [c0, Bool.or_eq_false_iff] at nc
            exact nc.2
          have other : RMemory.bothCenters (RMemory.other s.val) = true := by
            apply Classical.byContradiction
            intro off
            apply nk
            simp [kappa, imm, own, off]
          have safe : safeArrival s.val = true := by simp [safeArrival, imm, other]
          rw [eq, kappa_of_safe s live safe]
          exact wait_won s live safe
        · obtain ⟨k, hk⟩ : ∃ k, fU (word s.val) = k + 1 := ⟨fU (word s.val) - 1, by omega⟩
          rw [hk]
          refine all_moves_winWithin live (fun e => Player.other_ne _ e.symm) fun t legal => ?_
          obtain ⟨tw, le⟩ := every t legal.2
          have tlive := live_of_win tw
          rw [wp_live tlive] at tw le
          have win := (ih t tlive (by omega)).1 tw
          rw [move_turn s t legal] at win
          exact won_up win (by omega)

theorem codeW_iff (s : Rules.Position) (live : Rules.winner s = none) : W s = codeW s.val := by
  have h : Rules.liveBoard s.val = true := Rules.live_of_no_winner s live
  have e := isW_code s.val h
  simpa [isW, h, posOf] using e

theorem codeL_iff (s : Rules.Position) (live : Rules.winner s = none) : L s = codeL s.val := by
  have h : Rules.liveBoard s.val = true := Rules.live_of_no_winner s live
  have e := isL_code s.val h
  simpa [isL, h, posOf] using e

/-- The chapter's budget for a win. -/
theorem win_budget (s : Rules.Position) (live : Rules.winner s = none) (w : W s = true) :
    Won s.val.turn s (fU (word s.val)) :=
  (budget_won _ s live (Nat.lt_succ_self _)).1 (by rw [scan_win s live, ← codeW_iff s live]; exact w)

/-- The chapter's budget for a loss. -/
theorem loss_budget (s : Rules.Position) (live : Rules.winner s = none) (l : L s = true) :
    Won s.val.turn.other s (fU (word s.val)) :=
  (budget_won _ s live (Nat.lt_succ_self _)).2 (by rw [scan_loss s live, ← codeL_iff s live]; exact l)

/-! ## The named positions and the chapter's classes -/

def board (black gray : List Cell10) (turn : Player) : Board := ⟨CellSet.ofList black, CellSet.ofList gray, turn⟩

/-- The board and its seven images under the four board symmetries and the color swap. -/
def orbit (r : Board) : List Board := r :: imgs r

def orbits (rs : List Board) : List Board := rs.flatMap orbit

def qStar : Board := board [a,f,g] [c,e,j] .second
def xStar : Board := board [d,e,g] [a,f,h] .first
def deepWinsB : List Board := [board [a,d,e] [b,c,j] .first, board [b,e,h] [c,i,j] .first]
def deepWinS : Board := board [a,e,i] [c,f,j] .first
def deepLosses : List Board :=
  [board [a,e,h] [c,f,j] .first, board [a,c,e] [f,g,j] .first, board [a,f,h] [d,e,g] .first]
def longLosses : List Board := [board [a,b,h] [d,e,g] .first, board [a,c,h] [d,e,g] .first]

def noCenter (x : CellSet) : Bool := !x.has e && !x.has f

/-- A: someone holds both centers. -/
def kindA (x : Board) : Bool := RMemory.bothCenters x.black || RMemory.bothCenters x.gray
/-- B: the side to move holds one center, the other side none. -/
def kindB (x : Board) : Bool := RMemory.oneCenter (RMemory.own x) && noCenter (RMemory.other x)
/-- S: each side holds one center. -/
def kindS (x : Board) : Bool := RMemory.oneCenter x.black && RMemory.oneCenter x.gray
/-- N: the side to move holds no center, the other side one. -/
def kindN (x : Board) : Bool := noCenter (RMemory.own x) && RMemory.oneCenter (RMemory.other x)
/-- E: both centers are empty. -/
def kindE (x : Board) : Bool := noCenter x.black && noCenter x.gray

/-- Up to a board symmetry the side to move has `adf`, `afg` or `deg`; on `afg` the other side has `bc`. -/
def slowShape (x : Board) : Bool :=
  (Frame4.all.any fun fr =>
    let t := transform fr x
    RMemory.own t == CellSet.ofList [a,d,f] || RMemory.own t == CellSet.ofList [a,f,g] ||
      RMemory.own t == CellSet.ofList [d,e,g]) &&
  (Frame4.all.all fun fr =>
    let t := transform fr x
    RMemory.own t != CellSet.ofList [a,f,g] || ((RMemory.other t).has b && (RMemory.other t).has c))

/-- The named orbits, each direction. -/
def cTagQ (x : Board) : Bool := fTag (word x) != tagQStar || (orbit qStar).contains x
def cTagX (x : Board) : Bool := fTag (word x) != tagXStar || (orbit xStar).contains x
def cTagDB (x : Board) : Bool := fTag (word x) != tagDeepB || (orbits deepWinsB).contains x
def cTagDW (x : Board) : Bool := fTag (word x) != tagDeepW || (orbit deepWinS).contains x
def cTagDL (x : Board) : Bool := fTag (word x) != tagDeepL || (orbits deepLosses).contains x
def cTagT (x : Board) : Bool := fTag (word x) != tagLongN || (orbits longLosses).contains x

theorem tagged_named :
    ((orbit qStar).all fun x => fTag (word x) == tagQStar) = true ∧
    ((orbit xStar).all fun x => fTag (word x) == tagXStar) = true ∧
    ((orbits deepWinsB).all fun x => fTag (word x) == tagDeepB) = true ∧
    ((orbit deepWinS).all fun x => fTag (word x) == tagDeepW) = true ∧
    ((orbits deepLosses).all fun x => fTag (word x) == tagDeepL) = true ∧
    ((orbits longLosses).all fun x => fTag (word x) == tagLongN) = true := by decide +kernel

/-- b is odd and at most 9; q at most 10; the Q-entry cost at most 11. -/
def cCosts (x : Board) : Bool :=
  fB (word x) % 2 == (if fB (word x) == 0 then 0 else 1) && decide (fB (word x) ≤ 9) &&
    decide (fQ (word x) ≤ 10) && decide (fE (word x) ≤ 11)

/-- The slow C1 lemma: one center, not C0, b above 7. -/
def cSlow (x : Board) : Bool :=
  !(RMemory.oneCenter (RMemory.own x) && !isC0 (word x) && decide (7 < fB (word x))) ||
    (noCenter (RMemory.other x) && slowShape x)

/-- Q8: among S concessions, q above 8 exactly on the orbit of Q*. -/
def cQ8 (x : Board) : Bool :=
  !(kindS x && fQ (word x) != 0) || (decide (8 < fQ (word x)) == (fTag (word x) == tagQStar))

/-- W9: among S Q entries without C0 or C1, the entry above 9 exactly on the orbit of X*. -/
def cW9 (x : Board) : Bool :=
  !(kindS x && fB (word x) == 0 && fE (word x) != 0) ||
    (decide (9 < fE (word x)) == (fTag (word x) == tagXStar))

def cAWin (x : Board) : Bool := !(kindA x && isWin (word x)) || decide (fU (word x) ≤ 7)
def cALoss (x : Board) : Bool := !(kindA x && isLoss (word x)) || decide (fU (word x) ≤ 8)
def cBLoss (x : Board) : Bool := !(kindB x && isLoss (word x)) || decide (fU (word x) ≤ 8)
/-- An ordinary B or S win is within 9. -/
def cOrdinary (x : Board) : Bool :=
  !((kindB x || kindS x) && isWin (word x)) || fTag (word x) == tagXStar ||
    fTag (word x) == tagDeepB || fTag (word x) == tagDeepW || decide (fU (word x) ≤ 9)
def cSWin (x : Board) : Bool := !(kindS x && isWin (word x)) || decide (fU (word x) ≤ 11)
def cSLoss (x : Board) : Bool := !(kindS x && isLoss (word x)) || decide (fU (word x) ≤ 10)
def cNWin (x : Board) : Bool := !(kindN x && isWin (word x)) || decide (fU (word x) ≤ 11)
def cNLoss (x : Board) : Bool :=
  !(kindN x && isLoss (word x)) || fTag (word x) == tagLongN || decide (fU (word x) ≤ 10)
def cELoss (x : Board) : Bool := !(kindE x && isLoss (word x)) || decide (fU (word x) ≤ 12)
def cEWin (x : Board) : Bool := !(kindE x && isWin (word x)) || decide (fU (word x) ≤ 11)
def cNamed (x : Board) : Bool :=
  (fTag (word x) != tagDeepL || decide (fU (word x) ≤ 10)) &&
    (fTag (word x) != tagDeepW || decide (fU (word x) ≤ 11)) &&
    (fTag (word x) != tagXStar || decide (fU (word x) ≤ 11)) &&
    (fTag (word x) != tagLongN || decide (fU (word x) ≤ 12))
def cBudget (x : Board) : Bool := decide (fU (word x) ≤ 12)
def cQStarConc (x : Board) : Bool := fTag (word x) != tagQStar || fQ (word x) != 0
/-- The named orbits are wins or losses, as the chapter says. -/
def cMembers (x : Board) : Bool :=
  (fTag (word x) != tagDeepL || isLoss (word x)) && (fTag (word x) != tagDeepW || isWin (word x)) &&
    (fTag (word x) != tagXStar || isWin (word x)) && (fTag (word x) != tagLongN || isLoss (word x)) &&
    (fTag (word x) != tagDeepB || isWin (word x)) && (fTag (word x) != tagQStar || isLoss (word x))
/-- An ordinary B or S win has C0, C1 or a Q entry within 9. -/
def cRoute (x : Board) : Bool :=
  !((kindB x || kindS x) && isWin (word x)) || fTag (word x) == tagXStar ||
    fTag (word x) == tagDeepB || fTag (word x) == tagDeepW || fB (word x) != 0 ||
    (fE (word x) != 0 && decide (fE (word x) ≤ 9))
/-- The concessions in A and B are within 8. -/
def cQAB (x : Board) : Bool := !((kindA x || kindB x) && fQ (word x) != 0) || decide (fQ (word x) ≤ 8)
/-- The only B losses are the orbit of BX7. -/
def cBX7 (x : Board) : Bool :=
  !(kindB x && isLoss (word x)) || (orbit (board [b,e,h] [d,i,j] .first)).contains x
def cKinds (x : Board) : Bool :=
  kindA x || kindB x || kindS x || kindN x || kindE x

/-- The boards from which a class enters a named orbit are exactly listed. -/
def qpBoards : List Board := [board [b,f,g] [c,e,j] .first, board [d,f,g] [c,e,j] .first]
def npBoards : List Board :=
  [board [a,d,e] [b,c,g] .second, board [a,d,e] [b,c,i] .second, board [a,d,e] [b,g,j] .second,
   board [b,e,h] [c,g,i] .second, board [b,e,h] [g,i,j] .second,
   board [a,e,i] [b,c,j] .second, board [a,e,i] [c,g,j] .second]
def nxBoards : List Board :=
  [board [d,e,g] [a,b,h] .second, board [d,e,g] [a,c,h] .second, board [d,e,g] [a,h,i] .second,
   board [d,e,g] [a,h,j] .second]
def ebBoards : List Board :=
  [board [a,b,h] [d,g,i] .second, board [a,c,h] [b,d,g] .second, board [a,c,h] [d,g,i] .second]

def cPreQ (x : Board) : Bool := !(kindS x && enterQ (word x)) || (orbits qpBoards).contains x
/-- The N boards entering the deep wins are listed, and they are wins themselves. -/
def cPreDeep (x : Board) : Bool :=
  !(kindN x && enterDeep (word x)) || ((orbits npBoards).contains x && isWin (word x))
def cPreX (x : Board) : Bool := !(kindN x && enterX (word x)) || (orbits nxBoards).contains x
def cPreT (x : Board) : Bool := !(kindE x && enterT (word x)) || (orbits ebBoards).contains x

def claimChecks : List (Board → Bool) :=
  [cTagQ, cTagX, cTagDB, cTagDW, cTagDL, cTagT, cCosts, cSlow, cQ8, cW9, cAWin, cALoss, cBLoss, cOrdinary,
   cSWin, cSLoss, cNWin, cNLoss, cELoss, cEWin, cNamed, cBudget, cQStarConc, cMembers, cRoute, cQAB, cBX7, cKinds, cPreQ, cPreDeep, cPreX, cPreT]

section
set_option maxRecDepth 100000
private theorem claims_blk_0 : (boardsBlk 0).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_1 : (boardsBlk 1).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_2 : (boardsBlk 2).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_3 : (boardsBlk 3).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_4 : (boardsBlk 4).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_5 : (boardsBlk 5).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_6 : (boardsBlk 6).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_7 : (boardsBlk 7).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_8 : (boardsBlk 8).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_9 : (boardsBlk 9).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_10 : (boardsBlk 10).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_11 : (boardsBlk 11).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_12 : (boardsBlk 12).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_13 : (boardsBlk 13).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_14 : (boardsBlk 14).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_15 : (boardsBlk 15).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_16 : (boardsBlk 16).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_17 : (boardsBlk 17).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_18 : (boardsBlk 18).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
private theorem claims_blk_19 : (boardsBlk 19).all (fun x => claimChecks.all fun c => c x) = true := by decide +kernel
end

theorem claims_ok : allBoards.all (fun x => claimChecks.all fun c => c x) = true := by
  rw [allBoards_eq_append]
  simp only [List.all_append,
    claims_blk_0, claims_blk_1, claims_blk_2, claims_blk_3, claims_blk_4,
    claims_blk_5, claims_blk_6, claims_blk_7, claims_blk_8, claims_blk_9,
    claims_blk_10, claims_blk_11, claims_blk_12, claims_blk_13, claims_blk_14,
    claims_blk_15, claims_blk_16, claims_blk_17, claims_blk_18, claims_blk_19, Bool.and_self]

theorem claim_at {c : Board → Bool} (mem : c ∈ claimChecks) (s : Rules.Position)
    (live : Rules.winner s = none) : c s.val = true :=
  List.all_eq_true.mp (List.all_eq_true.mp claims_ok s.val (allBoards_cover s live)) c mem

theorem win_flag (s : Rules.Position) (live : Rules.winner s = none) :
    isWin (word s.val) = W s := by rw [scan_win s live, codeW_iff s live]

theorem loss_flag (s : Rules.Position) (live : Rules.winner s = none) :
    isLoss (word s.val) = L s := by rw [scan_loss s live, codeL_iff s live]

theorem mem_of_tag {l : List Board} {x : Board} {k : Nat}
    (c : (fTag (word x) != k || l.contains x) = true) (h : fTag (word x) = k) : x ∈ l := by
  simpa [h] using c

theorem tag_of_mem {l : List Board} {x : Board} {k : Nat}
    (all : (l.all fun y => fTag (word y) == k) = true) (mem : x ∈ l) : fTag (word x) = k := by
  simpa using List.all_eq_true.mp all x mem

/-! ## The chapter's lemmas -/

/-- Chapter section 1: the least budget in `baseLe` is odd and at most 9. -/
theorem base_odd (s : Rules.Position) (live : Rules.winner s = none) (n : Nat) (h : baseLe n s = true) :
    ∃ k, k ≤ 4 ∧ baseLe (2 * k + 1) s = true ∧ baseLe (2 * k) s = false := by
  have c := claim_at (c := cCosts) (by simp [claimChecks]) s live
  have bl := (baseLe_iff n s live).mp h
  simp only [cCosts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
  have odd : fB (word s.val) % 2 = 1 := by simpa [bl.1] using c.1.1.1
  refine ⟨fB (word s.val) / 2, by omega, (baseLe_iff _ s live).mpr ⟨bl.1, by omega⟩, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro low
  have := ((baseLe_iff _ s live).mp low).2
  omega

/-- A concession is within 10 plies; a Q entry within 11. -/
theorem q_le_ten (s : Rules.Position) (live : Rules.winner s = none) (conc : concession s = true) :
    qLe 10 s = true := by
  have c := claim_at (c := cCosts) (by simp [claimChecks]) s live
  simp only [cCosts, Bool.and_eq_true, decide_eq_true_eq] at c
  exact (qLe_iff 10 s live).mpr ⟨(concession_iff s live).mp conc, c.1.2⟩

theorem entry_le_eleven (s : Rules.Position) (live : Rules.winner s = none) (n : Nat) (entry : entryLe n s = true) :
    entryLe 11 s = true := by
  have c := claim_at (c := cCosts) (by simp [claimChecks]) s live
  simp only [cCosts, Bool.and_eq_true, decide_eq_true_eq] at c
  exact (entryLe_iff 11 s live).mpr ⟨((entryLe_iff n s live).mp entry).1, c.2⟩

/-- A concession in A or B is within 8 plies. -/
theorem q_ab (s : Rules.Position) (live : Rules.winner s = none) (k : kindA s.val = true ∨ kindB s.val = true)
    (conc : concession s = true) : qLe 8 s = true := by
  have c := claim_at (c := cQAB) (by simp [claimChecks]) s live
  have ne := (concession_iff s live).mp conc
  have k' : (kindA s.val || kindB s.val) = true := by simpa using k
  exact (qLe_iff 8 s live).mpr ⟨ne, by simpa [cQAB, k', ne] using c⟩

/-- A, B, S, N, E cover every live board. -/
theorem kinds_cover (s : Rules.Position) (live : Rules.winner s = none) :
    kindA s.val = true ∨ kindB s.val = true ∨ kindS s.val = true ∨ kindN s.val = true ∨ kindE s.val = true := by
  have c := claim_at (c := cKinds) (by simp [claimChecks]) s live
  simp only [cKinds, Bool.or_eq_true] at c
  rcases c with (((h | h) | h) | h) | h <;> simp [h]

/-- The slow C1 lemma: one center, not C0, and no entry within 7 but one within 9. -/
theorem slow_c1 (s : Rules.Position) (live : Rules.winner s = none)
    (one : RMemory.oneCenter (RMemory.own s.val) = true) (notC0 : c0 s.val = false)
    (nine : baseLe 9 s = true) (slow : baseLe 7 s = false) :
    noCenter (RMemory.other s.val) = true ∧ slowShape s.val = true := by
  have c := claim_at (c := cSlow) (by simp [claimChecks]) s live
  have bn := (baseLe_iff 9 s live).mp nine
  have above : 7 < fB (word s.val) := by
    apply Classical.byContradiction
    intro le
    have := (baseLe_iff 7 s live).mpr ⟨bn.1, by omega⟩
    rw [slow] at this
    cases this
  simpa [cSlow, one, scan_c0 s live, notC0, above] using c

/-- Q8: an S concession needs more than 8 plies exactly on the orbit of Q*, and at most 10 there. -/
theorem q8 (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (conc : concession s = true) :
    qLe 10 s = true ∧ (qLe 8 s = false ↔ s.val ∈ orbit qStar) := by
  have costs := claim_at (c := cCosts) (by simp [claimChecks]) s live
  have c := claim_at (c := cQ8) (by simp [claimChecks]) s live
  have tagC := claim_at (c := cTagQ) (by simp [claimChecks]) s live
  have ne := (concession_iff s live).mp conc
  simp only [cCosts, Bool.and_eq_true, decide_eq_true_eq] at costs
  have c' : (decide (8 < fQ (word s.val)) == (fTag (word s.val) == tagQStar)) = true := by
    simpa [cQ8, kind, ne] using c
  refine ⟨(qLe_iff 10 s live).mpr ⟨ne, costs.1.2⟩, ?_⟩
  constructor
  · intro off
    have above : 8 < fQ (word s.val) := by
      apply Classical.byContradiction
      intro le
      have := (qLe_iff 8 s live).mpr ⟨ne, by omega⟩
      rw [off] at this
      cases this
    exact mem_of_tag tagC (by simpa [above] using c')
  · intro mem
    have tag := tag_of_mem tagged_named.1 mem
    apply Bool.eq_false_iff.mpr
    intro le
    have bound := ((qLe_iff 8 s live).mp le).2
    rw [tag] at c'
    simp at c'
    omega

/-- W9: an S Q entry, without C0 or C1, needs more than 9 plies exactly on the orbit of X*, and at most 11. -/
theorem w9 (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (noBase : baseLe 9 s = false) (n : Nat) (entry : entryLe n s = true) :
    entryLe 11 s = true ∧ (entryLe 9 s = false ↔ s.val ∈ orbit xStar) := by
  have costs := claim_at (c := cCosts) (by simp [claimChecks]) s live
  have c := claim_at (c := cW9) (by simp [claimChecks]) s live
  have tagC := claim_at (c := cTagX) (by simp [claimChecks]) s live
  have ne := ((entryLe_iff n s live).mp entry).1
  simp only [cCosts, Bool.and_eq_true, decide_eq_true_eq] at costs
  have zero : fB (word s.val) = 0 := by
    apply Classical.byContradiction
    intro nz
    have := (baseLe_iff 9 s live).mpr ⟨nz, costs.1.1.2⟩
    rw [noBase] at this
    cases this
  have c' : (decide (9 < fE (word s.val)) == (fTag (word s.val) == tagXStar)) = true := by
    simpa [cW9, kind, zero, ne] using c
  refine ⟨(entryLe_iff 11 s live).mpr ⟨ne, costs.2⟩, ?_⟩
  constructor
  · intro off
    have above : 9 < fE (word s.val) := by
      apply Classical.byContradiction
      intro le
      have := (entryLe_iff 9 s live).mpr ⟨ne, by omega⟩
      rw [off] at this
      cases this
    exact mem_of_tag tagC (by simpa [above] using c')
  · intro mem
    have tag := tag_of_mem tagged_named.2.1 mem
    apply Bool.eq_false_iff.mpr
    intro le
    have bound := ((entryLe_iff 9 s live).mp le).2
    rw [tag] at c'
    simp at c'
    omega

/-- W9 as the chapter says it: an S Q entry outside the orbit of X* wins within 9. -/
theorem w9_won (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (n : Nat) (entry : entryLe n s = true) (x : s.val ∉ orbit xStar) : Won s.val.turn s 9 := by
  cases base : baseLe 9 s with
  | true => exact base_won 9 s live base
  | false =>
    cases fast : entryLe 9 s with
    | true => exact entry_won 9 s live fast
    | false => exact absurd ((w9 s live kind base n entry).2.mp fast) x

/-! ## The chapter's class budgets -/

section budgets
variable (s : Rules.Position) (live : Rules.winner s = none)
include live

theorem win_within {n : Nat} (w : W s = true) (le : fU (word s.val) ≤ n) : Won s.val.turn s n :=
  won_up (win_budget s live w) le

theorem loss_within {n : Nat} (l : L s = true) (le : fU (word s.val) ≤ n) : Won s.val.turn.other s n :=
  won_up (loss_budget s live l) le

/-- A wins within 7, A losses within 8. -/
theorem a_win (k : kindA s.val = true) (w : W s = true) : Won s.val.turn s 7 := by
  have c := claim_at (c := cAWin) (by simp [claimChecks]) s live
  rw [← win_flag s live] at w
  exact win_within s live (by rwa [← win_flag s live]) (by simpa [cAWin, k, w] using c)

theorem a_loss (k : kindA s.val = true) (l : L s = true) : Won s.val.turn.other s 8 := by
  have c := claim_at (c := cALoss) (by simp [claimChecks]) s live
  rw [← loss_flag s live] at l
  exact loss_within s live (by rwa [← loss_flag s live]) (by simpa [cALoss, k, l] using c)

/-- The only B loss class is within 8. -/
theorem b_loss (k : kindB s.val = true) (l : L s = true) : Won s.val.turn.other s 8 := by
  have c := claim_at (c := cBLoss) (by simp [claimChecks]) s live
  rw [← loss_flag s live] at l
  exact loss_within s live (by rwa [← loss_flag s live]) (by simpa [cBLoss, k, l] using c)

/-- A B or S win outside X*, the deep B wins and the deep S win is within 9. -/
theorem ordinary_win (k : kindB s.val = true ∨ kindS s.val = true) (w : W s = true)
    (x : s.val ∉ orbit xStar) (db : s.val ∉ orbits deepWinsB) (dw : s.val ∉ orbit deepWinS) :
    Won s.val.turn s 9 := by
  have c := claim_at (c := cOrdinary) (by simp [claimChecks]) s live
  have tx := claim_at (c := cTagX) (by simp [claimChecks]) s live
  have tb := claim_at (c := cTagDB) (by simp [claimChecks]) s live
  have tw := claim_at (c := cTagDW) (by simp [claimChecks]) s live
  have nx : fTag (word s.val) ≠ tagXStar := fun h => x (mem_of_tag tx h)
  have nb : fTag (word s.val) ≠ tagDeepB := fun h => db (mem_of_tag tb h)
  have nw : fTag (word s.val) ≠ tagDeepW := fun h => dw (mem_of_tag tw h)
  have k' : (kindB s.val || kindS s.val) = true := by simpa using k
  have flag := w
  rw [← win_flag s live] at flag
  exact win_within s live w (by simpa [cOrdinary, k', flag, nx, nb, nw] using c)

/-- The same win along the chapter's route: C0, C1 or a Q entry within 9. -/
theorem ordinary_route (k : kindB s.val = true ∨ kindS s.val = true) (w : W s = true)
    (x : s.val ∉ orbit xStar) (db : s.val ∉ orbits deepWinsB) (dw : s.val ∉ orbit deepWinS) :
    baseLe 9 s = true ∨ entryLe 9 s = true := by
  have c := claim_at (c := cRoute) (by simp [claimChecks]) s live
  have costs := claim_at (c := cCosts) (by simp [claimChecks]) s live
  have tx := claim_at (c := cTagX) (by simp [claimChecks]) s live
  have tb := claim_at (c := cTagDB) (by simp [claimChecks]) s live
  have tw := claim_at (c := cTagDW) (by simp [claimChecks]) s live
  have nx : fTag (word s.val) ≠ tagXStar := fun h => x (mem_of_tag tx h)
  have nb : fTag (word s.val) ≠ tagDeepB := fun h => db (mem_of_tag tb h)
  have nw : fTag (word s.val) ≠ tagDeepW := fun h => dw (mem_of_tag tw h)
  have k' : (kindB s.val || kindS s.val) = true := by simpa using k
  have flag := w
  rw [← win_flag s live] at flag
  simp only [cCosts, Bool.and_eq_true, decide_eq_true_eq] at costs
  have r : fB (word s.val) ≠ 0 ∨ (fE (word s.val) ≠ 0 ∧ fE (word s.val) ≤ 9) := by
    simpa [cRoute, k', flag, nx, nb, nw] using c
  rcases r with nz | e
  · exact Or.inl ((baseLe_iff 9 s live).mpr ⟨nz, costs.1.1.2⟩)
  · exact Or.inr ((entryLe_iff 9 s live).mpr e)

/-- The only B losses are the orbit of BX7. -/
theorem b_loss_orbit (k : kindB s.val = true) (l : L s = true) :
    s.val ∈ orbit (board [b,e,h] [d,i,j] .first) := by
  have c := claim_at (c := cBX7) (by simp [claimChecks]) s live
  have flag := l
  rw [← loss_flag s live] at flag
  simpa [cBX7, k, flag] using c

theorem s_win (k : kindS s.val = true) (w : W s = true) : Won s.val.turn s 11 := by
  have c := claim_at (c := cSWin) (by simp [claimChecks]) s live
  have flag := w
  rw [← win_flag s live] at flag
  exact win_within s live w (by simpa [cSWin, k, flag] using c)

theorem s_loss (k : kindS s.val = true) (l : L s = true) : Won s.val.turn.other s 10 := by
  have c := claim_at (c := cSLoss) (by simp [claimChecks]) s live
  have flag := l
  rw [← loss_flag s live] at flag
  exact loss_within s live l (by simpa [cSLoss, k, flag] using c)

theorem n_win (k : kindN s.val = true) (w : W s = true) : Won s.val.turn s 11 := by
  have c := claim_at (c := cNWin) (by simp [claimChecks]) s live
  have flag := w
  rw [← win_flag s live] at flag
  exact win_within s live w (by simpa [cNWin, k, flag] using c)

/-- N losses outside the long forms T1, T2 are within 10. -/
theorem n_loss (k : kindN s.val = true) (l : L s = true) (t : s.val ∉ orbits longLosses) :
    Won s.val.turn.other s 10 := by
  have c := claim_at (c := cNLoss) (by simp [claimChecks]) s live
  have tt := claim_at (c := cTagT) (by simp [claimChecks]) s live
  have nt : fTag (word s.val) ≠ tagLongN := fun h => t (mem_of_tag tt h)
  have flag := l
  rw [← loss_flag s live] at flag
  exact loss_within s live l (by simpa [cNLoss, k, flag, nt] using c)

theorem e_win (k : kindE s.val = true) (w : W s = true) : Won s.val.turn s 11 := by
  have c := claim_at (c := cEWin) (by simp [claimChecks]) s live
  have flag := w
  rw [← win_flag s live] at flag
  exact win_within s live w (by simpa [cEWin, k, flag] using c)

theorem e_loss (k : kindE s.val = true) (l : L s = true) : Won s.val.turn.other s 12 := by
  have c := claim_at (c := cELoss) (by simp [claimChecks]) s live
  have flag := l
  rw [← loss_flag s live] at flag
  exact loss_within s live l (by simpa [cELoss, k, flag] using c)

/-- Theorem DB-G for a win: 12 plies, along the chapter's route. -/
theorem dbg_W (w : W s = true) : Won s.val.turn s 12 :=
  win_within s live w (by simpa [cBudget] using claim_at (c := cBudget) (by simp [claimChecks]) s live)

/-- Theorem DB-G for a loss. -/
theorem dbg_L (l : L s = true) : Won s.val.turn.other s 12 :=
  loss_within s live l (by simpa [cBudget] using claim_at (c := cBudget) (by simp [claimChecks]) s live)

end budgets

/-! ## The named budgets -/

section named
variable (s : Rules.Position) (live : Rules.winner s = none)
include live

theorem member_flags : (fTag (word s.val) = tagDeepL → L s = true) ∧ (fTag (word s.val) = tagDeepW → W s = true) ∧
    (fTag (word s.val) = tagXStar → W s = true) ∧ (fTag (word s.val) = tagLongN → L s = true) ∧
    (fTag (word s.val) = tagDeepB → W s = true) ∧ (fTag (word s.val) = tagQStar → L s = true) := by
  have c := claim_at (c := cMembers) (by simp [claimChecks]) s live
  simp only [cMembers, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at c
  rw [win_flag s live, loss_flag s live] at c
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := c
  exact ⟨fun h => c1.resolve_left (fun n => n h), fun h => c2.resolve_left (fun n => n h),
    fun h => c3.resolve_left (fun n => n h), fun h => c4.resolve_left (fun n => n h),
    fun h => c5.resolve_left (fun n => n h), fun h => c6.resolve_left (fun n => n h)⟩

/-- The three deep S losses are losses, within 10. -/
theorem deep_loss_within (mem : s.val ∈ orbits deepLosses) : Won s.val.turn.other s 10 := by
  have c := claim_at (c := cNamed) (by simp [claimChecks]) s live
  have tag := tag_of_mem tagged_named.2.2.2.2.1 mem
  exact loss_within s live ((member_flags s live).1 tag) (by simpa [cNamed, tag, tagDeepL, tagDeepW, tagXStar, tagLongN] using c)

/-- The deep S win is a win, within 11. -/
theorem deep_win_within (mem : s.val ∈ orbit deepWinS) : Won s.val.turn s 11 := by
  have c := claim_at (c := cNamed) (by simp [claimChecks]) s live
  have tag := tag_of_mem tagged_named.2.2.2.1 mem
  exact win_within s live ((member_flags s live).2.1 tag) (by simpa [cNamed, tag, tagDeepL, tagDeepW, tagXStar, tagLongN] using c)

/-- X* is a win, within 11. -/
theorem x_star_within (mem : s.val ∈ orbit xStar) : Won s.val.turn s 11 := by
  have c := claim_at (c := cNamed) (by simp [claimChecks]) s live
  have tag := tag_of_mem tagged_named.2.1 mem
  exact win_within s live ((member_flags s live).2.2.1 tag) (by simpa [cNamed, tag, tagDeepL, tagDeepW, tagXStar, tagLongN] using c)

/-- T1, T2 are losses, within 12. -/
theorem long_loss_within (mem : s.val ∈ orbits longLosses) : Won s.val.turn.other s 12 := by
  have c := claim_at (c := cNamed) (by simp [claimChecks]) s live
  have tag := tag_of_mem tagged_named.2.2.2.2.2 mem
  exact loss_within s live ((member_flags s live).2.2.2.1 tag) (by simpa [cNamed, tag, tagDeepL, tagDeepW, tagXStar, tagLongN] using c)

/-- Q* is a concession, a loss within 10. -/
theorem q_star_within (mem : s.val ∈ orbit qStar) : Won s.val.turn.other s 10 := by
  have tag := tag_of_mem tagged_named.1 mem
  have c := claim_at (c := cCosts) (by simp [claimChecks]) s live
  have q := claim_at (c := cQStarConc) (by simp [claimChecks]) s live
  simp only [cCosts, Bool.and_eq_true, decide_eq_true_eq] at c
  have ne : fQ (word s.val) ≠ 0 := by simpa [cQStarConc, tag] using q
  exact q_won 10 s live ((qLe_iff 10 s live).mpr ⟨ne, c.1.2⟩)

end named

/-! ## Single facts of the chapter's prose -/

/-- QP2 is a copy of X*. -/
theorem qp2_is_xstar : board [d,f,g] [c,e,j] .first ∈ orbit xStar := by decide +kernel

/-- QP1 wins within 7. -/
theorem qp1_within (s : Rules.Position) (live : Rules.winner s = none) (same : s.val = board [b,f,g] [c,e,j] .first) :
    Won s.val.turn s 7 := by
  have win : isWin (word (board [b,f,g] [c,e,j] .first)) = true := by decide +kernel
  have le : fU (word (board [b,f,g] [c,e,j] .first)) ≤ 7 := by decide +kernel
  rw [← same] at win le
  exact win_within s live (by rwa [← win_flag s live]) le

/-- The four N entries into X* start at copies of T1 and T2. -/
theorem nx_are_long : nxBoards.all (fun x => (orbits longLosses).contains x) = true := by decide +kernel

/-- The deep S win has a move into a deep S loss. -/
theorem deep_win_enters : (Rules.successors ⟨deepWinS, by decide⟩).any (fun t => (orbits deepLosses).contains t.val) = true := by
  decide +kernel

/-! ## Pre-image completeness: the chapter's tables list every entry -/

theorem live_of_named {l : List Board} (all : l.all Rules.liveBoard = true) {t : Rules.Position}
    (mem : t.val ∈ l) : Rules.winner t = none := by
  have h := List.all_eq_true.mp all t.val mem
  exact Rules.live_board_no_winner t.val h

theorem named_live :
    (orbit qStar).all Rules.liveBoard = true ∧ (orbits (deepWinsB ++ [deepWinS])).all Rules.liveBoard = true ∧
    (orbit xStar).all Rules.liveBoard = true ∧ (orbits longLosses).all Rules.liveBoard = true := by decide +kernel

theorem enter_of {s : Rules.Position} (live : Rules.winner s = none) :
    enterDeep (word s.val) = (Rules.successors s).any (fun t => fTag (wp t) == tagDeepB || fTag (wp t) == tagDeepW) ∧
    enterX (word s.val) = (Rules.successors s).any (fun t => fTag (wp t) == tagXStar) ∧
    enterT (word s.val) = (Rules.successors s).any (fun t => fTag (wp t) == tagLongN) ∧
    enterQ (word s.val) = (Rules.successors s).any (fun t => fTag (wp t) == tagQStar) := by
  have st := (step_parts s live).2.2.2.2
  simp only [stepEnter, Bool.and_eq_true, beq_iff_eq] at st
  exact ⟨st.1.1.1, st.1.1.2, st.1.2, st.2⟩

theorem deep_split {x : Board} (mem : x ∈ orbits (deepWinsB ++ [deepWinS])) :
    x ∈ orbits deepWinsB ∨ x ∈ orbit deepWinS := by
  simpa [orbits, List.flatMap_append] using mem

/-- Every N board with a move into a deep win is listed, and is a win itself. -/
theorem n_deep_orbit (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindN s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ orbits (deepWinsB ++ [deepWinS])) :
    s.val ∈ orbits npBoards ∧ W s = true := by
  have tlive := live_of_named named_live.2.1 target
  have enter : enterDeep (word s.val) = true := by
    rw [(enter_of live).1]
    refine List.any_eq_true.mpr ⟨t, mem, ?_⟩
    rw [wp_live tlive]
    rcases deep_split target with h | h
    · simp [tag_of_mem tagged_named.2.2.1 h]
    · simp [tag_of_mem tagged_named.2.2.2.1 h]
  have c := claim_at (c := cPreDeep) (by simp [claimChecks]) s live
  simp only [cPreDeep, kind, enter, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at c
  exact ⟨by simpa using c.1, by rw [← win_flag s live]; exact c.2⟩

/-- So an N loss never moves into a deep win. -/
theorem n_loss_avoids_deep (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindN s.val = true)
    (l : L s = true) (mem : t ∈ Rules.successors s) : t.val ∉ orbits (deepWinsB ++ [deepWinS]) := by
  intro target
  have w := (n_deep_orbit s t live kind mem target).2
  rw [W_L_disjoint s w] at l
  cases l

/-- Every N board with a move into X* is listed. -/
theorem n_x_orbit (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindN s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ orbit xStar) : s.val ∈ orbits nxBoards := by
  have tlive := live_of_named named_live.2.2.1 target
  have enter : enterX (word s.val) = true := by
    rw [(enter_of live).2.1]
    refine List.any_eq_true.mpr ⟨t, mem, ?_⟩
    rw [wp_live tlive]
    simp [tag_of_mem tagged_named.2.1 target]
  have c := claim_at (c := cPreX) (by simp [claimChecks]) s live
  simpa [cPreX, kind, enter] using c

/-- Every E board with a move into T1, T2 is listed. -/
theorem e_long_orbit (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindE s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ orbits longLosses) : s.val ∈ orbits ebBoards := by
  have tlive := live_of_named named_live.2.2.2 target
  have enter : enterT (word s.val) = true := by
    rw [(enter_of live).2.2.1]
    refine List.any_eq_true.mpr ⟨t, mem, ?_⟩
    rw [wp_live tlive]
    simp [tag_of_mem tagged_named.2.2.2.2.2 target]
  have c := claim_at (c := cPreT) (by simp [claimChecks]) s live
  simpa [cPreT, kind, enter] using c

/-- Every S board with a move into Q* is listed. -/
theorem s_q_orbit (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ orbit qStar) : s.val ∈ orbits qpBoards := by
  have tlive := live_of_named named_live.1 target
  have enter : enterQ (word s.val) = true := by
    rw [(enter_of live).2.2.2]
    refine List.any_eq_true.mpr ⟨t, mem, ?_⟩
    rw [wp_live tlive]
    simp [tag_of_mem tagged_named.1 target]
  have c := claim_at (c := cPreQ) (by simp [claimChecks]) s live
  simpa [cPreQ, kind, enter] using c

/-! ## The chapter's rows, one target at a time -/

def rowsOk (rows : List (Board × Board)) (cands targets : List Board) : Bool :=
  (rows.all fun r => if h : Rules.liveBoard r.1 = true then
      (Rules.successors (posOf r.1 h)).any fun t => t.val == r.2 else false) &&
  (cands.all fun x => if h : Rules.liveBoard x = true then
      (Rules.successors (posOf x h)).all fun t => !targets.contains t.val || rows.contains (x, t.val) else true)

theorem rows_member {rows : List (Board × Board)} {cands targets : List Board}
    (ok : rowsOk rows cands targets = true) (s t : Rules.Position) (live : Rules.winner s = none)
    (cand : s.val ∈ cands) (mem : t ∈ Rules.successors s) (target : t.val ∈ targets) :
    (s.val, t.val) ∈ rows := by
  have every := (Bool.and_eq_true _ _ ▸ ok).2
  have at' := List.all_eq_true.mp every s.val cand
  have board := Rules.live_of_no_winner s live
  simp only [board, ↓reduceDIte] at at'
  have one := List.all_eq_true.mp at' t mem
  simpa [target] using one

def qpRows : List (Board × Board) :=
  [(board [b,f,g] [c,e,j] .first, qStar), (board [d,f,g] [c,e,j] .first, qStar)]
def npRows : List (Board × Board) :=
  [(board [a,d,e] [b,c,g] .second, board [a,d,e] [b,c,j] .first),
   (board [a,d,e] [b,c,i] .second, board [a,d,e] [b,c,j] .first),
   (board [a,d,e] [b,g,j] .second, board [a,d,e] [b,c,j] .first),
   (board [b,e,h] [c,g,i] .second, board [b,e,h] [c,i,j] .first),
   (board [b,e,h] [g,i,j] .second, board [b,e,h] [c,i,j] .first),
   (board [a,e,i] [b,c,j] .second, deepWinS),
   (board [a,e,i] [c,g,j] .second, deepWinS)]
def nxRows : List (Board × Board) :=
  [(board [d,e,g] [a,b,h] .second, xStar), (board [d,e,g] [a,c,h] .second, xStar),
   (board [d,e,g] [a,h,i] .second, xStar), (board [d,e,g] [a,h,j] .second, xStar)]
def ebRows : List (Board × Board) :=
  [(board [a,b,h] [d,g,i] .second, board [a,b,h] [d,e,g] .first),
   (board [a,c,h] [b,d,g] .second, board [a,c,h] [d,e,g] .first),
   (board [a,c,h] [d,g,i] .second, board [a,c,h] [d,e,g] .first)]

theorem qp_ok : rowsOk qpRows (orbits qpBoards) [qStar] = true := by decide +kernel
theorem np_ok : rowsOk npRows (orbits npBoards) (deepWinsB ++ [deepWinS]) = true := by decide +kernel
theorem nx_ok : rowsOk nxRows (orbits nxBoards) [xStar] = true := by decide +kernel
theorem eb_ok : rowsOk ebRows (orbits ebBoards) longLosses = true := by decide +kernel

/-- The two S entries into Q*. -/
theorem qstar_pre (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val = qStar) : (s.val, t.val) ∈ qpRows :=
  rows_member qp_ok s t live (s_q_orbit s t live kind mem (by simp [target, orbit])) mem (by simp [target])

/-- The seven N entries into BX1, BX5 and H_W. -/
theorem n_deep_pre (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindN s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ deepWinsB ++ [deepWinS]) : (s.val, t.val) ∈ npRows := by
  have image : t.val ∈ orbits (deepWinsB ++ [deepWinS]) :=
    List.mem_flatMap.mpr ⟨t.val, target, by simp [orbit]⟩
  exact rows_member np_ok s t live (n_deep_orbit s t live kind mem image).1 mem target

/-- The four N entries into X*. -/
theorem n_xstar_pre (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindN s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val = xStar) : (s.val, t.val) ∈ nxRows :=
  rows_member nx_ok s t live (n_x_orbit s t live kind mem (by simp [target, orbit])) mem (by simp [target])

/-- The three E entries into T1, T2. -/
theorem e_long_pre (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindE s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ longLosses) : (s.val, t.val) ∈ ebRows := by
  have image : t.val ∈ orbits longLosses := List.mem_flatMap.mpr ⟨t.val, target, by simp [orbit]⟩
  exact rows_member eb_ok s t live (e_long_orbit s t live kind mem image) mem target

/-! ## Moves into concessions, and the six concessions of the appendix -/

/-- From each row's start, some move reaches its target, and the target concedes within `limit`. -/
def entryRowsOk (limit : Nat) (rows : List (Board × Board)) : Bool :=
  rows.all fun r => if h : Rules.liveBoard r.1 = true then
    (Rules.successors (posOf r.1 h)).any fun t => t.val == r.2 && fQ (wp t) != 0 && decide (fQ (wp t) ≤ limit)
  else false

theorem entry_row {limit : Nat} {rows : List (Board × Board)} (ok : entryRowsOk limit rows = true)
    (s : Rules.Position) (live : Rules.winner s = none) {y : Board} (r : (s.val, y) ∈ rows) :
    ∃ t ∈ Rules.successors s, t.val = y ∧ qLe limit t = true := by
  have one := List.all_eq_true.mp ok _ r
  have board := Rules.live_of_no_winner s live
  simp only [board, ↓reduceDIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at one
  obtain ⟨t, mem, ⟨same, ne⟩, le⟩ := one
  have tlive := live_of_fQ ne
  rw [wp_live tlive] at ne le
  exact ⟨t, mem, same, (qLe_iff limit t tlive).mpr ⟨ne, le⟩⟩

/-- The four shallow B entries of the chapter. -/
def shallowRows : List (Board × Board) :=
  [(board [a,e,h] [c,d,g] .first, board [a,f,i] [c,d,g] .second),
   (board [a,e,h] [c,d,j] .first, board [a,f,i] [c,d,j] .second),
   (board [a,e,h] [c,g,j] .first, board [a,f,h] [c,g,j] .second),
   (board [c,e,h] [a,i,j] .first, board [b,c,e] [a,i,j] .second)]

/-- The three bypasses from E into a concession instead of T1, T2. -/
def bypassRows : List (Board × Board) :=
  [(board [a,b,h] [d,g,i] .second, board [a,b,h] [e,g,i] .first),
   (board [a,c,h] [b,d,g] .second, board [a,c,h] [b,e,g] .first),
   (board [a,c,h] [d,g,i] .second, board [a,c,h] [e,g,i] .first)]

theorem shallow_ok : entryRowsOk 6 shallowRows = true := by decide +kernel
theorem bypass_ok : entryRowsOk 10 bypassRows = true := by decide +kernel

/-- The six concessions of the appendix, with their numbers of moves. -/
def sixQ : List (Board × Nat) :=
  [(board [a,d,e] [b,c,f] .first, 6), (board [b,e,h] [f,i,j] .first, 7), (board [a,e,i] [c,f,g] .first, 9),
   (board [a,b,h] [e,g,i] .first, 5), (board [a,c,h] [b,e,g] .first, 4), (board [a,c,h] [e,g,i] .first, 5)]

def sixOk : Bool :=
  sixQ.all fun r => if h : Rules.liveBoard r.1 = true then
    (Rules.successors (posOf r.1 h)).length == r.2 && fQ (word r.1) != 0
  else false

theorem six_ok : sixOk = true := by decide +kernel

theorem six_total : (sixQ.map Prod.snd).sum = 36 := by decide

/-- Each of the six is a concession with the stated number of moves. -/
theorem six_concessions (s : Rules.Position) (live : Rules.winner s = none) {n : Nat} (r : (s.val, n) ∈ sixQ) :
    (Rules.successors s).length = n ∧ concession s = true := by
  have one := List.all_eq_true.mp six_ok _ r
  have board := Rules.live_of_no_winner s live
  simp only [board, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at one
  exact ⟨one.1, (concession_iff s live).mpr one.2⟩

end Abalone.StructuralChapter
