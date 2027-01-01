import Abalone.StructuralSCurrent

/-!
# Every position of `W`, `L` is in the chapter's layers

`StructuralClasses` proves the budgets on `sWin`, `sLoss` and the inclusions `sWin_W`, `sLoss_L`
without a table. This module proves the converse, also without a table. The kind B follows DN-B
(`StructuralDNB.b_of_W`, `StructuralDNB.b_of_L`), the E wins E-DIRECT (`StructuralEDirect.e_exit`),
the S wins DN-S (`StructuralDNS.s_of_W`) and the S losses S-CURRENT (`StructuralSCurrent.s_of_L`),
each with R's non-loss. The kinds A and N and the E losses need no computation of their own:
unfolding `wle`, `lle` gives their definitions.

The chapter's class budgets then follow with the statements of `StructuralChapter`.
-/

namespace Abalone.StructuralClassBridge
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.StructuralWin
open Abalone.StructuralClasses (winA lossA winB lossB winLow lossLow winN lossN winE lossE
  sWin sLoss sWin_W sLoss_L lle_up wle_up owns_turn owns_other n_arrival)
open Abalone.StructuralArgument (onLive onLive_at own_none_of_kindN own_none_of_kindE)
open Abalone.StructuralDNB (wle_live lle_live wle_cases lle_cases b_of_W b_of_L)
open Abalone.StructuralEDirect (no_two_of_none e_exit)
open Abalone.StructuralDNS (s_of_W)
open Abalone.StructuralSCurrent (s_of_L)

/-! ## Reading the costs -/

theorem no_two_of_one {x : CellSet} (h : RMemory.oneCenter x = true) : RMemory.bothCenters x = false := by
  simp only [RMemory.oneCenter, RMemory.bothCenters] at h ⊢
  revert h
  generalize x.has e = p
  generalize x.has f = q
  revert p q
  decide

/-- Without the side's own pair of centers, level 0 is an ejection. -/
theorem immediate_of_level0 {s : Rules.Position} (hit : wle 0 s = true)
    (noTwo : RMemory.bothCenters (RMemory.own s.val) = false) : RMemory.immediate s.val = true := by
  simp only [wle, owns_turn, noTwo, Bool.or_false, Bool.and_eq_true] at hit
  exact hit.2

/-! ## Completeness, one kind at a time -/

section complete
variable {s : Rules.Position}

theorem low_of_W (live : Rules.winner s = none) (w : W s = true)
    (k : kindA s.val = true ∨ kindB s.val = true ∨ kindS s.val = true) : winLow s = true := by
  simp only [winLow, live, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
  rcases k with kind | kind | kind
  · refine Or.inl (Or.inl ?_)
    by_cases zero : c0 s.val = true
    · simp [winA, kind, zero]
    · exfalso
      have lost : sLoss s = true := by
        simp [sLoss, lossLow, live, lossA, kind, zero]
      have := sLoss_L lost
      rw [W_L_disjoint s w] at this
      cases this
  · exact Or.inl (Or.inr (b_of_W s w kind))
  · exact Or.inr (s_of_W s w kind)

theorem low_of_L (live : Rules.winner s = none) (l : L s = true)
    (k : kindA s.val = true ∨ kindB s.val = true ∨ kindS s.val = true) : lossLow s = true := by
  simp only [lossLow, live, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
  rcases k with kind | kind | kind
  · refine Or.inl (Or.inl ?_)
    by_cases zero : c0 s.val = true
    · exfalso
      have won : sWin s = true := by simp [sWin, winLow, live, winA, kind, zero]
      have := sWin_W won
      rw [W_L_disjoint s this] at l
      cases l
    · simp [lossA, kind, zero]
  · exact Or.inl (Or.inr (b_of_L s l kind))
  · exact Or.inr (s_of_L s l kind)

theorem n_of_W (live : Rules.winner s = none) (w : W s = true) (kind : kindN s.val = true) : winN s = true := by
  have own := own_none_of_kindN _ kind
  simp only [winN, live, beq_self_eq_true, kind, Bool.and_self, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
  rcases wle_cases 5 (by omega) w with zero | ⟨t, mem, lost⟩
  · exact Or.inl (immediate_of_level0 zero (no_two_of_none own))
  · have tlive := lle_live lost
    exact Or.inr ⟨t, mem, low_of_L tlive lost (Or.inr (n_arrival s t live tlive mem kind))⟩

theorem n_of_L (live : Rules.winner s = none) (l : L s = true) (kind : kindN s.val = true) : lossN s = true := by
  have one := kind
  simp only [kindN, Bool.and_eq_true] at one
  have notWin : winN s = false := by
    apply Bool.eq_false_iff.mpr
    intro win
    have := sWin_W (s := s) (by simp [sWin, win])
    rw [W_L_disjoint s this] at l
    cases l
  simp only [lossN, live, beq_self_eq_true, kind, notWin, Bool.and_self, Bool.not_false, Bool.true_and,
    List.all_eq_true]
  rcases lle_cases 6 (by omega) l with zero | every
  · exfalso
    simp only [lle, Bool.and_eq_true, Bool.not_eq_true', owns_other] at zero
    rw [no_two_of_one one.2] at zero
    cases zero.1.2
  · intro t mem
    have tw := every t mem
    have tlive := wle_live tw
    exact low_of_W tlive tw (Or.inr (n_arrival s t live tlive mem kind))

theorem e_of_W (live : Rules.winner s = none) (w : W s = true) (kind : kindE s.val = true) : winE s = true := by
  simp only [winE, live, beq_self_eq_true, kind, Bool.and_self, Bool.true_and, Bool.or_eq_true,
    List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  rcases e_exit s w kind with imm | ⟨t, mem, out, lost⟩
  · exact Or.inl imm
  · refine Or.inr ⟨t, mem, out, ?_⟩
    have tlive := lle_live lost
    rcases StructuralClasses.kinds_cover t tlive with k | k | k | k | k
    · exact Or.inl (low_of_L tlive lost (Or.inl k))
    · exact Or.inl (low_of_L tlive lost (Or.inr (Or.inl k)))
    · exact Or.inl (low_of_L tlive lost (Or.inr (Or.inr k)))
    · exact Or.inr (n_of_L tlive lost k)
    · rw [k] at out
      cases out

/-- Every position of `W` is a structural win. -/
theorem W_sWin (live : Rules.winner s = none) (w : W s = true) : sWin s = true := by
  simp only [sWin, Bool.or_eq_true]
  rcases StructuralClasses.kinds_cover s live with k | k | k | k | k
  · exact Or.inl (Or.inl (low_of_W live w (Or.inl k)))
  · exact Or.inl (Or.inl (low_of_W live w (Or.inr (Or.inl k))))
  · exact Or.inl (Or.inl (low_of_W live w (Or.inr (Or.inr k))))
  · exact Or.inl (Or.inr (n_of_W live w k))
  · exact Or.inr (e_of_W live w k)

theorem e_of_L (live : Rules.winner s = none) (l : L s = true) (kind : kindE s.val = true) : lossE s = true := by
  have notWin : winE s = false := by
    apply Bool.eq_false_iff.mpr
    intro win
    have := sWin_W (s := s) (by simp [sWin, win])
    rw [W_L_disjoint s this] at l
    cases l
  simp only [lossE, live, beq_self_eq_true, kind, notWin, Bool.and_self, Bool.not_false, Bool.true_and,
    List.all_eq_true]
  rcases lle_cases 6 (by omega) l with zero | every
  · exfalso
    have other : noCenter (RMemory.other s.val) = true := by
      rcases hs : s.val with ⟨_, _, tn⟩
      rw [hs] at kind
      simp only [kindE, Bool.and_eq_true] at kind
      cases tn
      · exact kind.2
      · exact kind.1
    simp only [lle, Bool.and_eq_true, Bool.not_eq_true', owns_other] at zero
    rw [no_two_of_none other] at zero
    cases zero.1.2
  · intro t mem
    have tw := every t mem
    simpa [sWin] using W_sWin (wle_live tw) tw

/-- Every position of `L` is a structural loss. -/
theorem L_sLoss (live : Rules.winner s = none) (l : L s = true) : sLoss s = true := by
  simp only [sLoss, Bool.or_eq_true]
  rcases StructuralClasses.kinds_cover s live with k | k | k | k | k
  · exact Or.inl (Or.inl (low_of_L live l (Or.inl k)))
  · exact Or.inl (Or.inl (low_of_L live l (Or.inr (Or.inl k))))
  · exact Or.inl (Or.inl (low_of_L live l (Or.inr (Or.inr k))))
  · exact Or.inl (Or.inr (n_of_L live l k))
  · exact Or.inr (e_of_L live l k)

end complete

/-- The chapter's definition and `W` agree. -/
theorem sWin_iff (s : Rules.Position) (live : Rules.winner s = none) : sWin s = W s :=
  Bool.eq_iff_iff.mpr ⟨sWin_W, W_sWin live⟩

/-- The chapter's definition and `L` agree. -/
theorem sLoss_iff (s : Rules.Position) (live : Rules.winner s = none) : sLoss s = L s :=
  Bool.eq_iff_iff.mpr ⟨sLoss_L, L_sLoss live⟩

/-! ## The chapter's class budgets, with its statements -/

section budgets
variable (s : Rules.Position) (live : Rules.winner s = none)
include live

/-- A wins within 7. -/
theorem a_win (k : kindA s.val = true) (w : W s = true) : Won s.val.turn s 7 := by
  by_cases zero : c0 s.val = true
  · exact StructuralClasses.c0_won s live zero
  · exfalso
    have lost : sLoss s = true := by simp [sLoss, lossLow, live, lossA, k, zero]
    have := sLoss_L lost
    rw [W_L_disjoint s w] at this
    cases this

/-- A losses within 8. -/
theorem a_loss (k : kindA s.val = true) (l : L s = true) : Won s.val.turn.other s 8 := by
  by_cases zero : c0 s.val = true
  · exfalso
    have won : sWin s = true := by simp [sWin, winLow, live, winA, k, zero]
    have := sWin_W won
    rw [W_L_disjoint s this] at l
    cases l
  · exact StructuralClasses.a_loss s live (by simp [lossA, k, zero])

/-- The only B loss class is within 8. -/
theorem b_loss (k : kindB s.val = true) (l : L s = true) : Won s.val.turn.other s 8 :=
  StructuralClasses.b_loss s live (b_of_L s l k)

theorem s_win (k : kindS s.val = true) (w : W s = true) : Won s.val.turn s 11 :=
  StructuralClasses.low_win s live (low_of_W live w (Or.inr (Or.inr k)))

theorem s_loss (k : kindS s.val = true) (l : L s = true) : Won s.val.turn.other s 10 :=
  StructuralClasses.low_loss s live (low_of_L live l (Or.inr (Or.inr k)))

/-- A B or S win outside X*, the deep B wins and the deep S win is within 9. -/
theorem ordinary_win (k : kindB s.val = true ∨ kindS s.val = true) (w : W s = true)
    (x : s.val ∉ orbit xStar) (db : s.val ∉ orbits deepWinsB) (dw : s.val ∉ orbit deepWinS) :
    Won s.val.turn s 9 :=
  StructuralClasses.ordinary_win s live (low_of_W live w (Or.inr k)) x db dw

/-- The same win along the chapter's route: C0, C1 or a Q entry within 9. -/
theorem ordinary_route (k : kindB s.val = true ∨ kindS s.val = true) (w : W s = true)
    (x : s.val ∉ orbit xStar) (db : s.val ∉ orbits deepWinsB) (dw : s.val ∉ orbit deepWinS) :
    baseLe 9 s = true ∨ entryLe 9 s = true :=
  StructuralClasses.ordinary_route s live (low_of_W live w (Or.inr k)) x db dw

theorem n_win (k : kindN s.val = true) (w : W s = true) : Won s.val.turn s 11 :=
  StructuralClasses.n_win s live (n_of_W live w k)

/-- N losses outside the long forms T1, T2 are within 10. -/
theorem n_loss (k : kindN s.val = true) (l : L s = true) (t : s.val ∉ orbits longLosses) :
    Won s.val.turn.other s 10 :=
  StructuralClasses.n_loss s live (n_of_L live l k) t

theorem e_win (k : kindE s.val = true) (w : W s = true) : Won s.val.turn s 11 :=
  StructuralClasses.e_win s live (e_of_W live w k)

theorem e_loss (k : kindE s.val = true) (l : L s = true) : Won s.val.turn.other s 12 :=
  StructuralClasses.e_loss s live (e_of_L live l k)

/-- Theorem DB-G for a win. -/
theorem dbg_W (w : W s = true) : Won s.val.turn s 12 :=
  StructuralClasses.dbg_win s live (W_sWin live w)

/-- Theorem DB-G for a loss. -/
theorem dbg_L (l : L s = true) : Won s.val.turn.other s 12 :=
  StructuralClasses.dbg_loss s live (L_sLoss live l)

end budgets

end Abalone.StructuralClassBridge
