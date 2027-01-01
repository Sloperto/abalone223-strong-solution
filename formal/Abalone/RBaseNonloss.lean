import Abalone.RBaseCertificate
import Abalone.RBaseAdmission

/-! A genuine NL strategy, with only Black winning terminals as external
bases. All infinite compatible plays remain safe, so no termination is assumed. -/
namespace Abalone.RFoundation
open AbstractGame

def SafeRegion (s : Rules.Position) : Prop := admitted s.val = true
def Won (s : Rules.Position) : Prop := Rules.game.winner s = some .first

theorem checked_board {s : Board} (h : admitted s = true) : checkBoard s = true := by
  obtain ⟨black, triple, member⟩ := admitted_cover h
  exact (List.all_eq_true.mp (checked_family black triple)) s member

theorem own_preferred (s : Rules.Position) (h : SafeRegion s) (turn : Rules.game.turn s = .first) :
    ∃ t, Rules.game.Move s t ∧ preferred s.val t = true := by
  have hs : admitted s.val = true := h
  have checked := checked_board hs
  have first : (s.val.turn == .first) = true := by
    have own : s.val.turn = .first := turn
    rw [own]
    rfl
  simp only [checkBoard, dite_eq_left hs, ite_eq_left first] at checked
  change (Rules.successors s).any (preferred s.val) = true at checked
  obtain ⟨t, member, choice⟩ := List.any_eq_true.mp checked
  exact ⟨t, ⟨Rules.live_board_no_winner s.val (admitted_live h), member⟩, choice⟩

theorem preferred_target {s : Board} {t : Rules.Position} (h : preferred s t = true) :
    Won t ∨ SafeRegion t := by
  change Rules.winner t = some .first ∨ admitted t.val = true
  unfold preferred at h
  split at h
  · exact Or.inl (by simpa only [beq_iff_eq] using h)
  · simpa only [Bool.or_eq_true, beq_iff_eq] using h

theorem opponent_closed {s t : Rules.Position} (h : SafeRegion s)
    (turn : Rules.game.turn s ≠ .first) (legal : Rules.game.Move s t) :
    Won t ∨ SafeRegion t := by
  have hs : admitted s.val = true := h
  have checked := checked_board hs
  have notFirst : ¬ (s.val.turn == .first) = true := by
    have other : s.val.turn ≠ .first := turn
    simpa only [beq_iff_eq] using other
  simp only [checkBoard, dite_eq_left hs, ite_eq_right notFirst] at checked
  change (Rules.successors s).all (fun u => Rules.winner u == some .first || admitted u.val) = true at checked
  have result := (List.all_eq_true.mp checked) t legal.2
  change Rules.winner t = some .first ∨ admitted t.val = true
  simpa only [Bool.or_eq_true, beq_iff_eq] using result

noncomputable def selection (s : Rules.Position) (h : SafeRegion s) (turn : Rules.game.turn s = .first) :
    {t // Rules.game.Move s t ∧ preferred s.val t = true} :=
  ⟨Classical.choose (own_preferred s h turn), Classical.choose_spec (own_preferred s h turn)⟩

noncomputable def region : RegionData Rules.game .first SafeRegion Won where
  live s h := Rules.live_board_no_winner s.val (admitted_live h)
  own s h turn :=
    ⟨(selection s h turn).val, (selection s h turn).property.1,
      (preferred_target (selection s h turn).property.2).elim Or.inr Or.inl⟩
  opponent _ _ h turn legal := (opponent_closed h turn legal).elim Or.inr Or.inl
  selection s h turn :=
    ⟨(selection s h turn).val, (selection s h turn).property.1,
      (preferred_target (selection s h turn).property.2).elim Or.inr Or.inl⟩

theorem selected_preferred {s : Rules.Position} (h : SafeRegion s) (turn : Rules.game.turn s = .first) :
    preferred s.val (region.move s) = true := by
  classical
  simpa only [RegionData.move, dite_eq_left h, dite_eq_left turn, region] using
    (selection s h turn).property.2

/-- In particular, a W0 foundation executes a real winning move; it is not
treated as an already terminated state by the invariant. -/
theorem selected_immediate_wins {s : Rules.Position} (h : SafeRegion s)
    (turn : Rules.game.turn s = .first) (immediate : RMemory.immediate s.val = true) :
    Rules.game.Move s (region.move s) ∧ Rules.game.winner (region.move s) = some .first := by
  refine ⟨region.move_legal s (region.live s h) turn, ?_⟩
  have preferred := selected_preferred h turn
  change Rules.winner (region.move s) = some .first
  simpa only [RFoundation.preferred, immediate, ite_true, beq_iff_eq] using preferred

noncomputable def terminalBases (_ : {s // Won s}) : Strategy Rules.game .first :=
  defaultStrategy Rules.game .first

theorem terminalBases_safe (b : {s // Won s}) : SafeFrom (terminalBases b) b.val := by
  intro n memory t reach
  have winner : Rules.game.winner t = some .first := by
    induction reach with
    | root => exact b.property
    | step _ legal _ ih =>
      have live := Rules.game.move_live legal
      rw [ih] at live
      contradiction
  rw [winner]
  decide

noncomputable def strategy (start : Rules.Position) : Strategy Rules.game .first :=
  handoffStrategy region terminalBases start

theorem strategy_safe {s : Rules.Position} (h : SafeRegion s) : SafeFrom (strategy s) s :=
  handoff_safe region terminalBases terminalBases_safe h

theorem strategy_first_choice {s : Rules.Position} (h : SafeRegion s) :
    (strategy s).choose (strategy s).init s = region.move s := by
  have notWon : ¬ Won s := by
    intro win
    have live := region.live s h
    rw [win] at live
    contradiction
  simp only [strategy, handoffStrategy, enterBase, dite_eq_right notWon]

theorem strategy_immediate_wins {s : Rules.Position} (h : SafeRegion s)
    (turn : Rules.game.turn s = .first) (immediate : RMemory.immediate s.val = true) :
    Rules.game.Move s ((strategy s).choose (strategy s).init s) ∧
      Rules.game.winner ((strategy s).choose (strategy s).init s) = some .first := by
  rw [strategy_first_choice h]
  exact selected_immediate_wins h turn immediate

/-- All region assumptions are proved above. The only bases are actual Black
winning terminals. This exposes the concrete composed safety strategy. -/
theorem nonloss {s : Rules.Position} (h : SafeRegion s) : Nonloss Rules.game .first s :=
  ⟨strategy s, strategy_safe h⟩

end Abalone.RFoundation
