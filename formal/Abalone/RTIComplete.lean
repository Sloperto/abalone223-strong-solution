import Abalone.RTIHandoff
import AbstractGame.MemoryLift

namespace Abalone.RTI
open AbstractGame

/-- A general, independent one-ply winning foundation, using its actual legal
winning move. W0 is live until that move, rather than a terminal label. -/
noncomputable def winningRegion (s : Rules.Position) (w : WinningNow s) :
    RegionData Rules.game .first (fun t => t = s) XFoundation.Won where
  live t eq := by
    subst t
    exact w.2.2.choose_spec.1.1
  own t eq _ := by
    subst t
    obtain ⟨u,legal,win⟩ := w.2.2
    exact ⟨u,legal,Or.inr win⟩
  opponent t u eq other _ := by
    subst t
    exact False.elim (other w.1)

theorem winning_nonloss (s : Rules.Position) (w : WinningNow s) : Nonloss Rules.game .first s :=
  nl_nonloss (winningRegion s w)
    (fun b => ⟨XFoundation.terminalBases b,XFoundation.terminalBases_safe b⟩) rfl

theorem base_nonloss_of_missing
    (missing : ∀ s : Rules.Position, MissingFoundation s → Nonloss Rules.game .first s)
    (b : {x // Base x}) : Nonloss RGame.extension.game .first b.val := by
  rcases b.property.2 with win | old | new
  · exact RGame.extension.nonloss_lift (winning_nonloss b.val.1 win) b.val.2
  · exact RGame.extension.nonloss_lift (XFoundation.nonloss old) b.val.2
  · exact RGame.extension.nonloss_lift (missing b.val.1 new) b.val.2

theorem nonloss_of_missing {x : State} (source : Source x)
    (missing : ∀ s : Rules.Position, MissingFoundation s → Nonloss Rules.game .first s) :
    Nonloss Rules.game .first x.1 :=
  nonloss_of_foundations source (base_nonloss_of_missing missing)

def NamedResponse (x y : State) : Prop := actionMatches x y.1 = true

theorem exists_named_response {x : State} (hx : Local x)
    (turn : RGame.extension.game.turn x = .first) :
    ∃ y, RGame.extension.game.Move x y ∧ Base y ∧ NamedResponse x y := by
  cases hx with
  | gate source =>
    have gray : RGame.extension.game.turn x = .second := (source_facts source).2.1
    rw [gray] at turn
    contradiction
  | response source t legal noW0 =>
    obtain ⟨u,step,action,base⟩ := response_exists source legal noW0
    exact ⟨_,step,base,action⟩

noncomputable def selected (x : State) (hx : Local x)
    (turn : RGame.extension.game.turn x = .first) :
    {y // RGame.extension.game.Move x y ∧ Base y ∧ NamedResponse x y} :=
  ⟨Classical.choose (exists_named_response hx turn),
    Classical.choose_spec (exists_named_response hx turn)⟩

noncomputable def region : RegionData RGame.extension.game .first Local Base where
  live _ hx := local_live hx
  own x hx turn :=
    ⟨(selected x hx turn).val,(selected x hx turn).property.1,
      Or.inr (selected x hx turn).property.2.1⟩
  opponent x y hx turn legal :=
    (conditions.opponent x y hx turn legal).elim Or.inr (fun h => Or.inl h.1)
  selection x hx turn :=
    ⟨(selected x hx turn).val,(selected x hx turn).property.1,
      Or.inr (selected x hx turn).property.2.1⟩

theorem selected_spec {x : State} (hx : Local x)
    (turn : RGame.extension.game.turn x = .first) :
    Base (region.move x) ∧ NamedResponse x (region.move x) := by
  classical
  simpa only [RegionData.move,dite_eq_left hx,dite_eq_left turn,region] using
    (selected x hx turn).property.2

theorem selected_controller_step {x : State} (hx : Local x)
    (turn : RGame.extension.game.turn x = .first) :
    ∃ act, RMemory.decision x.2 x.1.val = .response act ∧
      Rules.game.Move x.1 (region.move x).1 ∧
      (region.move x).1.val.black = CellSet.ofFunction (fun cell =>
        (x.1.val.black.has cell && !act.origin.has cell) || act.target.has cell) ∧
      (region.move x).1.val.gray = x.1.val.gray ∧
      (region.move x).2 = RMemory.update x.2 x.1.val (region.move x).1.val := by
  have action := (selected_spec hx turn).2
  have legal := region.move_legal x (local_live hx) turn
  unfold NamedResponse actionMatches at action
  cases decision : RMemory.decision x.2 x.1.val with
  | response act =>
    rw [decision] at action
    simp only [Bool.and_eq_true,beq_iff_eq] at action
    exact ⟨act,rfl,legal.1,action.1,action.2,legal.2⟩
  | source | handoff _ _ | wait | invalid => simp only [decision,Bool.false_eq_true] at action

theorem ranked : RankData region (phaseRank RGame.extension.game .first height) := by
  refine ⟨conditions.rankConditions.positive,?_⟩
  intro x y hx legal follows notBase
  by_cases turn : RGame.extension.game.turn x = .first
  · exact False.elim (notBase ((follows turn) ▸ (selected_spec hx turn).1))
  · exact ((conditions.rankConditions.opponent x y hx turn legal).resolve_left notBase).2

theorem named_exists_handoff_by_two {x : State} (source : Source x)
    (bases : {x // Base x} → Strategy RGame.extension.game .first) :
    ∃ j, j ≤ 2 ∧ ∃ b : {x // Base x},
      Reach (handoffStrategy region bases x) x j (.base b (bases b).init) b.val := by
  have result := fr_exists_target_entry region ranked bases (Local.gate source)
  simpa only [gate_rank source] using result

/-- Both the prescribed response and its actual R update are part of this
strategy; the missing premise concerns only independent foundation safety. -/
theorem named_nonloss_of_missing {x : State} (source : Source x)
    (missing : ∀ s : Rules.Position, MissingFoundation s → Nonloss Rules.game .first s) :
    Nonloss Rules.game .first x.1 :=
  RGame.extension.nonloss_lower
    (nl_nonloss region (base_nonloss_of_missing missing) (Local.gate source))

end Abalone.RTI
