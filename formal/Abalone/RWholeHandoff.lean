import Abalone.REntryCertificate
import Abalone.RGateComplete

/-! Glue the original R source, its actual first ply and the saved-gate
strategy. A successful classifier is not the definition of R. The initial
source choice is any certified legal gate entry, not a claim of identity
with the old Python source selector. Saved-gate responses remain named. -/
namespace Abalone.RWhole
open AbstractGame
abbrev State := RGate.State

def Initial (x : State) : Prop :=
  RSource.Source x.1 ∧ RMemory.initialMemory x.1.val = .pending ∧ x.2 = .pending
def Local (x : State) : Prop := RGate.Local x ∨ Initial x
abbrev Base := RGate.Base

noncomputable def rank : State → Nat :=
  entryRank RGame.extension.game .first RGate.height Initial 3

theorem initial_live {x : State} (h : Initial x) : RGame.extension.game.winner x = none :=
  RSource.source_live h.1

theorem initial_turn {x : State} (h : Initial x) : RGame.extension.game.turn x = .first :=
  RSource.source_turn h.1

theorem disjoint {x : State} (h : RGate.Local x) : ¬ Initial x := by
  intro initial
  have positive := RGate.local_positive h
  have zero : RGate.height x = 0 := by simp only [RGate.height, initial.2.2]
  omega

theorem rank_local {x : State} (h : RGate.Local x) :
    rank x = phaseRank RGame.extension.game .first RGate.height x := by
  classical
  exact ite_eq_right (disjoint h)

theorem rank_initial {x : State} (h : Initial x) : rank x = 7 :=
  entryRank_initial h

theorem entry_exists {x : State} (initial : Initial x) :
    ∃ y, RGame.extension.game.Move x y ∧
      (Base y ∨ (RGate.Source y ∧ RGate.height y ≤ 3)) := by
  have source : RSource.admitted x.1.val = true := initial.1
  have live := RSource.admitted_live source
  have checked := REntry.checked_board source
  simp only [REntry.checkBoard, dite_eq_left live, initial.2.1,
    beq_self_eq_true, ite_true, source, Bool.not_true, Bool.or_false] at checked
  change (Rules.successors x.1).any REntry.hasGate = true at checked
  obtain ⟨t,member,target⟩ := List.any_eq_true.mp checked
  simp only [REntry.hasGate,Bool.and_eq_true] at target
  have boardLegal : Rules.game.Move x.1 t := ⟨RSource.source_live initial.1,member⟩
  have memory : (RGate.stepped x t).2 = RMemory.enterActual t.val := by
    change RMemory.update x.2 x.1.val t.val = _
    rw [initial.2.2]
    exact RMemory.pending_reclassifies_actual _ _ (RSource.source_turn initial.1)
  have eq : RGate.stepped x t = (t,RMemory.enterActual t.val) := Prod.ext rfl memory
  refine ⟨RGate.stepped x t,⟨boardLegal,rfl⟩,?_⟩
  rw [eq]
  cases found : RMemory.gate t.val with
  | none => simp only [found,Option.isSome_none,Bool.false_eq_true,and_false] at target
  | some ref =>
    have bound : ref.height < 4 := by
      have le := RControllerCover.gate_height_bound found
      omega
    have targetCheck : RGate.targetCheck (fun _ => true) 4 t = true := by
      simp only [RGate.targetCheck,target.1,Bool.true_and,found]
      by_cases base : ref.kind = .BASE
      · simp only [base,beq_self_eq_true,ite_true]
      · simp only [beq_iff_eq,base,ite_false,decide_eq_true_eq]
        exact bound
    exact (RGate.target_checked targetCheck).imp_right (fun h => ⟨h.1,by omega⟩)

theorem local_live {x : State} (h : Local x) : RGame.extension.game.winner x = none :=
  h.elim RGate.local_live initial_live

theorem positive {x : State} (h : Local x) : 0 < rank x := by
  rcases h with gate | initial
  · rw [rank_local gate]
    exact phaseRank_positive (RGate.local_positive gate)
  · rw [rank_initial initial]
    decide

def OwnCertificate (x y : State) : Prop :=
  RGame.extension.game.Move x y ∧ (Base y ∨ (Local y ∧ rank y < rank x)) ∧
    (Initial x ∨ RGate.NamedResponse x y)

theorem exists_own_certificate {x : State} (h : Local x)
    (turn : RGame.extension.game.turn x = .first) : ∃ y, OwnCertificate x y := by
  classical
  by_cases initial : Initial x
  · obtain ⟨y,legal,target⟩ := entry_exists initial
    refine ⟨y,legal,target.imp_right ?_,Or.inl initial⟩
    rintro ⟨source,bound⟩
    have inside := RGate.Local.gate source
    refine ⟨Or.inl inside,?_⟩
    rw [rank_local inside,rank_initial initial]
    have gray : RGame.extension.game.turn y ≠ .first := by
      change y.1.val.turn ≠ .first
      rw [RGate.source_turn source]
      decide
    rw [phaseRank_opponent gray]
    omega
  · have inside := h.resolve_right initial
    have selected := RGate.selected_spec inside turn
    have legal := RGate.region.move_legal x (RGate.local_live inside) turn
    refine ⟨RGate.region.move x,legal,selected.2.imp_right ?_,Or.inr selected.1⟩
    rintro ⟨next,opposite,lower⟩
    refine ⟨Or.inl next,?_⟩
    rw [rank_local next,rank_local inside,phaseRank_opponent opposite,phaseRank_own turn]
    have height := RGate.local_positive inside
    omega

noncomputable def selected (x : State) (h : Local x)
    (turn : RGame.extension.game.turn x = .first) : {y // OwnCertificate x y} :=
  ⟨Classical.choose (exists_own_certificate h turn),
    Classical.choose_spec (exists_own_certificate h turn)⟩

theorem opponent_closed {x y : State} (h : Local x)
    (turn : RGame.extension.game.turn x ≠ .first) (legal : RGame.extension.game.Move x y) :
    Base y ∨ (Local y ∧ rank y < rank x) := by
  rcases h with inside | initial
  · refine (RGate.conditions.rankConditions.opponent x y inside turn legal).imp_right ?_
    rintro ⟨next,lower⟩
    exact ⟨Or.inl next,by simpa only [rank_local next,rank_local inside] using lower⟩
  · exact False.elim (turn (initial_turn initial))

noncomputable def region : RegionData RGame.extension.game .first Local Base where
  live _ h := local_live h
  own x h turn := ⟨(selected x h turn).val,(selected x h turn).property.1,
    (selected x h turn).property.2.1.elim Or.inr (fun h => Or.inl h.1)⟩
  opponent _ _ h turn legal :=
    (opponent_closed h turn legal).elim Or.inr (fun h => Or.inl h.1)
  selection x h turn := ⟨(selected x h turn).val,(selected x h turn).property.1,
    (selected x h turn).property.2.1.elim Or.inr (fun h => Or.inl h.1)⟩

theorem selected_spec {x : State} (h : Local x) (turn : RGame.extension.game.turn x = .first) :
    OwnCertificate x (region.move x) := by
  classical
  simpa only [RegionData.move,dite_eq_left h,dite_eq_left turn,region] using
    (selected x h turn).property

theorem ranked : RankData region rank := by
  refine ⟨fun _ h => positive h,?_⟩
  intro x y h legal follows notBase
  by_cases turn : RGame.extension.game.turn x = .first
  · have picked := (selected_spec h turn).2.1
    rw [follows turn] at picked
    exact (picked.resolve_left notBase).2
  · exact ((opponent_closed h turn legal).resolve_left notBase).2

theorem initial_or_handed (s : Board) (turn : s.turn = .first) :
    RMemory.initialMemory s = .pending ∨
      ∃ reason, RMemory.initialMemory s = .handed reason s := by
  simp only [RMemory.initialMemory,turn,bne_self_eq_false,Bool.false_eq_true,ite_false]
  split
  · exact Or.inr ⟨.W0,rfl⟩
  · split
    · exact Or.inr ⟨.W1,rfl⟩
    · split
      · exact Or.inr ⟨.ROBUST,rfl⟩
      · exact Or.inl rfl

theorem source_initial_cases {s : Rules.Position} (source : RSource.Source s) :
    Initial (s,RGame.initialMemory s) ∨ Base (s,RGame.initialMemory s) := by
  rcases initial_or_handed s.val (RSource.source_turn source) with pending | ⟨reason,handed⟩
  · exact Or.inl ⟨source,pending,pending⟩
  · refine Or.inr ⟨?_,Or.inr (RFoundation.initial_handed_admitted (RSource.admitted_live source) handed)⟩
    change RGate.handedHere (s,RMemory.initialMemory s.val) = true
    simp only [RGate.handedHere,handed,beq_self_eq_true]

end Abalone.RWhole
