import Abalone.RGateCertificate
import Abalone.RBaseAdmission
import AbstractGame.HandoffOrderTransfer

/-! Actual all-gate HO conditions. Every Gray legal reply is retained; Black
uses its saved-reference response. BASE safety is an independent occupancy
contract, never inferred from the numeric height alone. -/
namespace Abalone.RGate
open AbstractGame

def WinningNow (s : Rules.Position) : Prop :=
  s.val.turn = .first ∧ RMemory.immediate s.val = true ∧
    ∃ t, Rules.game.Move s t ∧ Rules.game.winner t = some .first

def Base (x : State) : Prop :=
  handedHere x = true ∧ (WinningNow x.1 ∨ RFoundation.admitted x.1.val = true)

inductive Local : State → Prop where
  | gate {x : State} (source : Source x) : Local x
  | response {x : State} (source : Source x) (t : Rules.Position)
      (legal : Rules.game.Move x.1 t) (noW0 : RMemory.immediate t.val = false) :
      Local (stepped x t)

def NamedResponse (x y : State) : Prop :=
  ∃ ref, x.2 = .active ref ∧ actionMatches ref x.1.val y.1.val = true

theorem source_opponent {x : State} (h : Source x) :
    RGame.extension.game.turn x ≠ .first := by
  change x.1.val.turn ≠ .first
  rw [source_turn h]
  decide

theorem source_checked {x : State} (h : Source x) :
    checkSource (fun _ => true) x = true := by
  obtain ⟨shape,sym,member⟩ := source_cover h
  exact (List.all_eq_true.mp (checked_all shape sym)) x member

theorem reply_checked {x : State} (h : Source x) {t : Rules.Position}
    (legal : Rules.game.Move x.1 t) : checkReply (fun _ => true) x t = true := by
  have checked := source_checked h
  simp only [checkSource,Bool.and_eq_true] at checked
  exact (List.all_eq_true.mp checked.2) t legal.2

theorem reply_live {x : State} (h : Source x) {t : Rules.Position}
    (legal : Rules.game.Move x.1 t) : Rules.liveBoard t.val = true := by
  have checked := reply_checked h legal
  simp only [checkReply,Bool.and_eq_true] at checked
  exact checked.1

theorem response_height {x : State} (h : Source x) {t : Rules.Position}
    (legal : Rules.game.Move x.1 t) (noW0 : RMemory.immediate t.val = false) :
    height (stepped x t) = height x := by
  unfold height
  rw [response_memory h legal noW0]

theorem local_positive {x : State} (h : Local x) : 0 < height x := by
  cases h with
  | gate source => exact source_positive source
  | response source t legal noW0 =>
    rw [response_height source legal noW0]
    exact source_positive source

theorem local_live {x : State} (h : Local x) : RGame.extension.game.winner x = none := by
  cases h with
  | gate source => exact source_live source
  | response source t legal _ => exact Rules.live_board_no_winner _ (reply_live source legal)

theorem local_height_le_three {x : State} (h : Local x) : height x ≤ 3 := by
  cases h with
  | gate source => exact source_height_le_three source
  | response source t legal noW0 =>
    rw [response_height source legal noW0]
    exact source_height_le_three source

theorem immediate_base {x : State} (h : Source x) {t : Rules.Position}
    (legal : Rules.game.Move x.1 t) (win : RMemory.immediate t.val = true) :
    Base (stepped x t) := by
  obtain ⟨ref,_,_,memory⟩ := h.2
  have updated : (stepped x t).2 = .handed .W0 t.val := by
    change RMemory.update x.2 x.1.val t.val = _
    rw [memory]
    exact RMemory.gray_winning_handoff _ _ _ (source_turn h) (response_turn h legal) win
  refine ⟨?_,Or.inl ⟨response_turn h legal,win,?_⟩⟩
  · change (match (stepped x t).2 with | .handed _ entry => entry == t.val | _ => false) = true
    rw [updated]
    exact beq_self_eq_true _
  · have checked := reply_checked h legal
    simp only [checkReply,win,ite_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at checked
    obtain ⟨u,member,winner⟩ := checked.2
    exact ⟨u,⟨Rules.live_board_no_winner _ checked.1,member⟩,winner⟩

theorem target_checked {oldHeight : Nat} {t : Rules.Position}
    (checked : targetCheck (fun _ => true) oldHeight t = true) :
    (Base (t,RMemory.enterActual t.val)) ∨
      (Source (t,RMemory.enterActual t.val) ∧ height (t,RMemory.enterActual t.val) < oldHeight) := by
  simp only [targetCheck,Bool.and_eq_true] at checked
  obtain ⟨live,checked⟩ := checked
  cases found : RMemory.gate t.val with
  | none => simp only [found,Bool.false_eq_true] at checked
  | some ref =>
    simp only [found] at checked
    by_cases base : ref.kind = .BASE
    · left
      have entered : RMemory.enterActual t.val = .handed (.BASE ref) t.val := by
        simp only [RMemory.enterActual,found,base,beq_self_eq_true,ite_true]
      refine ⟨?_,Or.inr (RFoundation.gate_base_admitted live found base)⟩
      simp only [handedHere,entered,beq_self_eq_true]
    · right
      have entered : RMemory.enterActual t.val = .active ref := by
        simp only [RMemory.enterActual,found,beq_iff_eq,base,ite_false]
      have lower : ref.height < oldHeight := by
        simpa only [beq_iff_eq,base,ite_false,decide_eq_true_eq] using checked
      refine ⟨⟨live,ref,found,base,entered⟩,?_⟩
      simpa only [height,entered] using lower

theorem response_exists {x : State} (h : Source x) {t : Rules.Position}
    (legal : Rules.game.Move x.1 t) (noW0 : RMemory.immediate t.val = false) :
    ∃ u : Rules.Position,
      RGame.extension.game.Move (stepped x t) (stepped (stepped x t) u) ∧
      NamedResponse (stepped x t) (stepped (stepped x t) u) ∧
      (Base (stepped (stepped x t) u) ∨
        (Source (stepped (stepped x t) u) ∧ height (stepped (stepped x t) u) < height x)) := by
  obtain ⟨ref,_,_,memory⟩ := h.2
  have checked := reply_checked h legal
  simp only [checkReply,noW0,Bool.false_eq_true,ite_false,Bool.and_eq_true,memory] at checked
  obtain ⟨u,member,result⟩ := List.any_eq_true.mp checked.2
  simp only [Bool.and_eq_true] at result
  obtain ⟨action,target⟩ := result
  have replyMemory : (stepped x t).2 = .active ref := (response_memory h legal noW0).trans memory
  have targetMemory : (stepped (stepped x t) u).2 = RMemory.enterActual u.val := by
    change RMemory.update (stepped x t).2 t.val u.val = _
    rw [replyMemory]
    exact RMemory.black_reclassifies_actual ref _ _ (response_turn h legal)
  have targetState : stepped (stepped x t) u = (u,RMemory.enterActual u.val) :=
    Prod.ext rfl targetMemory
  refine ⟨u,⟨⟨Rules.live_board_no_winner _ checked.1,member⟩,rfl⟩,
    ⟨ref,replyMemory,action⟩,?_⟩
  rw [targetState]
  have oldHeight : height x = ref.height := by simp only [height,memory]
  rw [oldHeight]
  exact target_checked target

theorem conditions : HandoffOrderConditions RGame.extension.game .first Local Base height where
  live _ h := local_live h
  positive _ h := local_positive h
  own x hx turn := by
    cases hx with
    | gate source =>
      have gray : RGame.extension.game.turn x = .second := source_turn source
      rw [gray] at turn
      contradiction
    | response source t legal noW0 =>
      obtain ⟨u,step,_,target⟩ := response_exists source legal noW0
      refine ⟨_,step,target.imp_right ?_⟩
      rintro ⟨newSource,lower⟩
      exact ⟨Local.gate newSource,source_opponent newSource,
        by simpa only [response_height source legal noW0] using lower⟩
  opponent x y hx turn legal := by
    cases hx with
    | gate source =>
      have eq : y = stepped x y.1 := Prod.ext rfl legal.2
      have boardLegal := legal.1
      rw [eq]
      by_cases win : RMemory.immediate y.1.val = true
      · exact Or.inl (immediate_base source boardLegal win)
      · have noW0 : RMemory.immediate y.1.val = false := Bool.eq_false_iff.mpr win
        exact Or.inr ⟨Local.response source y.1 boardLegal noW0,response_turn source boardLegal,
          by rw [response_height source boardLegal noW0]; exact Nat.le_refl _⟩
    | response source t boardLegal _ =>
      exact False.elim (turn (response_turn source boardLegal))

theorem exists_named_response {x : State} (h : Local x)
    (turn : RGame.extension.game.turn x = .first) :
    ∃ y, RGame.extension.game.Move x y ∧ NamedResponse x y ∧
      (Base y ∨ (Local y ∧ RGame.extension.game.turn y ≠ .first ∧ height y < height x)) := by
  cases h with
  | gate source =>
    have gray : RGame.extension.game.turn x = .second := source_turn source
    rw [gray] at turn
    contradiction
  | response source t legal noW0 =>
    obtain ⟨u,step,named,target⟩ := response_exists source legal noW0
    refine ⟨_,step,named,target.imp_right ?_⟩
    rintro ⟨newSource,lower⟩
    exact ⟨Local.gate newSource,source_opponent newSource,
      by simpa only [response_height source legal noW0] using lower⟩

noncomputable def selected (x : State) (h : Local x)
    (turn : RGame.extension.game.turn x = .first) :=
  Classical.choose (exists_named_response h turn)

noncomputable def region : RegionData RGame.extension.game .first Local Base where
  live _ hx := local_live hx
  own x hx turn := by
    obtain ⟨y,legal,_,target⟩ := exists_named_response hx turn
    exact ⟨y,legal,target.elim Or.inr (fun h => Or.inl h.1)⟩
  opponent x y hx turn legal :=
    (conditions.opponent x y hx turn legal).elim Or.inr (fun h => Or.inl h.1)
  selection x hx turn :=
    ⟨selected x hx turn,(Classical.choose_spec (exists_named_response hx turn)).1,
      (Classical.choose_spec (exists_named_response hx turn)).2.2.elim Or.inr (fun h => Or.inl h.1)⟩

theorem selected_spec {x : State} (h : Local x)
    (turn : RGame.extension.game.turn x = .first) :
    NamedResponse x (region.move x) ∧
      (Base (region.move x) ∨ (Local (region.move x) ∧
        RGame.extension.game.turn (region.move x) ≠ .first ∧ height (region.move x) < height x)) := by
  classical
  simpa only [RegionData.move,dite_eq_left h,dite_eq_left turn,region,selected] using
    (Classical.choose_spec (exists_named_response h turn)).2

theorem ranked : RankData region (phaseRank RGame.extension.game .first height) := by
  refine ⟨conditions.rankConditions.positive,?_⟩
  intro x y hx legal follows notBase
  by_cases turn : RGame.extension.game.turn x = .first
  · have picked := ((selected_spec hx turn).2).resolve_left (by
      intro base
      exact notBase ((follows turn) ▸ base))
    rw [follows turn] at picked
    rw [phaseRank_own turn,phaseRank_opponent picked.2.1]
    have positive := local_positive hx
    have lower := picked.2.2
    omega
  · exact ((conditions.rankConditions.opponent x y hx turn legal).resolve_left notBase).2

theorem gate_rank_le_six {x : State} (h : Source x) :
    phaseRank RGame.extension.game .first height x ≤ 6 := by
  have gray : RGame.extension.game.turn x ≠ .first := source_opponent h
  rw [phaseRank_opponent gray]
  have bound := source_height_le_three h
  omega

theorem handoff_by_rank {x : State} (h : Local x)
    (bases : {x // Base x} → Strategy RGame.extension.game .first)
    {n : Nat} {memory : HandoffMemory Base bases} {y : State}
    (reach : Reach (handoffStrategy region bases x) x n memory y)
    (elapsed : phaseRank RGame.extension.game .first height x ≤ n) :
    ∃ b m, memory = HandoffMemory.base b m :=
  fr_handoff_by_rank region ranked bases h reach elapsed

end Abalone.RGate
