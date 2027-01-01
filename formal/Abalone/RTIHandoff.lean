import Abalone.RTIGeometry
import AbstractGame.HandoffOrderTransfer

namespace Abalone.RTI
open AbstractGame

def height (x : State) : Nat :=
  match x.2 with | .active ref => ref.height | _ => 0

theorem source_facts {x : State} (h : Source x) :
    Rules.liveBoard x.1.val = true ∧ x.1.val.turn = .second ∧ height x = 1 ∧
      (Rules.successors x.1).all (checkReply x) = true := by
  have checked := source_checked h
  simp only [checkSource, Bool.and_eq_true, beq_iff_eq] at checked
  refine ⟨checked.1.1.1,checked.1.1.2,?_,checked.2⟩
  cases memory : x.2 <;> simp_all [height]

theorem reply_checked {x : State} (hx : Source x) {t : Rules.Position}
    (legal : Rules.game.Move x.1 t) : checkReply x t = true :=
  (List.all_eq_true.mp (source_facts hx).2.2.2) t legal.2

theorem spec_reply_checked {x : State} (hx : Source x) {t : Rules.Position}
    (legal : MoveSpec.Turn x.1.val t.val) : checkReply x t = true :=
  reply_checked hx ((RuleEquivalence.game_move_iff _ _).mpr legal)

theorem reply_live {x : State} (hx : Source x) {t : Rules.Position}
    (legal : Rules.game.Move x.1 t) : Rules.liveBoard t.val = true := by
  have h := reply_checked hx legal
  simp only [checkReply, Bool.and_eq_true] at h
  exact h.1

theorem reply_turn {x : State} (hx : Source x) {t : Rules.Position}
    (legal : Rules.game.Move x.1 t) : t.val.turn = .first := by
  have turn := Rules.move_turn legal
  change t.val.turn = x.1.val.turn.other at turn
  simpa only [(source_facts hx).2.1,Player.other] using turn

theorem handed_height {x : State} (h : handedHere x = true) : height x = 0 := by
  cases memory : x.2 <;> simp_all [handedHere,height]

theorem handed_exact {x : State} (h : handedHere x = true) :
    ∃ reason, x.2 = .handed reason x.1.val := by
  cases memory : x.2 <;> simp_all [handedHere]

def WinningNow (s : Rules.Position) : Prop :=
  s.val.turn = .first ∧ RMemory.immediate s.val = true ∧
    ∃ t, Rules.game.Move s t ∧ Rules.game.winner t = some .first

def Base (x : State) : Prop :=
  handedHere x = true ∧ (WinningNow x.1 ∨ Foundation x.1)

inductive Local : State → Prop where
  | gate {x : State} (source : Source x) : Local x
  | response {x : State} (source : Source x) (t : Rules.Position)
      (legal : Rules.game.Move x.1 t) (noW0 : RMemory.immediate t.val = false) :
      Local (stepped x t)

theorem source_active {x : State} (hx : Source x) : ∃ ref, x.2 = .active ref := by
  have positive := (source_facts hx).2.2.1
  cases memory : x.2 <;> simp_all [height]

theorem response_memory {x : State} (hx : Source x) {t : Rules.Position}
    (_legal : Rules.game.Move x.1 t) (noW0 : RMemory.immediate t.val = false) :
    (stepped x t).2 = x.2 := by
  obtain ⟨ref,memory⟩ := source_active hx
  change RMemory.update x.2 x.1.val t.val = x.2
  rw [memory]
  exact RMemory.gray_preserves_ref ref x.1.val t.val (source_facts hx).2.1 (by simp [noW0])

theorem local_height {x : State} (hx : Local x) : height x = 1 := by
  cases hx with
  | gate source => exact (source_facts source).2.2.1
  | response source t legal noW0 =>
    change (match (stepped _ t).2 with | .active ref => ref.height | _ => 0) = 1
    rw [response_memory source legal noW0]
    exact (source_facts source).2.2.1

theorem local_live {x : State} (hx : Local x) : RGame.extension.game.winner x = none := by
  cases hx with
  | gate source => exact Rules.live_board_no_winner _ (source_facts source).1
  | response source t legal _ => exact Rules.live_board_no_winner _ (reply_live source legal)

theorem immediate_base {x : State} (hx : Source x) {t : Rules.Position}
    (legal : Rules.game.Move x.1 t) (win : RMemory.immediate t.val = true) :
    Base (stepped x t) := by
  obtain ⟨ref,memory⟩ := source_active hx
  have updated : (stepped x t).2 = .handed .W0 t.val := by
    change RMemory.update x.2 x.1.val t.val = _
    rw [memory]
    exact RMemory.gray_winning_handoff _ _ _ (source_facts hx).2.1 (reply_turn hx legal) win
  refine ⟨?_,Or.inl ⟨reply_turn hx legal,win,?_⟩⟩
  · change (match (stepped x t).2 with | .handed _ entry => entry == t.val | _ => false) = true
    rw [updated]
    exact beq_self_eq_true _
  · have checked := reply_checked hx legal
    simp only [checkReply,win,ite_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at checked
    obtain ⟨u,member,winner⟩ := checked.2
    exact ⟨u,⟨Rules.live_board_no_winner _ checked.1,member⟩,winner⟩

theorem response_exists {x : State} (hx : Source x) {t : Rules.Position}
    (legal : Rules.game.Move x.1 t) (noW0 : RMemory.immediate t.val = false) :
    ∃ u, RGame.extension.game.Move (stepped x t) (stepped (stepped x t) u) ∧
      actionMatches (stepped x t) u = true ∧ Base (stepped (stepped x t) u) := by
  have checked := reply_checked hx legal
  simp only [checkReply,noW0,Bool.false_eq_true,ite_false,Bool.and_eq_true] at checked
  obtain ⟨u,member,result⟩ := List.any_eq_true.mp checked.2
  simp only [Bool.and_eq_true] at result
  obtain ⟨⟨action,foundation⟩,handed⟩ := result
  exact ⟨u,⟨⟨Rules.live_board_no_winner _ checked.1,member⟩,rfl⟩,action,
    handed,Or.inr (foundation_of_check foundation)⟩

theorem conditions : HandoffOrderConditions RGame.extension.game .first Local Base height where
  live _ hx := local_live hx
  positive _ hx := by rw [local_height hx]; decide
  own x hx turn := by
    cases hx with
    | gate source =>
      have gray : RGame.extension.game.turn x = .second := (source_facts source).2.1
      rw [gray] at turn
      contradiction
    | response source t legal noW0 =>
      obtain ⟨u,step,_,base⟩ := response_exists source legal noW0
      exact ⟨_,step,Or.inl base⟩
  opponent x y hx turn legal := by
    cases hx with
    | gate source =>
      have eq : y = stepped x y.1 := Prod.ext rfl legal.2
      have boardLegal := legal.1
      rw [eq]
      by_cases win : RMemory.immediate y.1.val = true
      · exact Or.inl (immediate_base source boardLegal win)
      · have noW0 : RMemory.immediate y.1.val = false := Bool.eq_false_iff.mpr win
        exact Or.inr ⟨Local.response source y.1 boardLegal noW0,
          reply_turn source boardLegal,by
            rw [local_height (Local.response source y.1 boardLegal noW0),
              (source_facts source).2.2.1]
            exact Nat.le_refl 1⟩
    | response source t boardLegal noW0 =>
      exact False.elim (turn (reply_turn source boardLegal))

/-- Its base hypothesis is an independent occupancy contract. It does not
assert that BASE controller metadata establishes nonloss. -/
theorem nonloss_of_foundations {x : State} (source : Source x)
    (bases : ∀ b : {x // Base x}, Nonloss RGame.extension.game .first b.val) :
    Nonloss Rules.game .first x.1 :=
  RGame.extension.ho_nonloss_lower conditions bases (Local.gate source)

theorem gate_rank {x : State} (source : Source x) :
    phaseRank RGame.extension.game .first height x = 2 := by
  have turn : RGame.extension.game.turn x ≠ .first := by
    change x.1.val.turn ≠ .first
    rw [(source_facts source).2.1]
    decide
  rw [phaseRank_opponent turn,(source_facts source).2.2.1]

theorem exists_handoff_by_two {x : State} (source : Source x)
    (bases : {x // Base x} → Strategy RGame.extension.game .first) :
    ∃ j, j ≤ 2 ∧ ∃ b : {x // Base x},
      Reach (handoffStrategy conditions.rankConditions.region bases x) x j
        (.base b (bases b).init) b.val := by
  have result := fr_exists_target_entry conditions.rankConditions.region
    conditions.rankConditions.ranked bases (Local.gate source)
  simpa only [gate_rank source] using result

end Abalone.RTI
