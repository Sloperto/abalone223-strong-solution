import Abalone.RXGeometry
import AbstractGame.HandoffOrderTransfer

/-! An actual X-gate HO instance, plus a RegionData whose chosen own move
is the named controller response. Base nonloss certificates remain explicit. -/
namespace Abalone.RX
open AbstractGame

inductive Local : State → Prop where
  | gate (sym : Frame4) : Local (gateState sym)
  | response (sym : Frame4) (kind : ReplyKind) : Local (replyState sym kind)

inductive Base : State → Prop where
  | immediate (sym : Frame4) (t : Rules.Position)
      (legal : Rules.game.Move (source sym) t) (win : RMemory.immediate t.val = true) :
      Base (t, .handed .W0 t.val)
  | supported (sym : Frame4) (kind : ReplyKind) : Base (targetState sym kind)

def height (x : State) : Nat :=
  match x.2 with
  | .active saved => saved.height
  | _ => 0

theorem local_height {x : State} (hx : Local x) : height x = 1 := by
  cases hx <;> rfl

theorem base_height {x : State} (hx : Base x) : height x = 0 := by
  cases hx with
  | immediate _ _ _ _ => rfl
  | supported sym kind =>
    change height (targetState sym kind) = 0
    unfold height
    rw [(supported_target sym kind).2.2]

theorem local_live {x : State} (hx : Local x) : RGame.extension.game.winner x = none := by
  cases hx with
  | gate sym => exact source_live sym
  | response sym kind => exact reply_live sym kind

theorem local_not_base {x : State} (hx : Local x) : ¬ Base x := by
  intro hb
  have one := local_height hx
  have zero := base_height hb
  omega

theorem base_live {x : State} (hx : Base x) : RGame.extension.game.winner x = none := by
  cases hx with
  | immediate sym t legal _ => exact Rules.live_board_no_winner t.val (gray_live sym legal)
  | supported sym kind => exact (supported_target sym kind).1

theorem base_memory_is_handed {x : State} (hx : Base x) :
    ∃ reason, x.2 = RMemory.Memory.handed reason x.1.val := by
  cases hx with
  | immediate _ _ _ _ => exact ⟨.W0, rfl⟩
  | supported sym kind => exact ⟨_, (supported_target sym kind).2.2⟩

/-- Numeric height zero alone is not a base certificate on arbitrary memories. -/
theorem invalid_not_base (s : Rules.Position) : ¬ Base (s, .invalid) := by
  intro hb
  obtain ⟨reason, impossible⟩ := base_memory_is_handed hb
  cases impossible

theorem pending_not_base (s : Rules.Position) : ¬ Base (s, .pending) := by
  intro hb
  obtain ⟨reason, impossible⟩ := base_memory_is_handed hb
  cases impossible

theorem response_step (sym : Frame4) (kind : ReplyKind) :
    RGame.extension.game.Move (replyState sym kind) (targetState sym kind) :=
  ⟨named_response_legal sym kind, rfl⟩

/-- Every actual legal Gray reply, with the exact deterministic R-memory
update. No reply is removed by recomputing the gate after Gray's move. -/
theorem opponent_closed (sym : Frame4) {y : State}
    (legal : RGame.extension.game.Move (gateState sym) y) :
    Base y ∨ (Local y ∧ RGame.extension.game.turn y = .first ∧ height y ≤ 1) := by
  obtain ⟨legal, updated⟩ := legal
  have turn := Rules.move_turn legal
  have first : y.1.val.turn = .first := turn
  have updated : y.2 = RMemory.update (.active (ref sym)) (source sym).val y.1.val := updated
  rcases gray_cases sym legal with win | ⟨kind, eq⟩
  · left
    have memory : y.2 = .handed .W0 y.1.val :=
      updated.trans (RMemory.gray_winning_handoff _ _ _ rfl first win)
    have state : y = (y.1, .handed .W0 y.1.val) := Prod.ext rfl memory
    rw [state]
    exact Base.immediate sym y.1 legal win
  · have noW0 : !(y.1.val.turn == .first && RMemory.immediate y.1.val) = true := by
      simp [eq, reply_no_W0]
    have memory : y.2 = .active (ref sym) :=
      updated.trans (RMemory.gray_preserves_ref _ _ _ rfl noW0)
    have state : y = replyState sym kind := Prod.ext eq memory
    rw [state]
    exact Or.inr ⟨Local.response sym kind, rfl, Nat.le_refl 1⟩

theorem conditions : HandoffOrderConditions RGame.extension.game .first Local Base height where
  live _ hx := local_live hx
  positive _ hx := by rw [local_height hx]; decide
  own x hx turn := by
    cases hx with
    | gate sym => exact False.elim (Player.noConfusion turn)
    | response sym kind =>
      exact ⟨targetState sym kind, response_step sym kind, Or.inl (Base.supported sym kind)⟩
  opponent x y hx turn legal := by
    cases hx with
    | gate sym => exact opponent_closed sym legal
    | response sym kind => exact False.elim (turn rfl)

/-- Unlike an arbitrary safe HO witness, this specifies exactly the published
response in the saved frame, together with the actual resulting R memory. -/
def NamedResponse (x y : State) : Prop :=
  ∃ sym kind, x = replyState sym kind ∧ y = targetState sym kind

theorem exists_named_response {x : State} (hx : Local x)
    (turn : RGame.extension.game.turn x = .first) :
    ∃ y, RGame.extension.game.Move x y ∧ Base y ∧ NamedResponse x y := by
  cases hx with
  | gate sym => exact False.elim (Player.noConfusion turn)
  | response sym kind =>
    exact ⟨targetState sym kind, response_step sym kind, Base.supported sym kind, sym, kind, rfl, rfl⟩

noncomputable def selected (x : State) (hx : Local x)
    (turn : RGame.extension.game.turn x = .first) :
    {y // RGame.extension.game.Move x y ∧ Base y ∧ NamedResponse x y} :=
  ⟨Classical.choose (exists_named_response hx turn),
    Classical.choose_spec (exists_named_response hx turn)⟩

noncomputable def region : RegionData RGame.extension.game .first Local Base where
  live _ hx := local_live hx
  own x hx turn :=
    ⟨(selected x hx turn).val, (selected x hx turn).property.1,
      Or.inr (selected x hx turn).property.2.1⟩
  opponent x y hx turn legal :=
    (conditions.opponent x y hx turn legal).elim Or.inr (fun h => Or.inl h.1)
  selection x hx turn :=
    ⟨(selected x hx turn).val, (selected x hx turn).property.1,
      Or.inr (selected x hx turn).property.2.1⟩

theorem selected_is_named {x : State} (hx : Local x)
    (turn : RGame.extension.game.turn x = .first) : NamedResponse x (region.move x) := by
  classical
  simpa only [RegionData.move, dite_eq_left hx, dite_eq_left turn, region] using
    (selected x hx turn).property.2.2

theorem selected_enters_base {x : State} (hx : Local x)
    (turn : RGame.extension.game.turn x = .first) : Base (region.move x) := by
  obtain ⟨sym, kind, _, eq⟩ := selected_is_named hx turn
  rw [eq]
  exact Base.supported sym kind

theorem selected_exact (sym : Frame4) (kind : ReplyKind) :
    region.move (replyState sym kind) = targetState sym kind := by
  obtain ⟨otherSym, otherKind, input, output⟩ := selected_is_named (Local.response sym kind) rfl
  exact output.trans (named_response_deterministic _ _ _ _ input.symm)

/-- The explicitly selected controller response has the same FR rank proof.
This avoids claiming that FR's generic existential choice equals that response. -/
theorem ranked : RankData region (phaseRank RGame.extension.game .first height) := by
  refine ⟨conditions.rankConditions.positive, ?_⟩
  intro x y hx legal follows notBase
  by_cases turn : RGame.extension.game.turn x = .first
  · exact False.elim (notBase ((follows turn) ▸ selected_enters_base hx turn))
  · exact ((conditions.rankConditions.opponent x y hx turn legal).resolve_left notBase).2

theorem gate_rank (sym : Frame4) : phaseRank RGame.extension.game .first height (gateState sym) = 2 := rfl
theorem response_rank (sym : Frame4) (kind : ReplyKind) :
    phaseRank RGame.extension.game .first height (replyState sym kind) = 1 := rfl

theorem actual_controller_enters (sym : Frame4) :
    Local (source sym, RMemory.enterActual (source sym).val) := by
  rw [actual_entry]
  exact Local.gate _

theorem handoff_by_two (sym : Frame4) (bases : {x // Base x} → Strategy RGame.extension.game .first)
    {n : Nat} {m : HandoffMemory Base bases} {x : State}
    (reach : Reach (handoffStrategy region bases (gateState sym)) (gateState sym) n m x)
    (elapsed : 2 ≤ n) : ∃ b memory, m = HandoffMemory.base b memory :=
  fr_handoff_by_rank region ranked bases (Local.gate sym) reach elapsed

theorem exists_entry_by_two (sym : Frame4) (bases : {x // Base x} → Strategy RGame.extension.game .first) :
    ∃ j, j ≤ 2 ∧ ∃ b : {x // Base x},
      Reach (handoffStrategy region bases (gateState sym)) (gateState sym) j
        (.base b (bases b).init) b.val :=
  fr_exists_target_entry region ranked bases (Local.gate sym)

/-- Against a genuine non-W0 reply, the prescribed strategy has a live prefix
of length two. Foundation entry does not certify termination by that time. -/
theorem live_two_ply_prefix (sym : Frame4) (kind : ReplyKind)
    (bases : {x // Base x} → Strategy RGame.extension.game .first) :
    ∃ m, Reach (handoffStrategy region bases (gateState sym)) (gateState sym) 2 m
      (targetState sym kind) ∧ RGame.extension.game.winner (targetState sym kind) = none := by
  let σ := handoffStrategy region bases (gateState sym)
  have start : σ.init = .pending := by
    simp only [σ, handoffStrategy, enterBase, dite_eq_right (local_not_base (Local.gate sym))]
  have mid : σ.update σ.init (gateState sym) (replyState sym kind) = .pending := by
    rw [start]
    simp only [σ, handoffStrategy, enterBase,
      dite_eq_right (local_not_base (Local.response sym kind))]
  have first : Reach σ (gateState sym) 1
      (σ.update σ.init (gateState sym) (replyState sym kind)) (replyState sym kind) :=
    Reach.step Reach.root (named_gray_step sym kind) (by intro h; exact Player.noConfusion h)
  have follows : RGame.extension.game.turn (replyState sym kind) = .first →
      σ.choose (σ.update σ.init (gateState sym) (replyState sym kind))
        (replyState sym kind) = targetState sym kind := by
    intro _
    rw [mid]
    exact selected_exact sym kind
  exact ⟨_, Reach.step first (response_step sym kind) follows, (supported_target sym kind).1⟩

theorem handoff_two_is_not_winWithin_two (sym : Frame4)
    (bases : {x // Base x} → Strategy RGame.extension.game .first) :
    ¬ WinWithin (handoffStrategy region bases (gateState sym)) (gateState sym) 2 := by
  intro win
  obtain ⟨memory, reach, live⟩ := live_two_ply_prefix sym .cToG bases
  have impossible := win.2 2 memory (targetState sym .cToG) reach live
  omega

/-- This is conditional on independent foundation certificates. Constructing
the ST foundation strategies is not asserted by the local X-gate proof. -/
theorem nonloss_of_bases (sym : Frame4)
    (bases : ∀ b : {x // Base x}, Nonloss RGame.extension.game .first b.val) :
    Nonloss Rules.game .first (source sym) :=
  RGame.extension.nonloss_lower (nl_nonloss region bases (Local.gate sym))

end Abalone.RX
