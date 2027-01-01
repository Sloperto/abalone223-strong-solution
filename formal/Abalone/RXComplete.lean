import Abalone.RXHandoff
import Abalone.XBaseNonloss
import AbstractGame.MemoryLift

/-! Close the previous X nonloss theorem by actual foundation strategies.
The foundation proof is independent of X's HO proof. Nothing is postulated. -/
namespace Abalone.RXComplete
open AbstractGame

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem immediate_frontier (sym : Frame4) :
    (Rules.successors (RX.source sym)).all (fun t =>
      !RMemory.immediate t.val || XFoundation.admitted t.val) = true := by
  cases sym <;> decide

theorem supported_frontier (sym : Frame4) (kind : RX.ReplyKind) :
    XFoundation.admitted (RX.target sym kind).val = true := by
  cases sym <;> cases kind <;> decide

theorem base_admitted {x : RX.State} (base : RX.Base x) : XFoundation.SafeRegion x.1 := by
  cases base with
  | immediate sym t legal win =>
    have checked := (List.all_eq_true.mp (immediate_frontier sym)) t legal.2
    change XFoundation.admitted t.val = true
    simpa only [win, Bool.not_true, Bool.false_or] using checked
  | supported sym kind => exact supported_frontier sym kind

noncomputable def bases (b : {x // RX.Base x}) : Strategy RGame.extension.game .first :=
  RGame.extension.lift (XFoundation.strategy b.val.1)

theorem bases_safe (b : {x // RX.Base x}) : SafeFrom (bases b) b.val :=
  RGame.extension.safeFrom_lift (XFoundation.strategy_safe (base_admitted b.property)) b.val.2

theorem bases_keep_handed (b : {x // RX.Base x}) (memory : (bases b).Memory)
    (s : Rules.Position) (reason : RMemory.HandoffReason) (entry : Board) :
    ((bases b).choose memory (s, .handed reason entry)).2 = .handed reason entry := rfl

theorem immediate_base_choice_wins (sym : Frame4) (t : Rules.Position)
    (legal : Rules.game.Move (RX.source sym) t) (win : RMemory.immediate t.val = true) :
    let b : {x // RX.Base x} := ⟨(t, .handed .W0 t.val), RX.Base.immediate sym t legal win⟩
    RGame.extension.game.winner ((bases b).choose (bases b).init b.val) = some .first := by
  exact (XFoundation.strategy_immediate_wins (base_admitted (RX.Base.immediate sym t legal win))
    (Rules.move_turn legal) win).2

/-- The quantified base assumption is now discharged for every constructor,
at its actual R memory. The named board safety strategy is actually lifted. -/
theorem base_nonloss (b : {x // RX.Base x}) : Nonloss RGame.extension.game .first b.val :=
  ⟨bases b, bases_safe b⟩

noncomputable def strategy (sym : Frame4) : Strategy RGame.extension.game .first :=
  handoffStrategy RX.region bases (RX.gateState sym)

theorem strategy_safe (sym : Frame4) : SafeFrom (strategy sym) (RX.gateState sym) :=
  handoff_safe RX.region bases bases_safe (RX.Local.gate sym)

/-- The earlier conditional theorem is instantiated with the proved bases. -/
theorem nonloss (sym : Frame4) : Nonloss Rules.game .first (RX.source sym) :=
  RX.nonloss_of_bases sym base_nonloss

noncomputable def boardStrategy (sym : Frame4) : Strategy Rules.game .first :=
  RGame.extension.lower (strategy sym) (RX.gateState sym).2

theorem boardStrategy_safe (sym : Frame4) : SafeFrom (boardStrategy sym) (RX.source sym) :=
  (RGame.extension.safeFrom_lower_iff _ _ _).mpr (strategy_safe sym)

theorem prescribed_response (sym : Frame4) (kind : RX.ReplyKind) :
    RX.region.move (RX.replyState sym kind) = RX.targetState sym kind := RX.selected_exact sym kind

theorem handoff_by_two (sym : Frame4) {n : Nat} {memory : HandoffMemory RX.Base bases} {x : RX.State}
    (reach : Reach (strategy sym) (RX.gateState sym) n memory x) (elapsed : 2 ≤ n) :
    ∃ b m, memory = HandoffMemory.base b m := RX.handoff_by_two sym bases reach elapsed

end Abalone.RXComplete
