import Abalone.RGateHandoff
import Abalone.RBaseNonloss
import AbstractGame.MemoryLift

/-! Discharge every generic gate foundation using the independent R safety
strategy, at the actual board and auxiliary memory. No external nonloss
premise is left in the resulting gate theorem. -/
namespace Abalone.RGate
open AbstractGame

theorem base_admitted {x : State} (h : Base x) : RFoundation.SafeRegion x.1 := by
  rcases h.2 with win | foundation
  · have live := Rules.live_of_no_winner x.1 win.2.2.choose_spec.1.1
    exact RFoundation.immediate_admitted live win.1 win.2.1
  · exact foundation

noncomputable def bases (b : {x // Base x}) : Strategy RGame.extension.game .first :=
  RGame.extension.lift (RFoundation.strategy b.val.1)

theorem bases_safe (b : {x // Base x}) : SafeFrom (bases b) b.val :=
  RGame.extension.safeFrom_lift (RFoundation.strategy_safe (base_admitted b.property)) b.val.2

theorem base_nonloss (b : {x // Base x}) : Nonloss RGame.extension.game .first b.val :=
  ⟨bases b,bases_safe b⟩

noncomputable def strategy (start : State) : Strategy RGame.extension.game .first :=
  handoffStrategy region bases start

theorem strategy_safe {start : State} (h : Local start) : SafeFrom (strategy start) start :=
  handoff_safe region bases bases_safe h

noncomputable def boardStrategy (start : State) : Strategy Rules.game .first :=
  RGame.extension.lower (strategy start) start.2

theorem boardStrategy_safe {start : State} (h : Local start) :
    SafeFrom (boardStrategy start) start.1 :=
  (RGame.extension.safeFrom_lower_iff _ _ _).mpr (strategy_safe h)

theorem nonloss {start : State} (h : Source start) : Nonloss Rules.game .first start.1 :=
  ⟨boardStrategy start,boardStrategy_safe (Local.gate h)⟩

theorem handoff_by_six {start : State} (h : Source start)
    {n : Nat} {memory : HandoffMemory Base bases} {x : State}
    (reach : Reach (strategy start) start n memory x) (elapsed : 6 ≤ n) :
    ∃ b m, memory = HandoffMemory.base b m :=
  handoff_by_rank (Local.gate h) bases reach (Nat.le_trans (gate_rank_le_six h) elapsed)

end Abalone.RGate
