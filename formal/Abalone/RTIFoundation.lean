import Abalone.RTIFoundationGeometry
import Abalone.RBaseNonloss

/-! Discharge T/I's foundation obligations with independent NL strategies.
The X foundations remain in use where available; the additional occupancy
foundations use RFoundation's independently checked invariant. -/
namespace Abalone.RTI
open AbstractGame

noncomputable def winningStrategy (s : Rules.Position) (win : WinningNow s) :
    Strategy Rules.game .first :=
  handoffStrategy (winningRegion s win) XFoundation.terminalBases s

theorem winningStrategy_safe (s : Rules.Position) (win : WinningNow s) :
    SafeFrom (winningStrategy s win) s :=
  handoff_safe (winningRegion s win) XFoundation.terminalBases XFoundation.terminalBases_safe rfl

noncomputable def boardBase (b : {x // Base x}) : Strategy Rules.game .first := by
  classical
  exact if win : WinningNow b.val.1 then winningStrategy b.val.1 win
    else if XFoundation.SafeRegion b.val.1 then XFoundation.strategy b.val.1
    else RFoundation.strategy b.val.1

theorem boardBase_safe (b : {x // Base x}) : SafeFrom (boardBase b) b.val.1 := by
  classical
  unfold boardBase
  split
  · exact winningStrategy_safe _ _
  · rename_i noWin
    split
    · exact XFoundation.strategy_safe (by assumption)
    · rename_i noX
      rcases b.property.2 with win | old | missing
      · exact False.elim (noWin win)
      · exact False.elim (noX old)
      · exact RFoundation.strategy_safe (missing_admitted missing)

noncomputable def bases (b : {x // Base x}) : Strategy RGame.extension.game .first :=
  RGame.extension.lift (boardBase b)

theorem bases_safe (b : {x // Base x}) : SafeFrom (bases b) b.val :=
  RGame.extension.safeFrom_lift (boardBase_safe b) b.val.2

theorem bases_keep_handed (b : {x // Base x}) (memory : (bases b).Memory)
    (s : Rules.Position) (reason : RMemory.HandoffReason) (entry : Board) :
    ((bases b).choose memory (s,.handed reason entry)).2 = .handed reason entry := rfl

theorem base_nonloss (b : {x // Base x}) : Nonloss RGame.extension.game .first b.val :=
  ⟨bases b,bases_safe b⟩

noncomputable def strategy (x : State) : Strategy RGame.extension.game .first :=
  handoffStrategy region bases x

theorem strategy_safe {x : State} (source : Source x) : SafeFrom (strategy x) x :=
  handoff_safe region bases bases_safe (Local.gate source)

theorem nonloss {x : State} (source : Source x) : Nonloss Rules.game .first x.1 :=
  RGame.extension.nonloss_lower ⟨strategy x,strategy_safe source⟩

noncomputable def boardStrategy (x : State) : Strategy Rules.game .first :=
  RGame.extension.lower (strategy x) x.2

theorem boardStrategy_safe {x : State} (source : Source x) : SafeFrom (boardStrategy x) x.1 :=
  (RGame.extension.safeFrom_lower_iff _ _ _).mpr (strategy_safe source)

theorem actual_nonloss (s : Rules.Position) (live : Rules.liveBoard s.val = true)
    (ref : RMemory.GateRef) (found : RMemory.gate s.val = some ref)
    (kind : ref.kind = .T ∨ ref.kind = .I) : Nonloss Rules.game .first s :=
  nonloss (actual_source s live ref found kind)

theorem handoff_by_two {x : State} (source : Source x) {n : Nat}
    {memory : HandoffMemory Base bases} {y : State}
    (reach : Reach (strategy x) x n memory y) (elapsed : 2 ≤ n) :
    ∃ b m, memory = HandoffMemory.base b m := by
  apply fr_handoff_by_rank region ranked bases (Local.gate source) reach
  simpa only [gate_rank source] using elapsed

end Abalone.RTI
