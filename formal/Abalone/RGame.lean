import Abalone.Rules
import Abalone.RMemory

/-! R now uses the concrete legal game on well-formed positions. Only the
geometric strategy certificates and the expanded legal strategy remain inputs;
neither the legal-move relation nor the winner function is a parameter. -/

namespace Abalone.RGame
open AbstractGame

def extension : MemoryExtension Rules.game RMemory.Memory where
  update memory source target := RMemory.update memory source.val target.val

def initialMemory (start : Rules.Position) : RMemory.Memory := RMemory.initialMemory start.val

def boardStrategy (σ : Strategy extension.game .first) (start : Rules.Position) :
    Strategy Rules.game .first := extension.lower σ (initialMemory start)

theorem initial_memory_fixed (σ : Strategy extension.game .first) (start : Rules.Position) :
    (boardStrategy σ start).init = (RMemory.initialMemory start.val,σ.init) := rfl

theorem observed_update (σ : Strategy extension.game .first) (start : Rules.Position)
    (memory : (boardStrategy σ start).Memory) (s t : Rules.Position) :
    ((boardStrategy σ start).update memory s t).1 = RMemory.update memory.1 s.val t.val := rfl

theorem reach_iff (σ : Strategy extension.game .first) {start target : Rules.Position}
    {aux : RMemory.Memory} {memory : σ.Memory} {n : Nat} :
    Reach (boardStrategy σ start) start n (aux,memory) target ↔
      Reach σ (start,initialMemory start) n memory (target,aux) := extension.reach_iff σ

theorem infinite_play_iff (σ : Strategy extension.game .first) (start : Rules.Position) :
    Nonempty (InfinitePlay (boardStrategy σ start) start) ↔
      Nonempty (InfinitePlay σ (start,initialMemory start)) :=
  extension.infinitePlay_lower_iff σ (initialMemory start) start

theorem winWithin_iff (σ : Strategy extension.game .first) (start : Rules.Position) (bound : Nat) :
    WinWithin (boardStrategy σ start) start bound ↔
      WinWithin σ (start,initialMemory start) bound :=
  extension.winWithin_lower_iff σ (initialMemory start) start bound

theorem winFrom_iff (σ : Strategy extension.game .first) (start : Rules.Position) :
    WinFrom (boardStrategy σ start) start ↔ WinFrom σ (start,initialMemory start) :=
  extension.winFrom_lower_iff σ (initialMemory start) start

/-- Every actual legal opponent reply remains available in the remembered
game. A non-W0 reply preserves its old reference, including the old frame. -/
theorem gray_reply_lifts (ref : RMemory.GateRef) {s t : Rules.Position}
    (gray : Rules.game.turn s = .second) (legal : Rules.game.Move s t)
    (noW0 : !(t.val.turn == .first && RMemory.immediate t.val) = true) :
    extension.game.Move (s,RMemory.Memory.active ref) (t,RMemory.Memory.active ref) :=
  ⟨legal,(RMemory.gray_preserves_ref ref s.val t.val gray noW0).symm⟩

theorem nonloss {start : Rules.Position}
    (safe : Nonloss extension.game .first (start,initialMemory start)) :
    Nonloss Rules.game .first start := extension.nonloss_lower safe

theorem nl_nonloss {H B : Rules.Position × RMemory.Memory → Prop}
    (d : RegionData extension.game .first H B)
    (bases : ∀ b : {x // B x}, Nonloss extension.game .first b.val)
    {start : Rules.Position} (initial : H (start,initialMemory start)) :
    Nonloss Rules.game .first start := extension.nl_nonloss_lower d bases initial

theorem fr_finiteWin {H B : Rules.Position × RMemory.Memory → Prop}
    {rank : Rules.Position × RMemory.Memory → Nat}
    (c : RankConditions extension.game .first H B rank)
    (bases : ∀ b : {x // B x}, FiniteWin extension.game .first b.val)
    {start : Rules.Position} (initial : H (start,initialMemory start)) :
    FiniteWin Rules.game .first start := extension.fr_finiteWin_lower c bases initial

theorem fr_winWithin {H B : Rules.Position × RMemory.Memory → Prop}
    (d : RegionData extension.game .first H B) {rank : Rules.Position × RMemory.Memory → Nat}
    (r : RankData d rank) {bound : Nat}
    (bases : ∀ b : {x // B x}, ∃ σ : Strategy extension.game .first, WinWithin σ b.val bound)
    {start : Rules.Position} (initial : H (start,initialMemory start)) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ start (rank (start,initialMemory start)+bound) :=
  extension.fr_exists_winWithin_lower d r bases initial

end Abalone.RGame
