import Abalone.RMemory

/-!
The concrete R initializer and edge observer instantiate the generic memory
extension. A full Abalone Game (legal moves and winner) is still an input.
No legality or geometric nonloss certificate is manufactured by these wrappers.
-/

namespace Abalone.RMemory

open AbstractGame

def TurnAgrees (G : Game Board) : Prop := ∀ s, G.turn s = s.turn

/-- One fixed initial R memory, before any opponent continuation is chosen. -/
def boardStrategy (G : Game Board) (σ : Strategy (extension G).game .first)
    (start : Board) : Strategy G .first :=
  (extension G).lower σ (initialMemory start)

theorem boardStrategy_initial (G : Game Board)
    (σ : Strategy (extension G).game .first) (start : Board) :
    (boardStrategy G σ start).init = (initialMemory start, σ.init) := rfl

theorem boardStrategy_update (G : Game Board)
    (σ : Strategy (extension G).game .first) (start : Board)
    (m : (boardStrategy G σ start).Memory) (s t : Board) :
    (boardStrategy G σ start).update m s t =
      (update m.1 s t, σ.update m.2 (s,m.1) (t,update m.1 s t)) := rfl

theorem initialized_reach_iff (G : Game Board)
    (σ : Strategy (extension G).game .first) {start s : Board}
    {a : Memory} {n : Nat} {m : σ.Memory} :
    Reach (boardStrategy G σ start) start n (a,m) s ↔
      Reach σ (start,initialMemory start) n m (s,a) :=
  (extension G).reach_iff σ

theorem initialized_infinite_iff (G : Game Board)
    (σ : Strategy (extension G).game .first) (start : Board) :
    Nonempty (InfinitePlay (boardStrategy G σ start) start) ↔
      Nonempty (InfinitePlay σ (start,initialMemory start)) :=
  (extension G).infinitePlay_lower_iff σ (initialMemory start) start

theorem initialized_winWithin_iff (G : Game Board)
    (σ : Strategy (extension G).game .first) (start : Board) (bound : Nat) :
    WinWithin (boardStrategy G σ start) start bound ↔
      WinWithin σ (start,initialMemory start) bound :=
  (extension G).winWithin_lower_iff σ (initialMemory start) start bound

theorem initialized_winFrom_iff (G : Game Board)
    (σ : Strategy (extension G).game .first) (start : Board) :
    WinFrom (boardStrategy G σ start) start ↔
      WinFrom σ (start,initialMemory start) :=
  (extension G).winFrom_lower_iff σ (initialMemory start) start

theorem initialized_nonloss (G : Game Board) (start : Board)
    (h : Nonloss (extension G).game .first (start,initialMemory start)) :
    Nonloss G .first start := (extension G).nonloss_lower h

/-- On a non-W0 Gray reply, every original legal move lifts with the exact same
remembered gate. The source frame is not recomputed at the new Black board. -/
theorem gray_reply_lifts_remembered (G : Game Board) (agree : TurnAgrees G)
    (ref : GateRef) {s t : Board} (gray : G.turn s = .second)
    (legal : G.Move s t) (noW0 : !(t.turn == .first && immediate t) = true) :
    (extension G).game.Move (s,Memory.active ref) (t,Memory.active ref) := by
  have gs : s.turn = .second := (agree s).symm.trans gray
  exact ⟨legal, (gray_preserves_ref ref s t gs noW0).symm⟩

/-- Observing an immediate Black win records its actual entry board at the same
ply as the opponent move, with no artificial bookkeeping move. -/
theorem gray_reply_lifts_winning_handoff (G : Game Board) (agree : TurnAgrees G)
    (ref : GateRef) {s t : Board} (gray : G.turn s = .second)
    (legal : G.Move s t) (black : t.turn = .first) (win : immediate t = true) :
    (extension G).game.Move (s,Memory.active ref) (t,Memory.handed .W0 t) := by
  have gs : s.turn = .second := (agree s).symm.trans gray
  exact ⟨legal, (gray_winning_handoff ref s t gs black win).symm⟩

theorem initialized_nl_nonloss (G : Game Board)
    {H B : Board × Memory → Prop} (d : RegionData (extension G).game .first H B)
    (bases : ∀ b : {x // B x}, Nonloss (extension G).game .first b.val)
    {start : Board} (initial : H (start,initialMemory start)) :
    Nonloss G .first start := (extension G).nl_nonloss_lower d bases initial

theorem initialized_fr_finiteWin (G : Game Board)
    {H B : Board × Memory → Prop} {rank : Board × Memory → Nat}
    (c : RankConditions (extension G).game .first H B rank)
    (bases : ∀ b : {x // B x}, FiniteWin (extension G).game .first b.val)
    {start : Board} (initial : H (start,initialMemory start)) :
    FiniteWin G .first start := (extension G).fr_finiteWin_lower c bases initial

theorem initialized_fr_winWithin (G : Game Board)
    {H B : Board × Memory → Prop} (d : RegionData (extension G).game .first H B)
    {rank : Board × Memory → Nat} (r : RankData d rank) {bound : Nat}
    (bases : ∀ b : {x // B x},
      ∃ σ : Strategy (extension G).game .first, WinWithin σ b.val bound)
    {start : Board} (initial : H (start,initialMemory start)) :
    ∃ σ : Strategy G .first,
      WinWithin σ start (rank (start,initialMemory start) + bound) :=
  (extension G).fr_exists_winWithin_lower d r bases initial

end Abalone.RMemory
