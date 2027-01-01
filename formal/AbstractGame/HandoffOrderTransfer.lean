import AbstractGame.HandoffOrder
import AbstractGame.MemoryTransfer

/-! HO on a board plus its fixed deterministic memory update implements a
board strategy through the already proved adequacy contract. No new game or
gate completeness assumptions are introduced by these wrappers. -/
universe u
namespace AbstractGame.MemoryExtension
variable {State Aux : Type u} {G : Game State} {p : Player}

theorem ho_nonloss_lower (E : MemoryExtension G Aux)
    {H B : State × Aux → Prop} {height : State × Aux → Nat}
    (c : HandoffOrderConditions E.game p H B height)
    (base_nonloss : ∀ b : {x // B x}, Nonloss E.game p b.val)
    {start : State} {a0 : Aux} (initial : H (start, a0)) : Nonloss G p start :=
  E.nonloss_lower (ho_nonloss c base_nonloss initial)

theorem ho_finiteWin_lower (E : MemoryExtension G Aux)
    {H B : State × Aux → Prop} {height : State × Aux → Nat}
    (c : HandoffOrderConditions E.game p H B height)
    (base_win : ∀ b : {x // B x}, FiniteWin E.game p b.val)
    {start : State} {a0 : Aux} (initial : H (start, a0)) : FiniteWin G p start :=
  E.fr_finiteWin_lower c.rankConditions base_win initial

theorem ho_exists_winWithin_lower (E : MemoryExtension G Aux)
    {H B : State × Aux → Prop} {height : State × Aux → Nat}
    (c : HandoffOrderConditions E.game p H B height) {bound : Nat}
    (base_win : ∀ b : {x // B x}, ∃ σ : Strategy E.game p, WinWithin σ b.val bound)
    {start : State} {a0 : Aux} (initial : H (start, a0)) :
    ∃ σ : Strategy G p, WinWithin σ start (phaseRank E.game p height (start, a0) + bound) :=
  E.fr_exists_winWithin_lower c.rankConditions.region c.rankConditions.ranked base_win initial

end AbstractGame.MemoryExtension
