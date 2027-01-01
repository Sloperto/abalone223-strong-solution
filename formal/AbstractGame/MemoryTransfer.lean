import AbstractGame.MemoryExtension
import AbstractGame.Rank

/-!
# Transfer through deterministic auxiliary state

Both finite and infinite plays retain their actual ply numbers. The auxiliary
coordinate of a lifted play comes from the lowered strategy's own memory; the
opponent is never allowed to replace it. These results transfer abstract NL/FR
certificates without supplying any game-specific geometric premises.
-/

universe u

namespace AbstractGame
namespace MemoryExtension

variable {State Aux : Type u} {G : Game State} {p : Player}

/-- Lift an infinite board play using only the stored, deterministically updated
auxiliary coordinate. Every index still denotes one actual legal ply. -/
def liftPlay (E : MemoryExtension G Aux) (σ : Strategy E.game p) (a0 : Aux)
    {start : State} (play : InfinitePlay (E.lower σ a0) start) :
    InfinitePlay σ (start, a0) where
  state n := (play.state n, (play.memory n).1)
  memory n := (play.memory n).2
  state_zero := Prod.ext play.state_zero (congrArg Prod.fst play.memory_zero)
  memory_zero := congrArg Prod.snd play.memory_zero
  legal n := ⟨play.legal n, congrArg Prod.fst (play.updates n)⟩
  follows n turn := by
    have board : (σ.choose (play.memory n).2 (play.state n, (play.memory n).1)).1 =
        play.state (n + 1) := play.follows n turn
    have chosen := σ.legal (play.memory n).2 (play.state n, (play.memory n).1)
      (G.move_live (play.legal n)) turn
    apply Prod.ext board
    exact chosen.2.trans ((congrArg (E.update (play.memory n).1 (play.state n)) board).trans
      (congrArg Prod.fst (play.updates n)).symm)
  updates n := by
    change (play.memory (n + 1)).2 = σ.update (play.memory n).2
      (play.state n, (play.memory n).1) (play.state (n + 1), (play.memory (n + 1)).1)
    rw [show (play.memory (n + 1)).1 =
      E.update (play.memory n).1 (play.state n) (play.state (n + 1)) from
        congrArg Prod.fst (play.updates n)]
    exact congrArg Prod.snd (play.updates n)

/-- Project an infinite expanded play while storing its actual auxiliary value.
Legality forces that value to equal the deterministic memory update. -/
def lowerPlay (E : MemoryExtension G Aux) (σ : Strategy E.game p) (a0 : Aux)
    {start : State} (play : InfinitePlay σ (start, a0)) :
    InfinitePlay (E.lower σ a0) start where
  state n := (play.state n).1
  memory n := ((play.state n).2, play.memory n)
  state_zero := congrArg Prod.fst play.state_zero
  memory_zero := Prod.ext (congrArg Prod.snd play.state_zero) play.memory_zero
  legal n := (play.legal n).1
  follows n turn := congrArg Prod.fst (play.follows n turn)
  updates n := by
    apply Prod.ext
    · exact (play.legal n).2
    · change play.memory (n + 1) = σ.update (play.memory n) (play.state n)
        ((play.state (n + 1)).1,
          E.update (play.state n).2 (play.state n).1 (play.state (n + 1)).1)
      rw [← (play.legal n).2]
      exact play.updates n

theorem infinitePlay_lower_iff (E : MemoryExtension G Aux)
    (σ : Strategy E.game p) (a0 : Aux) (start : State) :
    Nonempty (InfinitePlay (E.lower σ a0) start) ↔
      Nonempty (InfinitePlay σ (start, a0)) :=
  ⟨fun ⟨play⟩ => ⟨E.liftPlay σ a0 play⟩,
    fun ⟨play⟩ => ⟨E.lowerPlay σ a0 play⟩⟩

theorem safeFrom_lower_iff (E : MemoryExtension G Aux)
    (σ : Strategy E.game p) (a0 : Aux) (start : State) :
    SafeFrom (E.lower σ a0) start ↔ SafeFrom σ (start, a0) := by
  constructor
  · intro safe n m x reach
    exact safe n (x.2, m) x.1 (E.reach_project σ reach)
  · intro safe n m s reach
    exact safe n m.2 (s, m.1) (E.reach_lift σ reach)

/-- The same bound is preserved; auxiliary bookkeeping consumes zero plies. -/
theorem winWithin_lower_iff (E : MemoryExtension G Aux)
    (σ : Strategy E.game p) (a0 : Aux) (start : State) (bound : Nat) :
    WinWithin (E.lower σ a0) start bound ↔ WinWithin σ (start, a0) bound := by
  constructor
  · intro win
    refine ⟨(E.safeFrom_lower_iff σ a0 start).mp win.1, ?_⟩
    intro n m x reach live
    exact win.2 n (x.2, m) x.1 (E.reach_project σ reach) live
  · intro win
    refine ⟨(E.safeFrom_lower_iff σ a0 start).mpr win.1, ?_⟩
    intro n m s reach live
    exact win.2 n m.2 (s, m.1) (E.reach_lift σ reach) live

/-- Qualitative finite winning transfers using actual infinite plays, without
a finite-branching assumption or a uniform time bound. -/
theorem winFrom_lower_iff (E : MemoryExtension G Aux)
    (σ : Strategy E.game p) (a0 : Aux) (start : State) :
    WinFrom (E.lower σ a0) start ↔ WinFrom σ (start, a0) := by
  constructor
  · intro win
    exact ⟨(E.safeFrom_lower_iff σ a0 start).mp win.1,
      fun play => win.2 ((E.infinitePlay_lower_iff σ a0 start).mpr play)⟩
  · intro win
    exact ⟨(E.safeFrom_lower_iff σ a0 start).mpr win.1,
      fun play => win.2 ((E.infinitePlay_lower_iff σ a0 start).mp play)⟩

theorem nonloss_lower (E : MemoryExtension G Aux) {start : State} {a0 : Aux}
    (nonloss : Nonloss E.game p (start, a0)) : Nonloss G p start := by
  obtain ⟨σ, safe⟩ := nonloss
  exact ⟨E.lower σ a0, (E.safeFrom_lower_iff σ a0 start).mpr safe⟩

theorem finiteWin_lower (E : MemoryExtension G Aux) {start : State} {a0 : Aux}
    (win : FiniteWin E.game p (start, a0)) : FiniteWin G p start := by
  obtain ⟨σ, win⟩ := win
  exact ⟨E.lower σ a0, (E.winFrom_lower_iff σ a0 start).mpr win⟩

theorem exists_winWithin_lower (E : MemoryExtension G Aux)
    {start : State} {a0 : Aux} {bound : Nat}
    (win : ∃ σ : Strategy E.game p, WinWithin σ (start, a0) bound) :
    ∃ σ : Strategy G p, WinWithin σ start bound := by
  obtain ⟨σ, win⟩ := win
  exact ⟨E.lower σ a0, (E.winWithin_lower_iff σ a0 start bound).mpr win⟩

/-- NL may be proved on board plus remembered data, then implemented on the
board. The expanded region and every base certificate remain supplied inputs. -/
theorem nl_nonloss_lower (E : MemoryExtension G Aux)
    {H B : State × Aux → Prop} (d : RegionData E.game p H B)
    (base_nonloss : ∀ b : {x // B x}, Nonloss E.game p b.val)
    {start : State} {a0 : Aux} (initial : H (start, a0)) : Nonloss G p start :=
  E.nonloss_lower (nl_nonloss d base_nonloss initial)

/-- The qualitative FR conclusion requires no common bound on the bases. -/
theorem fr_finiteWin_lower (E : MemoryExtension G Aux)
    {H B : State × Aux → Prop} {rank : State × Aux → Nat}
    (c : RankConditions E.game p H B rank)
    (base_win : ∀ b : {x // B x}, FiniteWin E.game p b.val)
    {start : State} {a0 : Aux} (initial : H (start, a0)) : FiniteWin G p start :=
  E.finiteWin_lower (fr_finiteWin c base_win initial)

/-- Uniform FR preserves the exact arrival-plus-base bound on the board. -/
theorem fr_exists_winWithin_lower (E : MemoryExtension G Aux)
    {H B : State × Aux → Prop} (d : RegionData E.game p H B)
    {rank : State × Aux → Nat} (r : RankData d rank) {bound : Nat}
    (base_win : ∀ b : {x // B x},
      ∃ σ : Strategy E.game p, WinWithin σ b.val bound)
    {start : State} {a0 : Aux} (initial : H (start, a0)) :
    ∃ σ : Strategy G p, WinWithin σ start (rank (start, a0) + bound) :=
  E.exists_winWithin_lower (fr_exists_winWithin d r base_win initial)

end MemoryExtension
end AbstractGame
