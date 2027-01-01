import AbstractGame.Core

/-!
# Deterministic auxiliary memory as an expanded game state

The auxiliary coordinate observes every actual move and is updated uniquely.
It adds no opponent choices, changes no winner, and introduces no extra plies.
An expanded-state strategy is implemented on the original board by storing that
coordinate alongside the strategy's own memory.
-/

universe u

namespace AbstractGame

structure MemoryExtension {State : Type u} (G : Game State) (Aux : Type u) where
  update : Aux → State → State → Aux

namespace MemoryExtension

variable {State Aux : Type u} {G : Game State} {p : Player}

def game (E : MemoryExtension G Aux) : Game (State × Aux) where
  turn x := G.turn x.1
  winner x := G.winner x.1
  Move x y := G.Move x.1 y.1 ∧ y.2 = E.update x.2 x.1 y.1
  move_live h := G.move_live h.1
  live_move x live := by
    obtain ⟨t, legal⟩ := G.live_move x.1 live
    exact ⟨(t, E.update x.2 x.1 t), legal, rfl⟩

@[simp] theorem turn_game (E : MemoryExtension G Aux) (s : State) (a : Aux) :
    E.game.turn (s, a) = G.turn s := rfl

@[simp] theorem winner_game (E : MemoryExtension G Aux) (s : State) (a : Aux) :
    E.game.winner (s, a) = G.winner s := rfl

@[simp] theorem move_iff (E : MemoryExtension G Aux) (s t : State) (a b : Aux) :
    E.game.Move (s, a) (t, b) ↔ G.Move s t ∧ b = E.update a s t := Iff.rfl

theorem move_project (E : MemoryExtension G Aux) {x y : State × Aux}
    (legal : E.game.Move x y) : G.Move x.1 y.1 := legal.1

theorem move_lift (E : MemoryExtension G Aux) {s t : State} (a : Aux)
    (legal : G.Move s t) : E.game.Move (s, a) (t, E.update a s t) := ⟨legal, rfl⟩

/-- Every original legal response has exactly one compatible auxiliary value. -/
theorem move_lift_unique (E : MemoryExtension G Aux) {s t : State} (a : Aux)
    (legal : G.Move s t) :
    ∃ b, E.game.Move (s, a) (t, b) ∧ ∀ b', E.game.Move (s, a) (t, b') → b' = b :=
  ⟨E.update a s t, E.move_lift a legal, fun _ h => h.2⟩

def lower (E : MemoryExtension G Aux) (σ : Strategy E.game p) (initialAux : Aux) :
    Strategy G p where
  Memory := Aux × σ.Memory
  init := (initialAux, σ.init)
  choose m s := (σ.choose m.2 (s, m.1)).1
  update m s t :=
    (E.update m.1 s t, σ.update m.2 (s, m.1) (t, E.update m.1 s t))
  legal m s live turn := (σ.legal m.2 (s, m.1) live turn).1

/-- Projecting an expanded play preserves its actual ply count and memory. -/
theorem reach_project (E : MemoryExtension G Aux) (σ : Strategy E.game p)
    {s0 : State} {a0 : Aux} {n : Nat} {m : σ.Memory} {x : State × Aux}
    (reach : Reach σ (s0, a0) n m x) :
    Reach (E.lower σ a0) s0 n (x.2, m) x.1 := by
  induction reach with
  | root => exact Reach.root
  | @step n m x y previous legal follows ih =>
      rcases x with ⟨s, a⟩
      rcases y with ⟨t, b⟩
      change G.Move s t ∧ b = E.update a s t at legal
      rcases legal with ⟨legal, rfl⟩
      exact Reach.step ih legal (fun turn => congrArg Prod.fst (follows turn))

/-- Lifting an original compatible play uses the auxiliary coordinate retained
inside the lowered strategy's memory; it never inserts an auxiliary ply. -/
theorem reach_lift (E : MemoryExtension G Aux) (σ : Strategy E.game p)
    {s0 : State} {a0 : Aux} {n : Nat} {m : (E.lower σ a0).Memory} {s : State}
    (reach : Reach (E.lower σ a0) s0 n m s) :
    Reach σ (s0, a0) n m.2 (s, m.1) := by
  induction reach with
  | root => exact Reach.root
  | @step n m s t previous legal follows ih =>
      apply Reach.step ih (E.move_lift m.1 legal)
      intro turn
      have chosen := σ.legal m.2 (s, m.1) (G.move_live legal) turn
      have board : (σ.choose m.2 (s, m.1)).1 = t := follows turn
      apply Prod.ext board
      exact chosen.2.trans (congrArg (E.update m.1 s) board)

/-- Exact correspondence at a fixed board, auxiliary value, memory, and ply. -/
theorem reach_iff (E : MemoryExtension G Aux) (σ : Strategy E.game p)
    {s0 s : State} {a0 a : Aux} {n : Nat} {m : σ.Memory} :
    Reach (E.lower σ a0) s0 n (a, m) s ↔ Reach σ (s0, a0) n m (s, a) :=
  ⟨E.reach_lift σ, E.reach_project σ⟩

end MemoryExtension
end AbstractGame
