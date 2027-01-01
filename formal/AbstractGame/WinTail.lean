import AbstractGame.StrategyConfrontation

/-!
# Tails of bounded wins

A strategy winning within N, after an actual compatible prefix of j plies,
continued with the memory it actually reached, wins within N - j. This is the
step behind finite-time lower bounds: a win within n + 1 leaves, after one ply,
a win within n at the reached position. A terminal won by p is a win within 0.
-/

universe u

namespace AbstractGame

variable {State : Type u} {G : Game State} {p : Player}

theorem WinWithin.tail {σ : Strategy G p} {start s : State} {N j : Nat} {m : σ.Memory}
    (win : WinWithin σ start N) (reach : Reach σ start j m s) :
    WinWithin (σ.reinit m) s (N - j) :=
  ⟨win.1.tail reach, fun k m' x tail live => by
    have := win.2 (j + k) m' x (reach.append tail) live
    omega⟩

/-- One actual ply compatible with the strategy keeps a win, with one ply less. -/
theorem WinWithin.step {σ : Strategy G p} {s t : State} {n : Nat}
    (win : WinWithin σ s (n + 1)) (legal : G.Move s t)
    (follows : G.turn s = p → σ.choose σ.init s = t) :
    ∃ τ : Strategy G p, WinWithin τ t n :=
  ⟨_, by simpa using win.tail (Reach.step Reach.root legal follows)⟩

theorem terminal_winWithin_zero {s : State} (won : G.winner s = some p) (σ : Strategy G p) :
    WinWithin σ s 0 := by
  have only : ∀ {n m x}, Reach σ s n m x → x = s := by
    intro n m x reach
    induction reach with
    | root => rfl
    | step _ legal _ ih =>
      rw [ih] at legal
      have live := G.move_live legal
      rw [won] at live
      contradiction
  constructor
  · intro n m x reach
    rw [only reach, won]
    exact fun h => Player.other_ne p (Option.some.inj h).symm
  · intro n m x reach live
    rw [only reach, won] at live
    contradiction

end AbstractGame
