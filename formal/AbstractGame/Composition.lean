import AbstractGame.Rank

/-!
# Composing known bounded wins one ply back

Two one-ply steps of backward induction, each an instance of FR with the
one-state region `{s}` and rank 1:

* the protected player to move has a move into a state already won within k:
  a win within k + 1;
* the opponent to move, every legal move leads to a state already won within k:
  a win within k + 1.

Each successor may use its own strategy; FR fixes the chosen one at entry.
No alternation or finite branching is assumed.
-/

universe u

namespace AbstractGame

variable {State : Type u} {G : Game State} {p : Player}

theorem WinWithin.weaken {σ : Strategy G p} {s : State} {n m : Nat}
    (win : WinWithin σ s n) (le : n ≤ m) : WinWithin σ s m :=
  ⟨win.1, fun k mem x reach live => Nat.lt_of_lt_of_le (win.2 k mem x reach live) le⟩

theorem exists_winWithin_weaken {s : State} {n m : Nat}
    (win : ∃ σ : Strategy G p, WinWithin σ s n) (le : n ≤ m) :
    ∃ σ : Strategy G p, WinWithin σ s m :=
  let ⟨σ, w⟩ := win
  ⟨σ, w.weaken le⟩

/-- The single-state region used by both composition steps. -/
theorem step_conditions {s : State} {k : Nat} (live : G.winner s = none)
    (own : G.turn s = p → ∃ t, G.Move s t ∧ ∃ σ : Strategy G p, WinWithin σ t k)
    (opponent : G.turn s ≠ p → ∀ t, G.Move s t → ∃ σ : Strategy G p, WinWithin σ t k) :
    RankConditions G p (· = s) (fun t => ∃ σ : Strategy G p, WinWithin σ t k) (fun _ => 1) where
  live _ h := h ▸ live
  positive _ _ := Nat.one_pos
  own x hx turn := by
    subst hx
    obtain ⟨t, legal, win⟩ := own turn
    exact ⟨t, legal, Or.inl win⟩
  opponent x t hx turn legal := by
    subst hx
    exact Or.inl (opponent turn t legal)

theorem step_winWithin {s : State} {k : Nat} (live : G.winner s = none)
    (own : G.turn s = p → ∃ t, G.Move s t ∧ ∃ σ : Strategy G p, WinWithin σ t k)
    (opponent : G.turn s ≠ p → ∀ t, G.Move s t → ∃ σ : Strategy G p, WinWithin σ t k) :
    ∃ σ : Strategy G p, WinWithin σ s (k + 1) := by
  have c := step_conditions live own opponent
  obtain ⟨σ, win⟩ := fr_exists_winWithin c.region c.ranked (bound := k)
    (fun b => b.property) (rfl : s = s)
  exact ⟨σ, by simpa [Nat.add_comm] using win⟩

/-- The protected player moves into a known win. -/
theorem move_winWithin {s t : State} {k : Nat} (turn : G.turn s = p) (legal : G.Move s t)
    (win : ∃ σ : Strategy G p, WinWithin σ t k) :
    ∃ σ : Strategy G p, WinWithin σ s (k + 1) :=
  step_winWithin (G.move_live legal) (fun _ => ⟨t, legal, win⟩) (fun h => absurd turn h)

/-- Every opponent move leads into a known win. -/
theorem all_moves_winWithin {s : State} {k : Nat} (live : G.winner s = none)
    (turn : G.turn s ≠ p) (win : ∀ t, G.Move s t → ∃ σ : Strategy G p, WinWithin σ t k) :
    ∃ σ : Strategy G p, WinWithin σ s (k + 1) :=
  step_winWithin live (fun h => absurd h turn) (fun _ => win)

end AbstractGame
