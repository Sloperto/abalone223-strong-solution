import AbstractGame.Core

/-!
# One-move wins

If the player to move has a legal move into a terminal they win, a memoryless
strategy that plays such a move wins within one ply against every opponent.
Conversely a one-ply win of the player to move exhibits such a move. Nothing
here assumes alternating turns or finite branching. The opponent of the player
to move is treated separately for the concrete game.
-/

universe u

namespace AbstractGame

variable {State : Type u} {G : Game State} {p : Player}

/-- Plays a winning move when one exists, otherwise any legal move. The
fallback is never used on the plays considered below; it only makes the
strategy total. -/
noncomputable def oneMoveChoice (G : Game State) (p : Player) (s : State) : State := by
  classical
  exact if h : ∃ t, G.Move s t ∧ G.winner t = some p then Classical.choose h
    else if live : G.winner s = none then Classical.choose (G.live_move s live) else s

theorem oneMoveChoice_win {s : State} (win : ∃ t, G.Move s t ∧ G.winner t = some p) :
    G.Move s (oneMoveChoice G p s) ∧ G.winner (oneMoveChoice G p s) = some p := by
  unfold oneMoveChoice
  split
  next h => exact Classical.choose_spec h
  next h => exact absurd win h

theorem oneMoveChoice_legal {s : State} (live : G.winner s = none) :
    G.Move s (oneMoveChoice G p s) := by
  unfold oneMoveChoice
  split
  next h => exact (Classical.choose_spec h).1
  next => exact Classical.choose_spec (G.live_move s live)

noncomputable def oneMoveStrategy (G : Game State) (p : Player) : Strategy G p where
  Memory := PUnit
  init := PUnit.unit
  choose _ s := oneMoveChoice G p s
  update _ _ _ := PUnit.unit
  legal _ _ live _ := oneMoveChoice_legal live

/-- From the start, the only compatible prefixes are the start itself and one
winning terminal. A terminal has no further legal move. -/
theorem oneMove_reach {s : State} (turn : G.turn s = p)
    (win : ∃ t, G.Move s t ∧ G.winner t = some p) {n : Nat}
    {m : (oneMoveStrategy G p).Memory} {x : State}
    (reach : Reach (oneMoveStrategy G p) s n m x) :
    (n = 0 ∧ x = s) ∨ (n = 1 ∧ G.winner x = some p) := by
  induction reach with
  | root => exact Or.inl ⟨rfl, rfl⟩
  | @step n m x t _ legal follows ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨_, won⟩
    · right
      refine ⟨rfl, ?_⟩
      rw [← follows turn]
      exact (oneMoveChoice_win win).2
    · have live := G.move_live legal
      rw [won] at live
      contradiction

/-- The player to move with a winning move wins within one ply. -/
theorem oneMove_winWithin {s : State} (turn : G.turn s = p)
    (win : ∃ t, G.Move s t ∧ G.winner t = some p) :
    WinWithin (oneMoveStrategy G p) s 1 := by
  obtain ⟨t, legal, _⟩ := win
  have live : G.winner s = none := G.move_live legal
  constructor
  · intro n m x reach
    rcases oneMove_reach turn ⟨t, legal, ‹_›⟩ reach with ⟨_, rfl⟩ | ⟨_, won⟩
    · rw [live]
      simp
    · rw [won]
      exact fun h => Player.other_ne p (Option.some.inj h).symm
  · intro n m x reach xlive
    rcases oneMove_reach turn ⟨t, legal, ‹_›⟩ reach with ⟨rfl, _⟩ | ⟨_, won⟩
    · exact Nat.zero_lt_one
    · rw [won] at xlive
      contradiction

theorem oneMove_finiteWin {s : State} (turn : G.turn s = p)
    (win : ∃ t, G.Move s t ∧ G.winner t = some p) : FiniteWin G p s :=
  ⟨oneMoveStrategy G p, (oneMove_winWithin turn win).winFrom⟩

/-- Conversely, any one-ply win of the live player to move plays a winning
move at once: its first chosen move cannot leave the game live, and safety
excludes the opponent's terminal. -/
theorem winWithin_one_winning_move {s : State} {σ : Strategy G p}
    (live : G.winner s = none) (turn : G.turn s = p) (win : WinWithin σ s 1) :
    ∃ t, G.Move s t ∧ G.winner t = some p := by
  let t := σ.choose σ.init s
  have legal : G.Move s t := σ.legal σ.init s live turn
  have reach : Reach σ s 1 (σ.update σ.init s t) t :=
    Reach.step Reach.root legal (fun _ => rfl)
  refine ⟨t, legal, ?_⟩
  cases won : G.winner t with
  | none => exact absurd (win.2 1 _ t reach won) (Nat.lt_irrefl 1)
  | some q => rw [win.1.terminal_winner reach won]

theorem winWithin_one_iff {s : State} (live : G.winner s = none) (turn : G.turn s = p) :
    (∃ σ : Strategy G p, WinWithin σ s 1) ↔ ∃ t, G.Move s t ∧ G.winner t = some p :=
  ⟨fun ⟨_, win⟩ => winWithin_one_winning_move live turn win,
   fun win => ⟨oneMoveStrategy G p, oneMove_winWithin turn win⟩⟩

end AbstractGame
