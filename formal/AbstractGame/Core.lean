import Std

/-!
# Abstract games with genuine, memory-bearing strategies

Only actual legal moves count as plies. Terminal positions have no outgoing
moves; in particular there is no terminal stuttering convention. Infinite legal
plays are draws. Strategies may remember the whole observed history: one can
take `Memory := List State` and prepend each observed source in `update`.

No finite branching or alternating-turn hypothesis is needed in this kernel.
The game-specific legal-move relation and winner function remain assumptions.
-/

universe u

namespace AbstractGame

inductive Player where
  | first
  | second
  deriving DecidableEq, Repr

namespace Player

def other : Player → Player
  | first => second
  | second => first

@[simp] theorem other_other (p : Player) : p.other.other = p := by
  cases p <;> rfl

@[simp] theorem other_ne (p : Player) : p.other ≠ p := by
  cases p <;> decide

theorem eq_of_ne_other {p q : Player} (h : q ≠ p.other) : q = p := by
  cases p <;> cases q <;> simp_all [other]

end Player

structure Game (State : Type u) where
  turn : State → Player
  winner : State → Option Player
  Move : State → State → Prop
  move_live : ∀ {s t}, Move s t → winner s = none
  live_move : ∀ s, winner s = none → ∃ t, Move s t

variable {State : Type u} {G : Game State} {p : Player}

structure Strategy (G : Game State) (p : Player) where
  Memory : Type u
  init : Memory
  choose : Memory → State → State
  update : Memory → State → State → Memory
  legal : ∀ m s, G.winner s = none → G.turn s = p → G.Move s (choose m s)

/-- Every strategy depending on the entire observed finite history is included.
`past` lists the earlier states in reverse chronological order; `s` is current.
The update is performed after the actual chosen move has been observed. -/
def Strategy.ofHistory
    (choose : List State → State → State)
    (legal : ∀ past s, G.winner s = none → G.turn s = p → G.Move s (choose past s)) :
    Strategy G p where
  Memory := List State
  init := []
  choose := choose
  update past s _ := s :: past
  legal := legal

/-- A finite sequence of actual plies, with the strategy's deterministically
updated memory. Opponent choices are unrestricted legal moves. -/
inductive Reach (σ : Strategy G p) (start : State) :
    Nat → σ.Memory → State → Prop where
  | root : Reach σ start 0 σ.init start
  | step {n m s t} : Reach σ start n m s → G.Move s t →
      (G.turn s = p → σ.choose m s = t) →
      Reach σ start (n + 1) (σ.update m s t) t

/-- One fixed strategy excludes the opponent's winning terminal on every
compatible finite prefix, hence against every sequence of opponent choices. -/
def SafeFrom (σ : Strategy G p) (start : State) : Prop :=
  ∀ n m s, Reach σ start n m s → G.winner s ≠ some p.other

def Nonloss (G : Game State) (p : Player) (start : State) : Prop :=
  ∃ σ : Strategy G p, SafeFrom σ start

/-- The same strategy is safe and every still-live prefix has length strictly
less than `bound`. A terminal reached exactly at `bound` is allowed. -/
def WinWithin (σ : Strategy G p) (start : State) (bound : Nat) : Prop :=
  SafeFrom σ start ∧
    ∀ n m s, Reach σ start n m s → G.winner s = none → n < bound

/-- An infinite play consists entirely of actual legal moves; it cannot include
a terminal position. Memory is fixed by `init` and `update`, never chosen by the
opponent. -/
structure InfinitePlay (σ : Strategy G p) (start : State) where
  state : Nat → State
  memory : Nat → σ.Memory
  state_zero : state 0 = start
  memory_zero : memory 0 = σ.init
  legal : ∀ n, G.Move (state n) (state (n + 1))
  follows : ∀ n, G.turn (state n) = p → σ.choose (memory n) (state n) = state (n + 1)
  updates : ∀ n, memory (n + 1) = σ.update (memory n) (state n) (state (n + 1))

/-- Every maximal play wins: all finite terminal plays have winner `p`, and
there is no infinite compatible play. This does not assert a uniform bound. -/
def WinFrom (σ : Strategy G p) (start : State) : Prop :=
  SafeFrom σ start ∧ ¬ Nonempty (InfinitePlay σ start)

def FiniteWin (G : Game State) (p : Player) (start : State) : Prop :=
  ∃ σ : Strategy G p, WinFrom σ start

theorem InfinitePlay.reachable {σ : Strategy G p} {start : State}
    (play : InfinitePlay σ start) (n : Nat) :
    Reach σ start n (play.memory n) (play.state n) := by
  induction n with
  | zero => simpa [play.state_zero, play.memory_zero] using (Reach.root (σ := σ) (start := start))
  | succ n ih =>
      rw [play.updates n]
      exact Reach.step ih (play.legal n) (play.follows n)

theorem InfinitePlay.live {σ : Strategy G p} {start : State}
    (play : InfinitePlay σ start) (n : Nat) : G.winner (play.state n) = none :=
  G.move_live (play.legal n)

theorem SafeFrom.terminal_winner {σ : Strategy G p} {start s : State}
    (safe : SafeFrom σ start) {n : Nat} {m : σ.Memory}
    (reach : Reach σ start n m s) {q : Player} (terminal : G.winner s = some q) :
    q = p := by
  apply Player.eq_of_ne_other
  intro eq
  apply safe n m s reach
  simpa [eq] using terminal

theorem WinWithin.nonloss {σ : Strategy G p} {start : State} {bound : Nat}
    (win : WinWithin σ start bound) : Nonloss G p start := ⟨σ, win.1⟩

theorem WinWithin.no_infinite {σ : Strategy G p} {start : State} {bound : Nat}
    (win : WinWithin σ start bound) : ¬ Nonempty (InfinitePlay σ start) := by
  rintro ⟨play⟩
  exact Nat.lt_irrefl bound
    (win.2 bound (play.memory bound) (play.state bound)
      (play.reachable bound) (play.live bound))

theorem WinWithin.winFrom {σ : Strategy G p} {start : State} {bound : Nat}
    (win : WinWithin σ start bound) : WinFrom σ start :=
  ⟨win.1, win.no_infinite⟩

/-- In particular a winning terminal cannot first be reached after the budget.
The result also bounds every shorter, non-maximal actual prefix. -/
theorem WinWithin.length_le {σ : Strategy G p} {start : State} {bound n : Nat}
    (win : WinWithin σ start bound) {m : σ.Memory} {s : State}
    (reach : Reach σ start n m s) : n ≤ bound := by
  cases reach with
  | root => exact Nat.zero_le _
  | @step n m s t previous legal follows =>
      exact win.2 n m s previous (G.move_live legal)

theorem Strategy.has_move (σ : Strategy G p) (m : σ.Memory) (s : State)
    (live : G.winner s = none) :
    ∃ t, G.Move s t ∧ (G.turn s = p → σ.choose m s = t) := by
  classical
  by_cases turn : G.turn s = p
  · exact ⟨σ.choose m s, σ.legal m s live turn, fun _ => rfl⟩
  · obtain ⟨t, legal⟩ := G.live_move s live
    exact ⟨t, legal, fun h => False.elim (turn h)⟩

/-- Live prefixes really can be extended. Together with `live_move`, this keeps
the bounded-win definition from succeeding merely through a dead end. -/
theorem Reach.extend {σ : Strategy G p} {start s : State} {n : Nat}
    {m : σ.Memory} (reach : Reach σ start n m s) (live : G.winner s = none) :
    ∃ m' t, Reach σ start (n + 1) m' t := by
  obtain ⟨t, legal, follows⟩ := σ.has_move m s live
  exact ⟨σ.update m s t, t, Reach.step reach legal follows⟩

theorem Strategy.prefix_or_terminal (σ : Strategy G p) (start : State) (n : Nat) :
    (∃ k, k ≤ n ∧ ∃ m s, Reach σ start k m s ∧ G.winner s ≠ none) ∨
      (∃ m s, Reach σ start n m s ∧ G.winner s = none) := by
  classical
  induction n with
  | zero =>
      by_cases live : G.winner start = none
      · exact Or.inr ⟨σ.init, start, Reach.root, live⟩
      · exact Or.inl ⟨0, Nat.le_refl _, σ.init, start, Reach.root, live⟩
  | succ n ih =>
      rcases ih with ⟨k, le, m, s, reach, terminal⟩ | ⟨m, s, reach, live⟩
      · exact Or.inl ⟨k, Nat.le.step le, m, s, reach, terminal⟩
      · obtain ⟨m', t, next⟩ := reach.extend live
        by_cases live' : G.winner t = none
        · exact Or.inr ⟨m', t, next, live'⟩
        · exact Or.inl ⟨n + 1, Nat.le_refl _, m', t, next, live'⟩

/-- A bounded winning strategy has an actual finite winning play within its
budget, in addition to restricting all opponent choices. -/
theorem WinWithin.exists_win {σ : Strategy G p} {start : State} {bound : Nat}
    (win : WinWithin σ start bound) :
    ∃ n, n ≤ bound ∧ ∃ m s, Reach σ start n m s ∧ G.winner s = some p := by
  rcases σ.prefix_or_terminal start bound with
    ⟨n, le, m, s, reach, terminal⟩ | ⟨m, s, reach, live⟩
  · cases winner : G.winner s with
    | none => exact False.elim (terminal winner)
    | some q =>
        have eq := win.1.terminal_winner reach winner
        exact ⟨n, le, m, s, reach, winner.trans (congrArg some eq)⟩
  · exact False.elim (Nat.lt_irrefl bound (win.2 bound m s reach live))

end AbstractGame
