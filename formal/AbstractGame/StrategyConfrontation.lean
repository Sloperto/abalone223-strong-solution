import AbstractGame.Invariant

/-!
# Actual-memory continuations and confrontation

Both strategies in a confrontation observe every actual move and update their
own memory. The player whose turn it is chooses the next position. No turn
alternation, finite branching, or stored game-value label is assumed.
-/

universe u

namespace AbstractGame

variable {State : Type u} {G : Game State} {p : Player}

/-- Concatenate a prefix with a continuation initialized at its actual memory. -/
theorem Reach.append {σ : Strategy G p} {start s t : State} {n k : Nat}
    {m m' : σ.Memory} (prior : Reach σ start n m s)
    (tail : Reach (σ.reinit m) s k m' t) : Reach σ start (n + k) m' t := by
  refine Reach.rec (σ := σ.reinit m) (start := s)
    (motive := fun k m' t _ => Reach σ start (n + k) m' t) ?_ ?_ tail
  · simpa only [Nat.add_zero, Strategy.reinit] using prior
  · intro k memory source target previous legal follows ih
    exact Reach.step ih legal follows

/-- A safe strategy remains safe with the memory actually reached by the play. -/
theorem SafeFrom.tail {σ : Strategy G p} {start s : State} {n : Nat}
    {m : σ.Memory} (safe : SafeFrom σ start) (reach : Reach σ start n m s) :
    SafeFrom (σ.reinit m) s := by
  intro k m' t tail
  exact safe (n + k) m' t (reach.append tail)

theorem SafeFrom.tail_nonloss {σ : Strategy G p} {start s : State} {n : Nat}
    {m : σ.Memory} (safe : SafeFrom σ start) (reach : Reach σ start n m s) :
    Nonloss G p s :=
  ⟨σ.reinit m, safe.tail reach⟩

theorem WinFrom.tail {σ : Strategy G p} {start s : State} {n : Nat}
    {m : σ.Memory} (win : WinFrom σ start) (reach : Reach σ start n m s) :
    WinFrom (σ.reinit m) s :=
  ⟨win.1.tail reach, win.tail_noInfinite reach⟩

/-- One common board and both independent, deterministically updated memories. -/
structure ConfrontationPosition (σ : Strategy G p) (τ : Strategy G p.other) where
  state : State
  memory : σ.Memory
  otherMemory : τ.Memory

namespace ConfrontationPosition

variable {σ : Strategy G p} {τ : Strategy G p.other}

def nextState (c : ConfrontationPosition σ τ) : State :=
  if G.turn c.state = p then σ.choose c.memory c.state
  else τ.choose c.otherMemory c.state

def next (c : ConfrontationPosition σ τ) : ConfrontationPosition σ τ where
  state := c.nextState
  memory := σ.update c.memory c.state c.nextState
  otherMemory := τ.update c.otherMemory c.state c.nextState

theorem next_legal (c : ConfrontationPosition σ τ) (live : G.winner c.state = none) :
    G.Move c.state c.next.state := by
  classical
  by_cases turn : G.turn c.state = p
  · simpa only [next, nextState, ite_eq_left turn] using σ.legal c.memory c.state live turn
  · have turnOther : G.turn c.state = p.other := by
      apply Player.eq_of_ne_other
      simpa only [Player.other_other] using turn
    simpa only [next, nextState, ite_eq_right turn] using
      τ.legal c.otherMemory c.state live turnOther

theorem next_follows (c : ConfrontationPosition σ τ) (turn : G.turn c.state = p) :
    σ.choose c.memory c.state = c.next.state := by
  simp only [next, nextState, ite_eq_left turn]

theorem next_follows_other (c : ConfrontationPosition σ τ)
    (turn : G.turn c.state = p.other) :
    τ.choose c.otherMemory c.state = c.next.state := by
  have ne : G.turn c.state ≠ p := by
    rw [turn]
    exact Player.other_ne p
  simp only [next, nextState, ite_eq_right ne]

end ConfrontationPosition

/-- The simultaneous execution uses the actual mover's chosen successor and
updates both memories, including the strategy observing its opponent's move. -/
def confrontation (σ : Strategy G p) (τ : Strategy G p.other) (start : State) :
    Nat → ConfrontationPosition σ τ
  | 0 => ⟨start, σ.init, τ.init⟩
  | n + 1 => (confrontation σ τ start n).next

private theorem both_safe_live {σ : Strategy G p} {τ : Strategy G p.other}
    {start s : State} (safe : SafeFrom σ start) (otherSafe : SafeFrom τ start)
    {n : Nat} {m : σ.Memory} {otherMemory : τ.Memory}
    (reach : Reach σ start n m s) (otherReach : Reach τ start n otherMemory s) :
    G.winner s = none := by
  cases winner : G.winner s with
  | none => rfl
  | some q =>
      have eq : q = p := safe.terminal_winner reach winner
      have ne := otherSafe n otherMemory s otherReach
      simp only [Player.other_other] at ne
      exact False.elim (ne (winner.trans (congrArg some eq)))

/-- Every common prefix really follows both strategies with their own memories. -/
theorem confrontation_reachable {σ : Strategy G p} {τ : Strategy G p.other}
    {start : State} (safe : SafeFrom σ start) (otherSafe : SafeFrom τ start)
    (n : Nat) :
    Reach σ start n (confrontation σ τ start n).memory
      (confrontation σ τ start n).state ∧
    Reach τ start n (confrontation σ τ start n).otherMemory
      (confrontation σ τ start n).state := by
  induction n with
  | zero => exact ⟨Reach.root, Reach.root⟩
  | succ n ih =>
      have live := both_safe_live safe otherSafe ih.1 ih.2
      have legal := (confrontation σ τ start n).next_legal live
      exact ⟨Reach.step ih.1 legal (confrontation σ τ start n).next_follows,
        Reach.step ih.2 legal (confrontation σ τ start n).next_follows_other⟩

/-- Two safe strategies at the same start have a common infinite legal play. -/
def SafeFrom.confrontation {σ : Strategy G p} {τ : Strategy G p.other}
    {start : State} (safe : SafeFrom σ start) (otherSafe : SafeFrom τ start) :
    InfinitePlay σ start where
  state n := (AbstractGame.confrontation σ τ start n).state
  memory n := (AbstractGame.confrontation σ τ start n).memory
  state_zero := rfl
  memory_zero := rfl
  legal n := by
    have reaches := confrontation_reachable safe otherSafe n
    exact (AbstractGame.confrontation σ τ start n).next_legal
      (both_safe_live safe otherSafe reaches.1 reaches.2)
  follows n := (AbstractGame.confrontation σ τ start n).next_follows
  updates _ := rfl

/-- A finite winning strategy and an opponent nonloss strategy cannot coexist. -/
theorem WinFrom.not_safe_other {σ : Strategy G p} {τ : Strategy G p.other}
    {start : State} (win : WinFrom σ start) : ¬ SafeFrom τ start := by
  intro safe
  exact win.2 ⟨win.1.confrontation safe⟩

theorem FiniteWin.not_nonloss_other {start : State} (win : FiniteWin G p start) :
    ¬ Nonloss G p.other start := by
  rintro ⟨τ, safe⟩
  obtain ⟨σ, wins⟩ := win
  exact wins.not_safe_other safe

theorem Nonloss.not_finiteWin_other {start : State} (safe : Nonloss G p start) :
    ¬ FiniteWin G p.other start := by
  intro win
  exact win.not_nonloss_other (by simpa only [Player.other_other] using safe)

end AbstractGame
