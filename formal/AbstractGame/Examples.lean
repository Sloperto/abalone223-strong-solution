import AbstractGame.Rank

/-! Small semantic checks: NL can defend an endless alternating cycle without
forcing a win. An opponent exit must be checked universally. No Abalone facts
are assumed or certified by these examples. -/
namespace AbstractGame.Examples

def cycleGame : Game Bool where
  turn s := if s then .second else .first
  winner _ := none
  Move s t := t = !s
  move_live _ := rfl
  live_move s _ := ⟨!s, rfl⟩

def cycleRegion (p : Player) : RegionData cycleGame p (fun _ => True) (fun _ => False) where
  live _ _ := rfl
  own s _ _ := ⟨!s, rfl, Or.inl trivial⟩
  opponent _ _ _ _ _ := Or.inl trivial
  selection s _ _ := ⟨!s, rfl, Or.inl trivial⟩

theorem cycle_nonloss (p : Player) (start : Bool) : Nonloss cycleGame p start :=
  nl_nonloss (cycleRegion p) (fun b => False.elim b.property) trivial

def cycleState : Nat → Bool
  | 0 => false
  | n + 1 => !(cycleState n)

def cycleMemory {p : Player} (σ : Strategy cycleGame p) : Nat → σ.Memory
  | 0 => σ.init
  | n + 1 => σ.update (cycleMemory σ n) (cycleState n) (cycleState (n + 1))

def cyclePlay {p : Player} (σ : Strategy cycleGame p) : InfinitePlay σ false where
  state := cycleState
  memory := cycleMemory σ
  state_zero := rfl
  memory_zero := rfl
  legal _ := rfl
  follows n turn := σ.legal (cycleMemory σ n) (cycleState n) rfl turn
  updates _ := rfl

theorem cycle_not_finiteWin (p : Player) : ¬ FiniteWin cycleGame p false := by
  rintro ⟨σ, _, noInfinite⟩
  exact noInfinite ⟨cyclePlay σ⟩

theorem cycle_not_winWithin {p : Player} (σ : Strategy cycleGame p) (bound : Nat) :
    ¬ WinWithin σ false bound := by
  intro win
  exact win.no_infinite ⟨cyclePlay σ⟩

inductive Escape where
  | waiting
  | loss
  deriving DecidableEq

def escapeGame : Game Escape where
  turn _ := .second
  winner s := match s with | .waiting => none | .loss => some .second
  Move s _ := s = .waiting
  move_live h := by simp [h]
  live_move s live := by
    cases s with
    | waiting => exact ⟨.waiting, rfl⟩
    | loss => contradiction

theorem escapeReachLoss (σ : Strategy escapeGame .first) :
    Reach σ .waiting 1 (σ.update σ.init .waiting .loss) .loss :=
  Reach.step Reach.root rfl (by intro h; contradiction)

theorem escape_not_nonloss : ¬ Nonloss escapeGame .first .waiting := by
  rintro ⟨σ, safe⟩
  exact safe 1 _ .loss (escapeReachLoss σ) rfl

/-- There is a harmless cooperative reply, but that gives no defense. -/
theorem escape_exists_safe_reply :
    ∃ t, escapeGame.Move .waiting t ∧ escapeGame.winner t = none :=
  ⟨.waiting, rfl, rfl⟩

theorem losing_terminal_not_nonloss : ¬ Nonloss escapeGame .first .loss := by
  rintro ⟨σ, safe⟩
  exact safe 0 σ.init .loss Reach.root rfl

def descentGame : Game Nat where
  turn s := if s % 2 = 0 then .first else .second
  winner s := if s = 0 then some .first else none
  Move s t := s = t + 1
  move_live h := by simp [h]
  live_move s live := by
    cases s with
    | zero => contradiction
    | succ n => exact ⟨n, rfl⟩

def descentStrategy : Strategy descentGame .first where
  Memory := Unit
  init := ()
  choose _ s := s - 1
  update _ _ _ := ()
  legal _ s live _ := by
    change s = s - 1 + 1
    have nonzero : s ≠ 0 := by intro h; simp [descentGame, h] at live
    omega

theorem descent_zero_reach {n : Nat} {m : Unit} {s : Nat}
    (reach : Reach descentStrategy 0 n m s) : n = 0 ∧ s = 0 := by
  refine Reach.rec (σ := descentStrategy) (start := 0)
    (motive := fun n _ s _ => n = 0 ∧ s = 0) ?_ ?_ reach
  · exact ⟨rfl, rfl⟩
  · intro n m s t _ legal _ ih
    change s = t + 1 at legal
    omega

theorem descent_zero_win : WinWithin descentStrategy 0 0 := by
  constructor
  · intro n m s reach
    obtain ⟨_, rfl⟩ := descent_zero_reach reach
    decide
  · intro n m s reach live
    obtain ⟨_, rfl⟩ := descent_zero_reach reach
    contradiction

def descentRegion : RegionData descentGame .first (fun s => 0 < s) (fun s => s = 0) where
  live s hs := by simp [descentGame, Nat.ne_of_gt hs]
  own s hs _ := ⟨s - 1, by change s = s - 1 + 1; omega,
    by by_cases h : s - 1 = 0; exact Or.inr h; exact Or.inl (by omega)⟩
  opponent _ t _ _ _ := by
    by_cases h : t = 0
    · exact Or.inr h
    · exact Or.inl (by omega)
  selection s hs _ := ⟨s - 1, by change s = s - 1 + 1; omega,
    by by_cases h : s - 1 = 0; exact Or.inr h; exact Or.inl (by omega)⟩

theorem descentRank : RankData descentRegion (fun s => s) where
  positive _ hs := hs
  decrease s t _ legal _ _ := by change s = t + 1 at legal; omega

theorem descentConditions :
    RankConditions descentGame .first (fun s => 0 < s) (fun s => s = 0) (fun s => s) where
  live s hs := by simp [descentGame, Nat.ne_of_gt hs]
  positive _ hs := hs
  own s hs _ := ⟨s - 1, by change s = s - 1 + 1; omega, by
    by_cases h : s - 1 = 0
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩⟩
  opponent s t _ _ legal := by
    change s = t + 1 at legal
    by_cases h : t = 0
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩

theorem descent_winWithin (start : Nat) (positive : 0 < start) :
    ∃ σ : Strategy descentGame .first, WinWithin σ start start := by
  have base : ∀ b : {s : Nat // s = 0}, ∃ σ : Strategy descentGame .first,
      WinWithin σ b.val 0 := by
    intro b
    refine ⟨descentStrategy, ?_⟩
    simpa only [b.property] using descent_zero_win
  simpa only [Nat.add_zero] using
    fr_exists_winWithin descentConditions.region descentConditions.ranked base positive

end AbstractGame.Examples
