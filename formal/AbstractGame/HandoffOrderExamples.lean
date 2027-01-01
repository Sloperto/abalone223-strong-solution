import AbstractGame.HandoffOrderTransfer

/-! A real seven-ply arrival followed by an endless base. This separates
handoff time from termination, and exercises both phases and first entry. -/
namespace AbstractGame.HandoffOrderExamples

def game : Game Nat where
  turn n := if n % 2 = 0 then .second else .first
  winner _ := none
  Move s t := t = s - 1
  move_live _ := rfl
  live_move s _ := ⟨s - 1, rfl⟩

def height (n : Nat) : Nat := (n + 1) / 2
def active (n : Nat) : Prop := 0 < n ∧ n ≤ 6
def base (n : Nat) : Prop := n = 0
def initial (n : Nat) : Prop := n = 7

theorem phases (n : Nat) : phaseRank game .first height n = n := by
  by_cases even : n % 2 = 0
  · rw [phaseRank_opponent (by simp [game, even])]
    unfold height
    omega
  · rw [phaseRank_own (by simp [game, even])]
    unfold height
    omega

theorem conditions : HandoffOrderConditions game .first active base height where
  live _ _ := rfl
  positive s hs := by unfold active at hs; unfold height; omega
  own s hs turn := by
    have odd : s % 2 ≠ 0 := by
      intro even
      simp [game, even] at turn
    refine ⟨s - 1, rfl, ?_⟩
    by_cases zero : s - 1 = 0
    · exact Or.inl zero
    · right
      have even : (s - 1) % 2 = 0 := by unfold active at hs; omega
      refine ⟨by unfold active at *; omega, ?_, ?_⟩
      · simp only [game, even]; decide
      · unfold height; omega
  opponent s t hs turn legal := by
    have even : s % 2 = 0 := by
      by_cases even : s % 2 = 0
      · exact even
      · exact False.elim (turn (by simp only [game, ite_eq_right even]))
    change t = s - 1 at legal
    by_cases zero : t = 0
    · exact Or.inl zero
    · right
      have odd : t % 2 ≠ 0 := by unfold active at hs; omega
      refine ⟨by unfold active at *; omega, ?_, ?_⟩
      · simp only [game, ite_eq_right odd]
      · unfold height; omega

theorem disjoint (s : Nat) (hs : active s) : ¬ initial s := by
  unfold active at hs
  unfold initial
  omega

theorem entry (s : Nat) (hs : initial s) : game.turn s = .first ∧
    ∃ t, game.Move s t ∧ (base t ∨ (active t ∧ game.turn t ≠ .first ∧ height t ≤ 3)) := by
  rcases hs with rfl
  exact ⟨by decide, 6, rfl, Or.inr ⟨by change 0 < 6 ∧ 6 ≤ 6; decide, by decide, by decide⟩⟩

noncomputable def bases (_ : {s // base s}) : Strategy game .first :=
  defaultStrategy game .first

theorem arrival_seven :
    ∃ j, j ≤ 7 ∧ ∃ b : {s // base s},
      Reach (handoffStrategy
        (conditions.withEntry initial 3 disjoint (fun _ _ => rfl) entry).region bases 7)
        7 j (.base b (bases b).init) b.val :=
  ho_withEntry_target_entry conditions 3 disjoint (fun _ _ => rfl) entry bases rfl

theorem reach_state {σ : Strategy game .first} {n : Nat} {m : σ.Memory} {s : Nat}
    (reach : Reach σ 7 n m s) : s = 7 - n := by
  induction reach with
  | root => rfl
  | step _ legal _ ih =>
    change _ = _ - 1 at legal
    omega

/-- In this example arrival actually needs seven plies, not just at most seven. -/
theorem arrival_exactly_seven :
    ∃ b : {s // base s},
      Reach (handoffStrategy
        (conditions.withEntry initial 3 disjoint (fun _ _ => rfl) entry).region bases 7)
        7 7 (.base b (bases b).init) b.val := by
  obtain ⟨j, bound, b, reach⟩ := arrival_seven
  have distance := reach_state reach
  have zero : b.val = 0 := b.property
  have time : j = 7 := by omega
  exact ⟨b, time ▸ reach⟩

theorem already_base :
    Reach (handoffStrategy conditions.rankConditions.region bases 0) 0 0
      (.base ⟨0, rfl⟩ (bases ⟨0, rfl⟩).init) 0 :=
  ho_base_entry conditions.rankConditions.region bases rfl

theorem zero_base (n : Nat) (zero : height n = 0) : base n := by
  unfold height at zero
  unfold base
  omega

theorem nonloss_seven : Nonloss game .first 7 :=
  fr_nonloss (conditions.withEntry initial 3 disjoint (fun _ _ => rfl) entry)
    (fun _ => ⟨defaultStrategy game .first, fun _ _ _ _ => by simp [game]⟩) (Or.inr rfl)

def playMemory (σ : Strategy game .first) (start : Nat) : Nat → σ.Memory
  | 0 => σ.init
  | n + 1 => σ.update (playMemory σ start n) (start - n) (start - (n + 1))

def play (σ : Strategy game .first) (start : Nat) : InfinitePlay σ start where
  state n := start - n
  memory := playMemory σ start
  state_zero := Nat.sub_zero start
  memory_zero := rfl
  legal _ := by change _ = _ - 1; omega
  follows n turn := by
    have legal := σ.legal (playMemory σ start n) (start - n) rfl turn
    change σ.choose (playMemory σ start n) (start - n) = (start - n) - 1 at legal
    exact legal.trans (by omega)
  updates _ := rfl

theorem arrival_is_not_termination : ¬ FiniteWin game .first 7 := by
  rintro ⟨σ, _, noInfinite⟩
  exact noInfinite ⟨play σ 7⟩

end AbstractGame.HandoffOrderExamples
