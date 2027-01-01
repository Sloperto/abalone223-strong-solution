import AbstractGame.Invariant

/-! FR: every actual local ply decreases a positive natural rank.
The selected own move is `d.move`; merely having some decreasing move is not
silently substituted for a possibly different safe selection. -/
universe u
namespace AbstractGame
variable {State : Type u} {G : Game State} {p : Player}

structure RankData {H B : State → Prop} (d : RegionData G p H B) (rank : State → Nat) where
  positive : ∀ s, H s → 0 < rank s
  decrease : ∀ s t, H s → G.Move s t →
    (G.turn s = p → d.move s = t) → ¬ B t → rank t < rank s

/-- Direct FR premises: the own witness is selected with its decrease proof,
while every legal opponent successor must satisfy the same alternative. -/
structure RankConditions (G : Game State) (p : Player)
    (H B : State → Prop) (rank : State → Nat) where
  live : ∀ s, H s → G.winner s = none
  positive : ∀ s, H s → 0 < rank s
  own : ∀ s, H s → G.turn s = p →
    ∃ t, G.Move s t ∧ (B t ∨ (H t ∧ rank t < rank s))
  opponent : ∀ s t, H s → G.turn s ≠ p → G.Move s t →
    B t ∨ (H t ∧ rank t < rank s)

noncomputable def RankConditions.region {H B : State → Prop} {rank : State → Nat}
    (c : RankConditions G p H B rank) : RegionData G p H B where
  live := c.live
  own s hs hp := by
    obtain ⟨t, legal, target⟩ := c.own s hs hp
    exact ⟨t, legal, target.elim Or.inr (fun h => Or.inl h.1)⟩
  opponent s t hs hp legal :=
    (c.opponent s t hs hp legal).elim Or.inr (fun h => Or.inl h.1)
  selection s hs hp :=
    ⟨Classical.choose (c.own s hs hp),
      (Classical.choose_spec (c.own s hs hp)).1,
      (Classical.choose_spec (c.own s hs hp)).2.elim Or.inr (fun h => Or.inl h.1)⟩

theorem RankConditions.ranked {H B : State → Prop} {rank : State → Nat}
    (c : RankConditions G p H B rank) : RankData c.region rank := by
  classical
  refine ⟨c.positive, ?_⟩
  intro s t hs legal follows notBase
  by_cases hp : G.turn s = p
  · have selected := (Classical.choose_spec (c.own s hs hp)).2
    have eq := follows hp
    simp only [RegionData.move, dite_eq_left hs, dite_eq_left hp, RankConditions.region] at eq
    rw [eq] at selected
    exact (selected.resolve_left notBase).2
  · exact ((c.opponent s t hs hp legal).resolve_left notBase).2

def HandoffBudget {B : State → Prop} (bases : {s // B s} → Strategy G p)
    (rank : State → Nat) (start : State) (n : Nat)
    (m : HandoffMemory B bases) (s : State) : Prop :=
  match m with
  | .pending => n + rank s ≤ rank start
  | .base b memory => ∃ k, n ≤ rank start + k ∧ Reach (bases b) b.val k memory s

/-- Before handoff, elapsed time plus remaining rank is bounded. After handoff,
the base clock `k` is measured from the first entry and never restarted. -/
theorem handoff_budget {H B : State → Prop} (d : RegionData G p H B)
    {rank : State → Nat} (r : RankData d rank)
    (bases : {s // B s} → Strategy G p) {start : State} (initial : H start)
    {n : Nat} {m : HandoffMemory B bases} {s : State}
    (reach : Reach (handoffStrategy d bases start) start n m s) :
    HandoffBudget bases rank start n m s := by
  classical
  refine Reach.rec (σ := handoffStrategy d bases start) (start := start)
    (motive := fun n m s _ => HandoffBudget bases rank start n m s) ?_ ?_ reach
  · by_cases hb : B start
    · simp only [handoffStrategy, enterBase, HandoffBudget, dite_eq_left hb]
      exact ⟨0, Nat.zero_le _, Reach.root⟩
    · simp only [handoffStrategy, enterBase, HandoffBudget, dite_eq_right hb]
      omega
  · intro n m s t prior legal follows ih
    have inv := handoff_reachable d bases initial prior
    cases m with
    | pending =>
        change n + rank s ≤ rank start at ih
        by_cases hb : B t
        · simp only [handoffStrategy, enterBase, HandoffBudget, dite_eq_left hb]
          have positive := r.positive s inv.1
          exact ⟨0, by omega, Reach.root⟩
        · simp only [handoffStrategy, enterBase, HandoffBudget, dite_eq_right hb]
          have dec := r.decrease s t inv.1 legal follows hb
          omega
    | base b memory =>
        obtain ⟨k, hk, hreach⟩ := ih
        exact ⟨k + 1, by omega, Reach.step hreach legal follows⟩

/-- Every compatible prefix of length at least the initial rank is already in
one fixed target strategy. This is an arrival bound, not a termination bound. -/
theorem fr_handoff_by_rank {H B : State → Prop} (d : RegionData G p H B)
    {rank : State → Nat} (r : RankData d rank)
    (bases : {s // B s} → Strategy G p) {start : State} (initial : H start)
    {n : Nat} {m : HandoffMemory B bases} {s : State}
    (reach : Reach (handoffStrategy d bases start) start n m s)
    (elapsed : rank start ≤ n) :
    ∃ b memory, m = HandoffMemory.base b memory := by
  have inv := handoff_reachable d bases initial reach
  have budget := handoff_budget d r bases initial reach
  cases m with
  | pending =>
      have positive := r.positive s inv.1
      change n + rank s ≤ rank start at budget
      omega
  | base b memory => exact ⟨b, memory, rfl⟩

/-- There really is a visited target within the arrival budget. Together with
`fr_handoff_by_rank` and H-live, this excludes a vacuous bound on empty plays. -/
theorem fr_exists_target_entry {H B : State → Prop} (d : RegionData G p H B)
    {rank : State → Nat} (r : RankData d rank)
    (bases : {s // B s} → Strategy G p) {start : State} (initial : H start) :
    ∃ j, j ≤ rank start ∧ ∃ b : {s // B s},
      Reach (handoffStrategy d bases start) start j (.base b (bases b).init) b.val := by
  let σ := handoffStrategy d bases start
  rcases σ.prefix_or_terminal start (rank start) with
    ⟨n, hn, m, s, reach, terminal⟩ | ⟨m, s, reach, live⟩
  · have inv := handoff_reachable d bases initial reach
    have visited := handoff_entry d bases reach
    cases m with
    | pending => exact False.elim (terminal (d.live s inv.1))
    | base b memory =>
        obtain ⟨j, hj, entered⟩ := visited
        exact ⟨j, Nat.le_trans hj hn, b, entered⟩
  · obtain ⟨b, memory, eq⟩ := fr_handoff_by_rank d r bases initial reach (Nat.le_refl _)
    rw [eq] at reach
    obtain ⟨j, hj, entered⟩ := handoff_entry d bases reach
    exact ⟨j, hj, b, entered⟩

/-- FR plus uniformly bounded winning bases yields the sum of the arrival and
base time budgets, for the same strategy against every opponent continuation. -/
theorem fr_winWithin {H B : State → Prop} (d : RegionData G p H B)
    {rank : State → Nat} (r : RankData d rank)
    (bases : {s // B s} → Strategy G p) {bound : Nat}
    (base_win : ∀ b, WinWithin (bases b) b.val bound)
    {start : State} (initial : H start) :
    WinWithin (handoffStrategy d bases start) start (rank start + bound) := by
  refine ⟨handoff_safe d bases (fun b => (base_win b).1) initial, ?_⟩
  intro n m s reach live
  have inv := handoff_reachable d bases initial reach
  have budget := handoff_budget d r bases initial reach
  cases m with
  | pending =>
      have positive := r.positive s inv.1
      change n + rank s ≤ rank start at budget
      omega
  | base b memory =>
      obtain ⟨k, hk, hreach⟩ := budget
      have base_bound := (base_win b).2 k memory s hreach live
      omega

/-- Existential-strategy form of the uniform FR theorem. -/
theorem fr_exists_winWithin {H B : State → Prop} (d : RegionData G p H B)
    {rank : State → Nat} (r : RankData d rank) {bound : Nat}
    (base_win : ∀ b : {s // B s}, ∃ σ : Strategy G p, WinWithin σ b.val bound)
    {start : State} (initial : H start) :
    ∃ σ : Strategy G p, WinWithin σ start (rank start + bound) := by
  classical
  let bases := fun b => Classical.choose (base_win b)
  exact ⟨handoffStrategy d bases start,
    fr_winWithin d r bases (fun b => Classical.choose_spec (base_win b)) initial⟩

/-- FR's nonloss conclusion, from the original existential/universal local
premises and independently established target nonloss strategies. -/
theorem fr_nonloss {H B : State → Prop} {rank : State → Nat}
    (c : RankConditions G p H B rank)
    (base_nonloss : ∀ b : {s // B s}, Nonloss G p b.val)
    {start : State} (initial : H start) : Nonloss G p start :=
  nl_nonloss c.region base_nonloss initial

/-- Base-memory continuation after a fixed global time. It is computed from
actual observed edges only. -/
def baseTailMemory {H B : State → Prop} (d : RegionData G p H B)
    (bases : {s // B s} → Strategy G p) {start : State}
    (play : InfinitePlay (handoffStrategy d bases start) start)
    (N : Nat) (b : {s // B s}) (memory : (bases b).Memory) : Nat → (bases b).Memory
  | 0 => memory
  | k + 1 => (bases b).update (baseTailMemory d bases play N b memory k)
      (play.state (N + k)) (play.state (N + (k + 1)))

theorem baseTailMemory_locked {H B : State → Prop} (d : RegionData G p H B)
    (bases : {s // B s} → Strategy G p) {start : State}
    (play : InfinitePlay (handoffStrategy d bases start) start)
    (N : Nat) (b : {s // B s}) (memory : (bases b).Memory)
    (locked : play.memory N = .base b memory) (k : Nat) :
    play.memory (N + k) = .base b (baseTailMemory d bases play N b memory k) := by
  induction k with
  | zero => simpa only [Nat.add_zero, baseTailMemory] using locked
  | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega, play.updates (N + k), ih]
      rfl

/-- The actual infinite tail follows the same base chosen at first entry. -/
def baseTailPlay {H B : State → Prop} (d : RegionData G p H B)
    (bases : {s // B s} → Strategy G p) {start : State}
    (play : InfinitePlay (handoffStrategy d bases start) start)
    (N : Nat) (b : {s // B s}) (memory : (bases b).Memory)
    (locked : play.memory N = .base b memory) :
    InfinitePlay ((bases b).reinit memory) (play.state N) where
  state k := play.state (N + k)
  memory := baseTailMemory d bases play N b memory
  state_zero := by simp only [Nat.add_zero]
  memory_zero := rfl
  legal k := by
    simpa only [Nat.add_assoc] using play.legal (N + k)
  follows k hp := by
    have follows := play.follows (N + k) hp
    rw [baseTailMemory_locked d bases play N b memory locked k] at follows
    exact follows
  updates _ := rfl

/-- All bases may have different, unbounded finite winning times. No finite
branching or common target bound is needed for this qualitative composition. -/
theorem fr_winFrom {H B : State → Prop} (d : RegionData G p H B)
    {rank : State → Nat} (r : RankData d rank)
    (bases : {s // B s} → Strategy G p)
    (base_win : ∀ b, WinFrom (bases b) b.val)
    {start : State} (initial : H start) :
    WinFrom (handoffStrategy d bases start) start := by
  refine ⟨handoff_safe d bases (fun b => (base_win b).1) initial, ?_⟩
  rintro ⟨play⟩
  let N := rank start
  have reach := play.reachable N
  obtain ⟨b, memory, locked⟩ :=
    fr_handoff_by_rank d r bases initial reach (Nat.le_refl _)
  have inv := handoff_reachable d bases initial reach
  rw [locked] at inv
  obtain ⟨k, _, base_reach⟩ := inv
  exact (base_win b).tail_noInfinite base_reach
    ⟨baseTailPlay d bases play N b memory locked⟩

/-- Existential-strategy form: one combined strategy works for all opponent
continuations, and each base witness is chosen independently in advance. -/
theorem fr_finiteWin {H B : State → Prop} {rank : State → Nat}
    (c : RankConditions G p H B rank)
    (base_win : ∀ b : {s // B s}, FiniteWin G p b.val)
    {start : State} (initial : H start) : FiniteWin G p start := by
  classical
  let bases := fun b => Classical.choose (base_win b)
  exact ⟨handoffStrategy c.region bases start,
    fr_winFrom c.region c.ranked bases (fun b => Classical.choose_spec (base_win b)) initial⟩

end AbstractGame
