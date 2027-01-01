import AbstractGame.Core

/-! NL and explicit, locked handoff to independently supplied base strategies. -/
universe u
noncomputable section
namespace AbstractGame
variable {State : Type u} {G : Game State} {p : Player}

def Strategy.reinit (σ : Strategy G p) (m : σ.Memory) : Strategy G p :=
  { σ with init := m }

/-- Attach one actual legal ply to a compatible infinite tail. -/
def InfinitePlay.prepend {σ : Strategy G p} {m : σ.Memory} {s t : State}
    (legal : G.Move s t) (follows : G.turn s = p → σ.choose m s = t)
    (tail : InfinitePlay (σ.reinit (σ.update m s t)) t) :
    InfinitePlay (σ.reinit m) s where
  state := fun
    | 0 => s
    | n + 1 => tail.state n
  memory := fun
    | 0 => m
    | n + 1 => tail.memory n
  state_zero := rfl
  memory_zero := rfl
  legal n := by
    cases n with
    | zero => simpa only [tail.state_zero] using legal
    | succ n => exact tail.legal n
  follows n := by
    cases n with
    | zero => simpa only [Strategy.reinit, tail.state_zero] using follows
    | succ n => exact tail.follows n
  updates n := by
    cases n with
    | zero => simpa only [Strategy.reinit, tail.state_zero] using tail.memory_zero
    | succ n => exact tail.updates n

/-- Every infinite continuation of a reached state extends to an infinite play
of the original strategy, with its actual memory at that reached state. -/
theorem InfinitePlay.prepend_reach {σ : Strategy G p} {start s : State}
    {n : Nat} {m : σ.Memory} (reach : Reach σ start n m s) :
    Nonempty (InfinitePlay (σ.reinit m) s) → Nonempty (InfinitePlay σ start) := by
  induction reach with
  | root =>
      intro tail
      exact tail
  | step prior legal follows ih =>
      rintro ⟨tail⟩
      exact ih ⟨InfinitePlay.prepend legal follows tail⟩

theorem WinFrom.tail_noInfinite {σ : Strategy G p} {start s : State} {n : Nat}
    {m : σ.Memory} (win : WinFrom σ start) (reach : Reach σ start n m s) :
    ¬ Nonempty (InfinitePlay (σ.reinit m) s) := by
  intro tail
  exact win.2 (InfinitePlay.prepend_reach reach tail)


/-- Local hypotheses quantify existentially at the protected player's turn and
universally at every opponent turn. `B` includes every permitted exit. -/
structure RegionData (G : Game State) (p : Player) (H B : State → Prop) where
  live : ∀ s, H s → G.winner s = none
  own : ∀ s, H s → G.turn s = p → ∃ t, G.Move s t ∧ (H t ∨ B t)
  opponent : ∀ s t, H s → G.turn s ≠ p → G.Move s t → H t ∨ B t
  selection : ∀ s, H s → G.turn s = p → {t // G.Move s t ∧ (H t ∨ B t)} :=
    fun s hs hp => ⟨Classical.choose (own s hs hp), Classical.choose_spec (own s hs hp)⟩

noncomputable def fallbackMove (G : Game State) (s : State) : State :=
  if h : G.winner s = none then Classical.choose (G.live_move s h) else s

theorem fallbackMove_legal (s : State) (h : G.winner s = none) :
    G.Move s (fallbackMove G s) := by
  simp only [fallbackMove, dite_eq_left h]
  exact Classical.choose_spec (G.live_move s h)

noncomputable def defaultStrategy (G : Game State) (p : Player) : Strategy G p where
  Memory := PUnit
  init := PUnit.unit
  choose _ s := fallbackMove G s
  update _ _ _ := PUnit.unit
  legal _ s live _ := fallbackMove_legal s live

theorem winning_terminal_nonloss {s : State} (won : G.winner s = some p) :
    Nonloss G p s := by
  refine ⟨defaultStrategy G p, ?_⟩
  intro n m t reach
  have winner : G.winner t = some p := by
    induction reach with
    | root => exact won
    | step previous legal follows ih =>
        have live := G.move_live legal
        rw [ih] at live
        contradiction
  rw [winner]
  intro eq
  exact Player.other_ne p (Option.some.inj eq).symm

noncomputable def RegionData.move {H B : State → Prop}
    (d : RegionData G p H B) (s : State) : State := by
  classical
  exact if hs : H s then
    if hp : G.turn s = p then (d.selection s hs hp).val else fallbackMove G s
    else fallbackMove G s

theorem RegionData.move_legal {H B : State → Prop} (d : RegionData G p H B)
    (s : State) (live : G.winner s = none) (turn : G.turn s = p) :
    G.Move s (d.move s) := by
  classical
  by_cases hs : H s
  · simp only [RegionData.move, dite_eq_left hs, dite_eq_left turn]
    exact (d.selection s hs turn).property.1
  · simpa [RegionData.move, hs] using (fallbackMove_legal s live)

theorem RegionData.closed {H B : State → Prop} (d : RegionData G p H B)
    {s t : State} (hs : H s) (legal : G.Move s t)
    (follows : G.turn s = p → d.move s = t) : H t ∨ B t := by
  classical
  by_cases hp : G.turn s = p
  · have selected := (d.selection s hs hp).property.2
    have eq := follows hp
    simp only [RegionData.move, dite_eq_left hs, dite_eq_left hp] at eq
    simpa only [eq] using selected
  · exact d.opponent s t hs hp legal

/-- Once `base b m` is entered, the index `b` never changes. -/
inductive HandoffMemory (B : State → Prop)
    (bases : {s // B s} → Strategy G p) : Type u where
  | pending
  | base (b : {s // B s}) (memory : (bases b).Memory)

noncomputable def enterBase {B : State → Prop}
    (bases : {s // B s} → Strategy G p) (s : State) : HandoffMemory B bases := by
  classical
  exact if hs : B s then .base ⟨s, hs⟩ (bases ⟨s, hs⟩).init else .pending

noncomputable def handoffStrategy {H B : State → Prop} (d : RegionData G p H B)
    (bases : {s // B s} → Strategy G p) (start : State) : Strategy G p where
  Memory := HandoffMemory B bases
  init := enterBase bases start
  choose m s := match m with
    | .pending => d.move s
    | .base b memory => (bases b).choose memory s
  update m s t := match m with
    | .pending => enterBase bases t
    | .base b memory => .base b ((bases b).update memory s t)
  legal m s live turn := by
    cases m with
    | pending => exact d.move_legal s live turn
    | base b memory => exact (bases b).legal memory s live turn

def HandoffInvariant {B : State → Prop} (bases : {s // B s} → Strategy G p)
    (H : State → Prop) (n : Nat) (m : HandoffMemory B bases) (s : State) : Prop :=
  match m with
  | .pending => H s ∧ ¬ B s
  | .base b memory => ∃ k, k ≤ n ∧ Reach (bases b) b.val k memory s

/-- Finite-prefix induction: either still in H, or following one fixed base
strategy from its actual entry state. The base clock counts only later plies. -/
theorem handoff_reachable {H B : State → Prop} (d : RegionData G p H B)
    (bases : {s // B s} → Strategy G p) {start : State} (initial : H start)
    {n : Nat} {m : HandoffMemory B bases} {s : State}
    (reach : Reach (handoffStrategy d bases start) start n m s) :
    HandoffInvariant bases H n m s := by
  classical
  refine Reach.rec (σ := handoffStrategy d bases start) (start := start)
    (motive := fun n m s _ => HandoffInvariant bases H n m s) ?_ ?_ reach
  · by_cases hb : B start
    · simp only [handoffStrategy, enterBase, HandoffInvariant, dite_eq_left hb]
      exact ⟨0, Nat.le_refl 0, Reach.root⟩
    · simp only [handoffStrategy, enterBase, HandoffInvariant, dite_eq_right hb]
      exact ⟨initial, hb⟩
  · intro n m s t prior legal follows ih
    cases m with
    | pending =>
        have ht := d.closed ih.1 legal follows
        by_cases hb : B t
        · simp only [handoffStrategy, enterBase, HandoffInvariant, dite_eq_left hb]
          exact ⟨0, Nat.zero_le _, Reach.root⟩
        · simp only [handoffStrategy, enterBase, HandoffInvariant, dite_eq_right hb]
          exact ⟨ht.resolve_right hb, hb⟩
    | base b memory =>
        obtain ⟨k, hk, hreach⟩ := ih
        exact ⟨k + 1, Nat.add_le_add_right hk 1, Reach.step hreach legal follows⟩

def HandoffEntry {H B : State → Prop} (d : RegionData G p H B)
    (bases : {s // B s} → Strategy G p) (start : State)
    (n : Nat) (m : HandoffMemory B bases) : Prop :=
  match m with
  | .pending => True
  | .base b _ => ∃ j, j ≤ n ∧
      Reach (handoffStrategy d bases start) start j (.base b (bases b).init) b.val

/-- The locked index is an actual visited target, rather than a stored label. -/
theorem handoff_entry {H B : State → Prop} (d : RegionData G p H B)
    (bases : {s // B s} → Strategy G p) {start : State}
    {n : Nat} {m : HandoffMemory B bases} {s : State}
    (reach : Reach (handoffStrategy d bases start) start n m s) :
    HandoffEntry d bases start n m := by
  classical
  refine Reach.rec (σ := handoffStrategy d bases start) (start := start)
    (motive := fun n m _ _ => HandoffEntry d bases start n m) ?_ ?_ reach
  · by_cases hb : B start
    · simp only [handoffStrategy, enterBase, HandoffEntry, dite_eq_left hb]
      refine ⟨0, Nat.le_refl _, ?_⟩
      simpa only [handoffStrategy, enterBase, dite_eq_left hb] using
        (Reach.root (σ := handoffStrategy d bases start) (start := start))
    · simp only [handoffStrategy, enterBase, HandoffEntry, dite_eq_right hb]
  · intro n m s t prior legal follows ih
    cases m with
    | pending =>
        by_cases hb : B t
        · simp only [handoffStrategy, enterBase, HandoffEntry, dite_eq_left hb]
          refine ⟨n + 1, Nat.le_refl _, ?_⟩
          simpa only [handoffStrategy, enterBase, dite_eq_left hb] using
            (Reach.step prior legal follows)
        · simp only [handoffStrategy, enterBase, HandoffEntry, dite_eq_right hb]
        | base b memory =>
        obtain ⟨j, hj, visited⟩ := ih
        exact ⟨j, Nat.le.step hj, visited⟩

/-- A play cannot end while still in the local nonterminal region. -/
theorem handoff_terminal {H B : State → Prop} (d : RegionData G p H B)
    (bases : {s // B s} → Strategy G p) {start : State} (initial : H start)
    {n : Nat} {m : HandoffMemory B bases} {s : State}
    (reach : Reach (handoffStrategy d bases start) start n m s)
    (terminal : G.winner s ≠ none) :
    ∃ b memory, m = HandoffMemory.base b memory := by
  have inv := handoff_reachable d bases initial reach
  cases m with
  | pending => exact False.elim (terminal (d.live s inv.1))
  | base b memory => exact ⟨b, memory, rfl⟩

theorem handoff_safe {H B : State → Prop} (d : RegionData G p H B)
    (bases : {s // B s} → Strategy G p)
    (safe : ∀ b, SafeFrom (bases b) b.val) {start : State} (initial : H start) :
    SafeFrom (handoffStrategy d bases start) start := by
  intro n m s reach
  have inv := handoff_reachable d bases initial reach
  cases m with
  | pending => simp [d.live s inv.1]
  | base b memory => obtain ⟨k, _, hreach⟩ := inv; exact safe b k memory s hreach

/-- NL: one strategy is chosen before any opponent continuation is quantified. -/
theorem nl_nonloss {H B : State → Prop} (d : RegionData G p H B)
    (base_nonloss : ∀ b : {s // B s}, Nonloss G p b.val)
    {start : State} (initial : H start) : Nonloss G p start := by
  classical
  let bases := fun b => Classical.choose (base_nonloss b)
  exact ⟨handoffStrategy d bases start,
    handoff_safe d bases (fun b => Classical.choose_spec (base_nonloss b)) initial⟩

end AbstractGame

