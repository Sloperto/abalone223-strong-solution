import AbstractGame.Rank

/-! HO reduces a two-ply gate height to FR. `State` may already include the
chosen gate/frame and the height remembered across the opponent's actual move.
All winning terminals used as exits must be included in the certified base B.
The local region H contains only positive-height, nonterminal phases. -/
universe u
namespace AbstractGame
variable {State : Type u} {G : Game State} {p : Player}

/-- At an opponent gate use 2h; at the waiting protected response use 2h-1.
The latter height belongs to the preceding gate, not a newly selected gate. -/
def phaseRank (G : Game State) (p : Player) (height : State → Nat) (s : State) : Nat :=
  if G.turn s = p then 2 * height s - 1 else 2 * height s

theorem phaseRank_own {height : State → Nat} {s : State} (turn : G.turn s = p) :
    phaseRank G p height s = 2 * height s - 1 := by simp only [phaseRank, ite_eq_left turn]

theorem phaseRank_opponent {height : State → Nat} {s : State} (turn : G.turn s ≠ p) :
    phaseRank G p height s = 2 * height s := by simp only [phaseRank, ite_eq_right turn]

theorem phaseRank_positive {height : State → Nat} {s : State} (positive : 0 < height s) :
    0 < phaseRank G p height s := by
  unfold phaseRank
  split <;> omega

/-- Strict alternation is an explicit part of the local successor conditions:
the general Game interface alone does not guarantee it. Own responses lower
height; every opponent move preserves or lowers the remembered height. -/
structure HandoffOrderConditions (G : Game State) (p : Player)
    (H B : State → Prop) (height : State → Nat) where
  live : ∀ s, H s → G.winner s = none
  positive : ∀ s, H s → 0 < height s
  own : ∀ s, H s → G.turn s = p →
    ∃ t, G.Move s t ∧ (B t ∨ (H t ∧ G.turn t ≠ p ∧ height t < height s))
  opponent : ∀ s t, H s → G.turn s ≠ p → G.Move s t →
    B t ∨ (H t ∧ G.turn t = p ∧ height t ≤ height s)

/-- The same existential own witness carries both legality and decrease.
Opponent replies remain universal; this is not a cooperative-play argument. -/
theorem HandoffOrderConditions.rankConditions {H B : State → Prop} {height : State → Nat}
    (c : HandoffOrderConditions G p H B height) :
    RankConditions G p H B (phaseRank G p height) where
  live := c.live
  positive s hs := phaseRank_positive (c.positive s hs)
  own s hs turn := by
    obtain ⟨t, legal, target⟩ := c.own s hs turn
    refine ⟨t, legal, target.imp_right ?_⟩
    rintro ⟨ht, opposite, lower⟩
    refine ⟨ht, ?_⟩
    rw [phaseRank_own turn, phaseRank_opponent opposite]
    have positive := c.positive s hs
    omega
  opponent s t hs turn legal := by
    refine (c.opponent s t hs turn legal).imp_right ?_
    rintro ⟨ht, opposite, kept⟩
    refine ⟨ht, ?_⟩
    rw [phaseRank_opponent turn, phaseRank_own opposite]
    have positive := c.positive s hs
    omega

theorem ho_handoff_by_rank {H B : State → Prop} {height : State → Nat}
    (c : HandoffOrderConditions G p H B height)
    (bases : {s // B s} → Strategy G p) {start : State} (initial : H start)
    {n : Nat} {m : HandoffMemory B bases} {s : State}
    (reach : Reach (handoffStrategy c.rankConditions.region bases start) start n m s)
    (elapsed : phaseRank G p height start ≤ n) :
    ∃ b memory, m = HandoffMemory.base b memory :=
  fr_handoff_by_rank c.rankConditions.region c.rankConditions.ranked bases initial reach elapsed

theorem ho_exists_target_entry {H B : State → Prop} {height : State → Nat}
    (c : HandoffOrderConditions G p H B height)
    (bases : {s // B s} → Strategy G p) {start : State} (initial : H start) :
    ∃ j, j ≤ phaseRank G p height start ∧ ∃ b : {s // B s},
      Reach (handoffStrategy c.rankConditions.region bases start) start j
        (.base b (bases b).init) b.val :=
  fr_exists_target_entry c.rankConditions.region c.rankConditions.ranked bases initial

/-- Height zero is handled by base membership, with no imaginary local ply.
No positive-height or live premise is needed when already at the base. -/
theorem ho_base_entry {H B : State → Prop} (d : RegionData G p H B)
    (bases : {s // B s} → Strategy G p) {start : State} (base : B start) :
    Reach (handoffStrategy d bases start) start 0
      (.base ⟨start, base⟩ (bases ⟨start, base⟩).init) start := by
  simpa only [handoffStrategy, enterBase, dite_eq_left base] using
    (Reach.root (σ := handoffStrategy d bases start) (start := start))

theorem ho_zero_entry {H B : State → Prop} (d : RegionData G p H B)
    {height : State → Nat} {start : State} (zero_base : height start = 0 → B start)
    (bases : {s // B s} → Strategy G p) (zero : height start = 0) :
    ∃ b : {s // B s}, Reach (handoffStrategy d bases start) start 0
      (.base b (bases b).init) b.val :=
  ⟨⟨start, zero_base zero⟩, ho_base_entry d bases (zero_base zero)⟩

theorem ho_nonloss {H B : State → Prop} {height : State → Nat}
    (c : HandoffOrderConditions G p H B height)
    (base_nonloss : ∀ b : {s // B s}, Nonloss G p b.val)
    {start : State} (initial : H start) : Nonloss G p start :=
  fr_nonloss c.rankConditions base_nonloss initial

theorem ho_finiteWin {H B : State → Prop} {height : State → Nat}
    (c : HandoffOrderConditions G p H B height)
    (base_win : ∀ b : {s // B s}, FiniteWin G p b.val)
    {start : State} (initial : H start) : FiniteWin G p start :=
  fr_finiteWin c.rankConditions base_win initial

theorem ho_exists_winWithin {H B : State → Prop} {height : State → Nat}
    (c : HandoffOrderConditions G p H B height) {bound : Nat}
    (base_win : ∀ b : {s // B s}, ∃ σ : Strategy G p, WinWithin σ b.val bound)
    {start : State} (initial : H start) :
    ∃ σ : Strategy G p, WinWithin σ start (phaseRank G p height start + bound) :=
  fr_exists_winWithin c.rankConditions.region c.rankConditions.ranked base_win initial

/-- A separate initial own phase has budget 1+2k. Its disjointness from H is
normally represented by the fresh-entry flag in the remembered state. -/
noncomputable def entryRank (G : Game State) (p : Player) (height : State → Nat)
    (I : State → Prop) (k : Nat) (s : State) : Nat := by
  classical
  exact if I s then 1 + 2 * k else phaseRank G p height s

theorem entryRank_initial {height : State → Nat} {I : State → Prop} {k : Nat}
    {s : State} (initial : I s) : entryRank G p height I k s = 1 + 2 * k := by
  classical
  exact ite_eq_left initial

theorem HandoffOrderConditions.withEntry {H B : State → Prop}
    {height : State → Nat} (c : HandoffOrderConditions G p H B height)
    (I : State → Prop) (k : Nat) (disjoint : ∀ s, H s → ¬ I s)
    (live : ∀ s, I s → G.winner s = none)
    (entry : ∀ s, I s → G.turn s = p ∧ ∃ t, G.Move s t ∧
      (B t ∨ (H t ∧ G.turn t ≠ p ∧ height t ≤ k))) :
    RankConditions G p (fun s => H s ∨ I s) B (entryRank G p height I k) := by
  classical
  have old : ∀ s, H s → entryRank G p height I k s = phaseRank G p height s :=
    fun s hs => ite_eq_right (disjoint s hs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    exact hs.elim (c.live s) (live s)
  · intro s hs
    rcases hs with hs | hi
    · rw [old s hs]
      exact c.rankConditions.positive s hs
    · simp only [entryRank, ite_eq_left hi]
      omega
  · intro s hs turn
    rcases hs with hs | hi
    · obtain ⟨t, legal, target⟩ := c.rankConditions.own s hs turn
      refine ⟨t, legal, target.imp_right ?_⟩
      rintro ⟨ht, lower⟩
      exact ⟨Or.inl ht, by simpa only [old s hs, old t ht] using lower⟩
    · obtain ⟨t, legal, target⟩ := (entry s hi).2
      refine ⟨t, legal, target.imp_right ?_⟩
      rintro ⟨ht, opposite, bounded⟩
      refine ⟨Or.inl ht, ?_⟩
      rw [old t ht, phaseRank_opponent opposite]
      simp only [entryRank, ite_eq_left hi]
      omega
  · intro s t hs turn legal
    rcases hs with hs | hi
    · refine (c.rankConditions.opponent s t hs turn legal).imp_right ?_
      rintro ⟨ht, lower⟩
      exact ⟨Or.inl ht, by simpa only [old s hs, old t ht] using lower⟩
    · exact False.elim (turn (entry s hi).1)

/-- The initial move is an actual legal own ply, not a memory-only transition.
The optional direct-to-B branch is included in `entry`. -/
theorem ho_withEntry_target_entry {H B I : State → Prop} {height : State → Nat}
    (c : HandoffOrderConditions G p H B height) (k : Nat)
    (disjoint : ∀ s, H s → ¬ I s) (live : ∀ s, I s → G.winner s = none)
    (entry : ∀ s, I s → G.turn s = p ∧ ∃ t, G.Move s t ∧
      (B t ∨ (H t ∧ G.turn t ≠ p ∧ height t ≤ k)))
    (bases : {s // B s} → Strategy G p) {start : State} (initial : I start) :
    ∃ j, j ≤ 1 + 2 * k ∧ ∃ b : {s // B s},
      Reach (handoffStrategy (c.withEntry I k disjoint live entry).region bases start)
        start j (.base b (bases b).init) b.val := by
  have result := fr_exists_target_entry (c.withEntry I k disjoint live entry).region
    (c.withEntry I k disjoint live entry).ranked bases (Or.inr initial)
  simpa only [entryRank_initial initial] using result

end AbstractGame
