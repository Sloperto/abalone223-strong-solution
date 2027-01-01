import AbstractGame.StrategyConfrontation

/-! Current-mover residual draw closure, reduced to the existing NL handoff.
The abstract Game does not alternate turns by definition. The needed role
change is explicit, as is the terminal exit not covered by nonterminal DN.
No stored outcome labels or finite game enumeration enter these theorems. -/
universe u
namespace AbstractGame.DrawClosure
variable {State : Type u} {G : Game State} {W L : State → Prop}

def Z (G : Game State) (W L : State → Prop) (s : State) : Prop :=
  G.winner s = none ∧ ¬ W s ∧ ¬ L s

/-- No residual-closure assumption occurs in this boundary contract: S0 will
derive such closure from actual current-player nonloss and prior W wins. -/
structure Boundary (G : Game State) (W L : State → Prop) where
  alternating : ∀ {s t}, G.Move s t → G.winner t = none →
    G.turn t = (G.turn s).other
  immediate : ∀ {s t}, G.Move s t → G.winner t = some (G.turn s) → W s
  dn : ∀ {s t}, G.Move s t → G.winner t = none → L t → W s

def Base (G : Game State) (W : State → Prop) (p : Player) (s : State) : Prop :=
  (W s ∧ G.turn s = p) ∨ G.winner s = some p

theorem base_nonloss (w_nonloss : ∀ s, W s → Nonloss G (G.turn s) s)
    (p : Player) (s : State) (base : Base G W p s) : Nonloss G p s := by
  rcases base with ⟨win, turn⟩ | terminal
  · simpa only [turn] using w_nonloss s win
  · exact winning_terminal_nonloss terminal

noncomputable def region (d : Boundary G W L)
    (keep : ∀ s, Z G W L s → ∃ t, G.Move s t ∧ Z G W L t)
    (p : Player) : RegionData G p (Z G W L) (Base G W p) where
  live _ hs := hs.1
  own s hs _ := by
    obtain ⟨t, legal, residual⟩ := keep s hs
    exact ⟨t, legal, Or.inl residual⟩
  opponent s t hs turn legal := by
    have opposite : G.turn s = p.other := by
      cases p <;> cases eq : G.turn s <;> simp_all [Player.other]
    cases won : G.winner t with
    | none =>
      have tturn : G.turn t = p := by
        simpa only [opposite, Player.other_other] using d.alternating legal won
      have notL : ¬ L t := fun ht => hs.2.1 (d.dn legal won ht)
      by_cases win : W t
      · exact Or.inr (Or.inl ⟨win, tturn⟩)
      · exact Or.inl ⟨won, win, notL⟩
    | some q =>
      by_cases own : q = p
      · exact Or.inr (Or.inr (by simpa only [own] using won))
      · have eq : q = p.other := by
          cases p <;> cases q <;> simp_all [Player.other]
        have mover : G.winner t = some (G.turn s) := by
          simpa only [opposite, eq] using won
        exact False.elim (hs.2.1 (d.immediate legal mover))

/-- ZD's core only needs prior W nonloss, not a stronger finite-win premise.
Both players' conclusions refer to the very same residual start s. -/
theorem nonloss (d : Boundary G W L)
    (keep : ∀ s, Z G W L s → ∃ t, G.Move s t ∧ Z G W L t)
    (w_nonloss : ∀ s, W s → Nonloss G (G.turn s) s)
    {s : State} (residual : Z G W L s) (p : Player) : Nonloss G p s := by
  exact nl_nonloss (region d keep p)
    (fun b => base_nonloss w_nonloss p b.val b.property) residual

theorem both_nonloss (d : Boundary G W L)
    (keep : ∀ s, Z G W L s → ∃ t, G.Move s t ∧ Z G W L t)
    (w_nonloss : ∀ s, W s → Nonloss G (G.turn s) s)
    {s : State} (residual : Z G W L s) :
    Nonloss G .first s ∧ Nonloss G .second s :=
  ⟨nonloss d keep w_nonloss residual .first, nonloss d keep w_nonloss residual .second⟩

/-- S0 follows the safe current mover's actual first choice, retaining the
updated memory at its successor. No `keep` or draw conclusion is assumed.
Prior W finite wins exclude an opponent W successor by confrontation. -/
theorem s0_chosen (d : Boundary G W L)
    (w_win : ∀ t, W t → FiniteWin G (G.turn t) t)
    {s : State} (residual : Z G W L s)
    (σ : Strategy G (G.turn s)) (safe : SafeFrom σ s) :
    G.Move s (σ.choose σ.init s) ∧ Z G W L (σ.choose σ.init s) := by
  let t := σ.choose σ.init s
  have legal : G.Move s t := σ.legal σ.init s residual.1 rfl
  have reached : Reach σ s 1 (σ.update σ.init s t) t :=
    Reach.step Reach.root legal (fun _ => rfl)
  have live : G.winner t = none := by
    cases won : G.winner t with
    | none => rfl
    | some q =>
      have own : q = G.turn s := safe.terminal_winner reached won
      exact False.elim (residual.2.1 (d.immediate legal (by simpa only [own] using won)))
  have noL : ¬ L t := fun loss => residual.2.1 (d.dn legal live loss)
  have noW : ¬ W t := by
    intro win
    have opposite : G.turn t = (G.turn s).other := d.alternating legal live
    have wins : FiniteWin G (G.turn s).other t := by
      simpa only [opposite] using w_win t win
    exact (safe.tail_nonloss reached).not_finiteWin_other wins
  exact ⟨legal, live, noW, noL⟩

theorem s0_has_z_successor (d : Boundary G W L)
    (w_win : ∀ t, W t → FiniteWin G (G.turn t) t)
    {s : State} (residual : Z G W L s) (current : Nonloss G (G.turn s) s) :
    ∃ t, G.Move s t ∧ Z G W L t := by
  obtain ⟨σ, safe⟩ := current
  exact ⟨σ.choose σ.init s, s0_chosen d w_win residual σ safe⟩

/-- S0 supplies ZD's successor hypothesis rather than assuming it. Both safe
strategies then start at the same original residual position. -/
theorem both_nonloss_from_current (d : Boundary G W L)
    (w_win : ∀ t, W t → FiniteWin G (G.turn t) t)
    (current : ∀ t, Z G W L t → Nonloss G (G.turn t) t)
    {s : State} (residual : Z G W L s) :
    Nonloss G .first s ∧ Nonloss G .second s := by
  apply both_nonloss d (fun t hz => s0_has_z_successor d w_win hz (current t hz))
    (fun t win => ?_) residual
  obtain ⟨σ, wins⟩ := w_win t win
  exact ⟨σ, wins.1⟩

end AbstractGame.DrawClosure
