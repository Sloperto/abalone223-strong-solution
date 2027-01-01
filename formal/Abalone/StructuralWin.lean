import Abalone.CenterWin
import AbstractGame.Composition

/-!
# Boundary-distance levels: every structural win and loss is a bounded finite win

v1.1 section 4.1 measures the distance c to the boundary. For the side to move:

* `wle 0`: an immediate ejection or both centers; `lle 0`: the opponent holds
  both centers and there is no immediate ejection;
* `wle (k+1)`: `wle k`, or live with a move into `lle k`;
* `lle (k+1)`: `lle k`, or live with every move (forced pass included) into `wle k`.

Only the rules and occupancy tests are used; no outcome labels. The base levels
are the one-ply and center theorems; each further level is one composition step.
`W := wle 5` and `L := lle 6` are the structural win and loss lists. This file
proves they are finite wins of the side to move and of its opponent; it does not
prove that they exhaust the wins and losses (the complement being drawn).
-/

namespace Abalone.StructuralWin
open AbstractGame Abalone.CenterWin

mutual
/-- The side to move wins with boundary distance at most `k`. -/
def wle : Nat → Rules.Position → Bool
  | 0, s => (Rules.winner s == none) && (RMemory.immediate s.val || Owns s.val.turn s.val)
  | k + 1, s => wle k s || ((Rules.winner s == none) && (Rules.successors s).any (lle k))

/-- The side to move loses with boundary distance at most `k`. -/
def lle : Nat → Rules.Position → Bool
  | 0, s => (Rules.winner s == none) && Owns s.val.turn.other s.val && !RMemory.immediate s.val
  | k + 1, s => lle k s || ((Rules.winner s == none) && (Rules.successors s).all (wle k))
end

/-- Time budgets: a win at level k within `wb k`, a loss within `lb k`. -/
def wb : Nat → Nat
  | 0 => 7
  | k + 1 => max (wb k) (lb k + 1)
where lb : Nat → Nat
  | 0 => 8
  | k + 1 => max (lb k) (wb k + 1)

theorem wb_five : wb 5 = 13 := by decide
theorem lb_six : wb.lb 6 = 14 := by decide

theorem move_turn (s t : Rules.Position) (legal : Rules.game.Move s t) :
    t.val.turn = s.val.turn.other :=
  Rules.move_turn legal

theorem sound : ∀ k,
    (∀ (p : Player) (s : Rules.Position), s.val.turn = p → wle k s = true →
      ∃ σ : Strategy Rules.game p, WinWithin σ s (wb k)) ∧
    (∀ (p : Player) (s : Rules.Position), s.val.turn = p.other → lle k s = true →
      ∃ σ : Strategy Rules.game p, WinWithin σ s (wb.lb k)) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro p s turn h
      simp only [wle, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
      obtain ⟨live, immediate | owns⟩ := h
      · subst turn
        exact ⟨_, (ImmediateWin.immediate_winWithin_one s live immediate).weaken (by decide)⟩
      · rw [turn] at owns
        exact owner_to_move p s live turn owns
    · intro p s turn h
      simp only [lle, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨live, owns⟩, quiet⟩ := h
      rw [turn, Player.other_other] at owns
      exact owner_waiting p s live turn owns quiet
  | succ k ih =>
    constructor
    · intro p s turn h
      simp only [wle, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with lower | ⟨live, entry⟩
      · exact exists_winWithin_weaken (ih.1 p s turn lower) (Nat.le_max_left _ _)
      · obtain ⟨t, member, lost⟩ := List.any_eq_true.mp entry
        have legal : Rules.game.Move s t := ⟨live, member⟩
        have tturn : t.val.turn = p.other := by rw [move_turn s t legal, turn]
        have win := move_winWithin turn legal (ih.2 p t tturn lost)
        exact exists_winWithin_weaken win (Nat.le_max_right _ _)
    · intro p s turn h
      simp only [lle, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with lower | ⟨live, every⟩
      · exact exists_winWithin_weaken (ih.2 p s turn lower) (Nat.le_max_left _ _)
      · have notTurn : Rules.game.turn s ≠ p := by
          change s.val.turn ≠ p
          rw [turn]
          exact Player.other_ne p
        have win := all_moves_winWithin live notTurn fun t legal => by
          have tturn : t.val.turn = p := by rw [move_turn s t legal, turn, Player.other_other]
          exact ih.1 p t tturn (List.all_eq_true.mp every t legal.2)
        exact exists_winWithin_weaken win (Nat.le_max_right _ _)

/-- The structural win list of the side to move. -/
def W (s : Rules.Position) : Bool := wle 5 s

/-- The structural loss list of the side to move. -/
def L (s : Rules.Position) : Bool := lle 6 s

theorem W_winWithin (s : Rules.Position) (h : W s = true) :
    ∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 13 := by
  have := (sound 5).1 s.val.turn s rfl h
  rwa [wb_five] at this

theorem L_winWithin (s : Rules.Position) (h : L s = true) :
    ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 14 := by
  have := (sound 6).2 s.val.turn.other s (Player.other_other _).symm h
  rwa [lb_six] at this

theorem W_finiteWin (s : Rules.Position) (h : W s = true) : FiniteWin Rules.game s.val.turn s :=
  let ⟨σ, win⟩ := W_winWithin s h
  ⟨σ, win.winFrom⟩

theorem L_finiteWin (s : Rules.Position) (h : L s = true) :
    FiniteWin Rules.game s.val.turn.other s :=
  let ⟨σ, win⟩ := L_winWithin s h
  ⟨σ, win.winFrom⟩

/-- In a structural loss the side to move has no nonlosing strategy. -/
theorem L_not_nonloss (s : Rules.Position) (h : L s = true) :
    ¬ Nonloss Rules.game s.val.turn s := by
  have := FiniteWin.not_nonloss_other (L_finiteWin s h)
  rwa [Player.other_other] at this

/-- The two lists are disjoint. -/
theorem W_L_disjoint (s : Rules.Position) (w : W s = true) : L s = false := by
  cases l : L s with
  | false => rfl
  | true =>
    obtain ⟨σ, win⟩ := W_finiteWin s w
    exact absurd ⟨σ, win.1⟩ (L_not_nonloss s l)

end Abalone.StructuralWin
