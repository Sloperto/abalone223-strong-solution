import Abalone.DistanceCheck
import AbstractGame.WinTail
import AbstractGame.Composition

/-!
# The distance table is the exact optimal win time

Assuming the distance check at every live position (supplied by
`DistanceColorRep`): the winner of a W or L position with entry k wins within k
plies (`upper`, by induction on k with one-ply composition), and no strategy of
the winner wins within fewer (`lower`, by induction on the budget with strategy
tails; the winner's move must reach a position still won by the winner, which
the strong solution identifies as L).
-/

namespace Abalone.DistanceCheck
open AbstractGame Abalone.StructuralWin Abalone.LevelCheck Abalone.StrongSolution

theorem foldl_stepW (k : Nat) (ts : List Rules.Position) (g ok : Bool) :
    ts.foldl (stepW k) (g, ok) = (g || ts.any (goodW k), ok && ts.all (okW k)) := by
  induction ts generalizing g ok with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, stepW, List.any_cons, List.all_cons]
    rw [ih]
    simp only [Bool.or_assoc, Bool.and_assoc]

theorem foldl_stepL (k : Nat) (ts : List Rules.Position) (g ok : Bool) :
    ts.foldl (stepL k) (g, ok) = (g || ts.any (goodL k), ok && ts.all (okL k)) := by
  induction ts generalizing g ok with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, stepL, List.any_cons, List.all_cons]
    rw [ih]
    simp only [Bool.or_assoc, Bool.and_assoc]

theorem W_eq (s : Rules.Position) : W s = isWb s := by
  unfold W isWb
  rw [(levels 5 s).1]
  cases h : wlev s with
  | none => rfl
  | some j => simp [le?, wlev_le h]

theorem L_eq (s : Rules.Position) : L s = isLb s := by
  unfold L isLb
  rw [(levels 6 s).2]
  cases h : llev s with
  | none => rfl
  | some j => simp [le?, llev_le h]

theorem live_of_isWb {t : Rules.Position} (h : isWb t = true) : Rules.winner t = none := by
  apply Classical.byContradiction
  intro dead
  rw [isWb, wlev_dead dead] at h
  contradiction

theorem live_of_isLb {t : Rules.Position} (h : isLb t = true) : Rules.winner t = none := by
  apply Classical.byContradiction
  intro dead
  rw [isLb, llev_dead dead] at h
  contradiction

theorem ended_iff (t : Rules.Position) : ended t = true ↔ Rules.winner t ≠ none := by
  unfold ended
  cases Rules.winner t <;> simp

theorem check_W {s : Rules.Position} (checked : checkPos s = true) (w : isWb s = true) :
    inRange (dist s.val) = true ∧ (Rules.successors s).any (goodW (dist s.val)) = true ∧
      (Rules.successors s).all (okW (dist s.val)) = true := by
  unfold checkPos at checked
  simp only [w, ↓reduceIte, foldl_stepW, Bool.false_or, Bool.true_and, both, Bool.and_eq_true] at checked
  exact ⟨checked.1, checked.2.1, checked.2.2⟩

theorem check_L {s : Rules.Position} (checked : checkPos s = true) (notW : isWb s = false)
    (l : isLb s = true) :
    inRange (dist s.val) = true ∧ (Rules.successors s).any (goodL (dist s.val)) = true ∧
      (Rules.successors s).all (okL (dist s.val)) = true := by
  unfold checkPos at checked
  simp only [notW, l, Bool.false_eq_true, ↓reduceIte, foldl_stepL, Bool.false_or, Bool.true_and,
    both, Bool.and_eq_true] at checked
  exact ⟨checked.1, checked.2.1, checked.2.2⟩

theorem notW_of_L {s : Rules.Position} (l : L s = true) : isWb s = false := by
  cases h : isWb s with
  | false => rfl
  | true => exact absurd ⟨(W_eq s).trans h, l⟩ (exclusive s)

theorem range_bounds {k : Nat} (h : inRange k = true) : 1 ≤ k ∧ k ≤ 12 := by
  simpa [inRange] using h

theorem upper (cert : ∀ s : Rules.Position, Rules.winner s = none → checkPos s = true) :
    ∀ k (s : Rules.Position), Rules.winner s = none → dist s.val = k →
      (∀ p, s.val.turn = p → W s = true → ∃ σ : Strategy Rules.game p, WinWithin σ s k) ∧
      (∀ p, s.val.turn = p.other → L s = true → ∃ σ : Strategy Rules.game p, WinWithin σ s k) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro s live hk
  constructor
  · intro p turn w
    have wb : isWb s = true := (W_eq s).symm.trans w
    obtain ⟨_, good, _⟩ := check_W (cert s live) wb
    rw [hk] at good
    obtain ⟨t, member, gt⟩ := List.any_eq_true.mp good
    have legal : Rules.game.Move s t := ⟨live, member⟩
    simp only [goodW, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at gt
    rcases gt with ⟨e, k1⟩ | ⟨lt, dk⟩
    · have dead : Rules.winner t ≠ none := (ended_iff t).mp e
      have won : Rules.game.winner t = some p := by
        change Rules.winner t = some p
        rw [Rules.ejection_winner_is_mover legal dead]
        exact congrArg some turn
      have base : ∃ σ : Strategy Rules.game p, WinWithin σ t 0 :=
        ⟨defaultStrategy _ _, terminal_winWithin_zero won _⟩
      have step := move_winWithin turn legal base
      rw [k1]
      exact step
    · have tlive := live_of_isLb lt
      have tturn : t.val.turn = p.other := by rw [StructuralWin.move_turn s t legal, turn]
      have tl : L t = true := (L_eq t).trans lt
      have sub := (ih (dist t.val) (by omega) t tlive rfl).2 p tturn tl
      have step := move_winWithin turn legal sub
      rw [← dk]
      exact step
  · intro p turn l
    have lb : isLb s = true := (L_eq s).symm.trans l
    obtain ⟨range, _, ok⟩ := check_L (cert s live) (notW_of_L l) lb
    rw [hk] at range ok
    have kpos := (range_bounds range).1
    have notTurn : Rules.game.turn s ≠ p := by
      change s.val.turn ≠ p
      rw [turn]
      exact Player.other_ne p
    have all := all_moves_winWithin (k := k - 1) live notTurn fun t legal => by
      have okt := List.all_eq_true.mp ok t legal.2
      simp only [okL, Bool.and_eq_true, decide_eq_true_eq] at okt
      obtain ⟨⟨_, wt⟩, dk⟩ := okt
      have tlive := live_of_isWb wt
      have tturn : t.val.turn = p := by
        rw [StructuralWin.move_turn s t legal, turn, Player.other_other]
      have tw : W t = true := (W_eq t).trans wt
      have sub := (ih (dist t.val) (by omega) t tlive rfl).1 p tturn tw
      exact exists_winWithin_weaken sub (by omega)
    have eq : k - 1 + 1 = k := by omega
    rw [eq] at all
    exact all

theorem lower (cert : ∀ s : Rules.Position, Rules.winner s = none → checkPos s = true) :
    ∀ n (s : Rules.Position) (p : Player), Rules.winner s = none →
      ((W s = true ∧ s.val.turn = p) ∨ (L s = true ∧ s.val.turn = p.other)) →
      ∀ σ : Strategy Rules.game p, WinWithin σ s n → dist s.val ≤ n := by
  intro n
  induction n with
  | zero =>
    intro s p live _ σ win
    exact absurd (win.2 0 _ _ Reach.root live) (Nat.lt_irrefl 0)
  | succ n ih =>
    intro s p live side σ win
    rcases side with ⟨w, turn⟩ | ⟨l, turn⟩
    · have wb : isWb s = true := (W_eq s).symm.trans w
      obtain ⟨_, _, ok⟩ := check_W (cert s live) wb
      have legal : Rules.game.Move s (σ.choose σ.init s) := σ.legal σ.init s live turn
      obtain ⟨τ, tw⟩ := win.step legal (fun _ => rfl)
      have okt := List.all_eq_true.mp ok _ legal.2
      simp only [okW, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
        decide_eq_true_eq] at okt
      obtain ⟨endOk, lOk⟩ := okt
      by_cases tlive : Rules.winner (σ.choose σ.init s) = none
      · have tturn : (σ.choose σ.init s).val.turn = p.other := by
          rw [StructuralWin.move_turn s _ legal, turn]
        by_cases tl : L (σ.choose σ.init s) = true
        · have below := ih _ p tlive (Or.inr ⟨tl, tturn⟩) τ tw
          have isl : isLb (σ.choose σ.init s) = true := (L_eq _).symm.trans tl
          rcases lOk with notL | le
          · rw [isl] at notL
            contradiction
          · omega
        · exfalso
          by_cases tW : W (σ.choose σ.init s) = true
          · have fw := W_finiteWin _ tW
            rw [tturn] at fw
            exact Nonloss.not_finiteWin_other ⟨τ, tw.1⟩ fw
          · have both := draw _ ⟨tlive, tW, tl⟩
            have other : Nonloss Rules.game p.other (σ.choose σ.init s) := by
              cases p
              · exact both.2
              · exact both.1
            exact FiniteWin.not_nonloss_other ⟨τ, tw.winFrom⟩ other
      · have e : ended (σ.choose σ.init s) = true := (ended_iff _).mpr tlive
        rcases endOk with notE | k1
        · rw [e] at notE
          contradiction
        · omega
    · have lb : isLb s = true := (L_eq s).symm.trans l
      obtain ⟨_, good, _⟩ := check_L (cert s live) (notW_of_L l) lb
      obtain ⟨t, member, gt⟩ := List.any_eq_true.mp good
      simp only [goodL, Bool.and_eq_true, beq_iff_eq] at gt
      obtain ⟨wt, dk⟩ := gt
      have legal : Rules.game.Move s t := ⟨live, member⟩
      have notTurn : Rules.game.turn s ≠ p := by
        change s.val.turn ≠ p
        rw [turn]
        exact Player.other_ne p
      obtain ⟨τ, tw⟩ := win.step legal (fun h => absurd h notTurn)
      have tlive := live_of_isWb wt
      have tturn : t.val.turn = p := by
        rw [StructuralWin.move_turn s t legal, turn, Player.other_other]
      have below := ih t p tlive (Or.inl ⟨(W_eq t).trans wt, tturn⟩) τ tw
      omega

end Abalone.DistanceCheck
