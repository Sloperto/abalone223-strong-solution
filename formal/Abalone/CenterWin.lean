import Abalone.CenterCertificate
import AbstractGame.Rank
import AbstractGame.StrategyConfrontation

/-!
# Center strategy and safe central capture: finite wins with uniform bounds

The kernel certificate of `CenterCertificate` supplies FR's local premises for
Black: the region holds Black-turn positions with both Black centers or a safe
central capture, and Gray-turn positions with both Black centers and no Gray
ejection. The only base is a Black winning terminal (bound 0). Hence

* both centers, owner to move: a win within `rhoB` ≤ 7 plies
  (3 / 5 / 7 by the third marble on an end cell / b, i / d, g);
* both centers, opponent to move without an ejection: a win within `rankG` ≤ 8;
* a safe central capture (a move to the previous case): a win within 9.

Gray's statements follow by the actual color symmetry. These are finite-time
wins with uniform budgets; they are not exact distances and say nothing about
positions outside the two hypotheses.
-/

namespace Abalone.CenterWin
open AbstractGame Cell10

theorem rhoB_pos (s : Board) : 0 < rhoB s := by
  unfold rhoB
  repeat' split
  all_goals omega

theorem table_le (s : Board) : table s ≤ 7 := by
  unfold table
  repeat' split
  all_goals omega

theorem board_facts (s : Rules.Position) (live : Rules.winner s = none)
    (centers : RMemory.bothCenters s.val.black = true) :
    (s.val.turn = .first → checkBlack s = true ∧ rhoB s.val ≤ table s.val) ∧
    (s.val.turn = .second →
      checkGray s = true ∧ (RMemory.immediate s.val = true ∨ rankG s ≤ table s.val + 1)) := by
  have checked := checked_board s.val (Rules.live_of_no_winner s live) centers
  unfold checkBoard at checked
  split at checked
  next =>
    constructor
    · intro turn
      simp only [turn, beq_iff_eq, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at checked
      exact checked
    · intro turn
      simp only [turn, beq_iff_eq, reduceCtorEq, ↓reduceIte, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq] at checked
      exact checked
  next h => exact absurd (Rules.live_of_no_winner s live) h

theorem rankG_le_eight (t : Rules.Position) (h : inHG t = true) : rankG t ≤ 8 := by
  simp only [inHG, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨live, turn⟩, centers⟩, quiet⟩ := h
  obtain ⟨_, bound⟩ := (board_facts t live centers).2 turn
  have := table_le t.val
  rcases bound with immediate | bound
  · rw [quiet] at immediate
    contradiction
  · omega

/-- Black's FR region. -/
def Region (s : Rules.Position) : Prop :=
  Rules.winner s = none ∧
    ((s.val.turn = .first ∧
        (RMemory.bothCenters s.val.black = true ∨ ∃ t, Rules.game.Move s t ∧ inHG t = true)) ∨
      inHG s = true)

def Won (s : Rules.Position) : Prop := Rules.winner s = some .first

def rank (s : Rules.Position) : Nat :=
  if s.val.turn = .first then
    (if RMemory.bothCenters s.val.black = true then rhoB s.val else 9)
  else rankG s

theorem rank_gray (t : Rules.Position) (h : inHG t = true) : rank t = rankG t := by
  simp only [inHG, Bool.and_eq_true, beq_iff_eq] at h
  simp [rank, h.1.1.2]

theorem region_of_inHG (t : Rules.Position) (h : inHG t = true) : Region t := by
  refine ⟨?_, Or.inr h⟩
  simp only [inHG, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem gray_turn_of_inHG (t : Rules.Position) (h : inHG t = true) : t.val.turn = .second := by
  simp only [inHG, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem conditions : RankConditions Rules.game .first Region Won rank where
  live _ h := h.1
  positive s _ := by
    unfold rank
    split
    · split
      · exact rhoB_pos _
      · decide
    · unfold rankG
      omega
  own s hs turn := by
    change s.val.turn = .first at turn
    obtain ⟨live, side⟩ := hs
    by_cases centers : RMemory.bothCenters s.val.black = true
    · have checked := ((board_facts s live centers).1 turn).1
      unfold checkBlack at checked
      rw [Bool.or_eq_true] at checked
      rcases checked with immediate | entry
      · obtain ⟨t, legal, won⟩ := (ImmediateWin.winning_move_iff s live).mpr immediate
        refine ⟨t, legal, Or.inl ?_⟩
        change Rules.winner t = some .first
        rw [← turn]
        exact won
      · obtain ⟨t, member, good⟩ := List.any_eq_true.mp entry
        simp only [Bool.and_eq_true, decide_eq_true_eq] at good
        refine ⟨t, ⟨live, member⟩, Or.inr ⟨region_of_inHG t good.1, ?_⟩⟩
        rw [rank_gray t good.1]
        simpa [rank, turn, centers] using good.2
    · have entry : ∃ t, Rules.game.Move s t ∧ inHG t = true := by
        rcases side with ⟨_, centers' | entry⟩ | gray
        · exact absurd centers' centers
        · exact entry
        · rw [gray_turn_of_inHG s gray] at turn
          contradiction
      obtain ⟨t, legal, good⟩ := entry
      refine ⟨t, legal, Or.inr ⟨region_of_inHG t good, ?_⟩⟩
      rw [rank_gray t good]
      have := rankG_le_eight t good
      have nine : rank s = 9 := by simp [rank, turn, centers]
      omega
  opponent s t hs turn legal := by
    change s.val.turn ≠ .first at turn
    obtain ⟨live, side⟩ := hs
    have gray : inHG s = true := by
      rcases side with ⟨turn', _⟩ | gray
      · exact absurd turn' turn
      · exact gray
    have facts := gray
    simp only [inHG, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at facts
    obtain ⟨⟨⟨_, gturn⟩, centers⟩, quiet⟩ := facts
    have checked := ((board_facts s live centers).2 gturn).1
    unfold checkGray at checked
    rw [quiet, Bool.false_or] at checked
    have reply := List.all_eq_true.mp checked t legal.2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at reply
    obtain ⟨⟨⟨tlive, tturn⟩, tcenters⟩, lower⟩ := reply
    refine Or.inr ⟨⟨tlive, Or.inl ⟨tturn, Or.inl tcenters⟩⟩, ?_⟩
    rw [rank_gray s gray]
    simpa [rank, tturn, tcenters] using lower

theorem terminal_winWithin (base : Rules.Position) (won : Won base) :
    WinWithin (defaultStrategy Rules.game .first) base 0 := by
  have only_root : ∀ {n m x}, Reach (defaultStrategy Rules.game .first) base n m x →
      n = 0 ∧ x = base := by
    intro n m x reach
    induction reach with
    | root => exact ⟨rfl, rfl⟩
    | step _ legal _ ih =>
      obtain ⟨_, at_base⟩ := ih
      rw [at_base] at legal
      have live := Rules.game.move_live legal
      change Rules.winner base = none at live
      rw [won] at live
      contradiction
  constructor
  · intro n m x reach
    rw [(only_root reach).2]
    change Rules.winner base ≠ some .second
    rw [won]
    decide
  · intro n m x reach live
    rw [(only_root reach).2] at live
    change Rules.winner base = none at live
    rw [won] at live
    contradiction

theorem region_win (s : Rules.Position) (hs : Region s) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s (rank s) := by
  obtain ⟨σ, win⟩ := fr_exists_winWithin conditions.region conditions.ranked (bound := 0)
    (fun b => ⟨_, terminal_winWithin b.val b.property⟩) hs
  exact ⟨σ, win⟩

theorem WinWithin.mono {σ : Strategy Rules.game .first} {s : Rules.Position} {n m : Nat}
    (win : WinWithin σ s n) (le : n ≤ m) : WinWithin σ s m :=
  ⟨win.1, fun k mem x reach live => Nat.lt_of_lt_of_le (win.2 k mem x reach live) le⟩

/-- Black holds both centers and moves: a win within `rhoB` ≤ 7 plies. -/
theorem black_owner_to_move (s : Rules.Position) (live : Rules.winner s = none)
    (turn : s.val.turn = .first) (centers : RMemory.bothCenters s.val.black = true) :
    (∃ σ : Strategy Rules.game .first, WinWithin σ s (rhoB s.val)) ∧
      rhoB s.val ≤ table s.val := by
  obtain ⟨σ, win⟩ := region_win s ⟨live, Or.inl ⟨turn, Or.inl centers⟩⟩
  refine ⟨⟨σ, ?_⟩, ((board_facts s live centers).1 turn).2⟩
  simpa [rank, turn, centers] using win

/-- Black holds both centers, Gray moves and has no ejection: Black wins
within `rankG` ≤ 8 plies. -/
theorem black_owner_waiting (s : Rules.Position) (live : Rules.winner s = none)
    (turn : s.val.turn = .second) (centers : RMemory.bothCenters s.val.black = true)
    (quiet : RMemory.immediate s.val = false) :
    (∃ σ : Strategy Rules.game .first, WinWithin σ s (rankG s)) ∧ rankG s ≤ table s.val + 1 := by
  have gray : inHG s = true := by
    simp [inHG, live, turn, centers, quiet]
  obtain ⟨σ, win⟩ := region_win s (region_of_inHG s gray)
  refine ⟨⟨σ, by simpa [rank_gray s gray] using win⟩, ?_⟩
  rcases ((board_facts s live centers).2 turn).2 with immediate | bound
  · rw [quiet] at immediate
    contradiction
  · exact bound

/-- A safe central capture for Black: a win within 9 plies. -/
theorem black_safe_entry (s : Rules.Position) (live : Rules.winner s = none)
    (turn : s.val.turn = .first) (entry : ∃ t, Rules.game.Move s t ∧ inHG t = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 9 := by
  obtain ⟨σ, win⟩ := region_win s ⟨live, Or.inl ⟨turn, Or.inr entry⟩⟩
  refine ⟨σ, WinWithin.mono win ?_⟩
  by_cases centers : RMemory.bothCenters s.val.black = true
  · have bound := ((board_facts s live centers).1 turn).2
    have := table_le s.val
    have eq : rank s = rhoB s.val := by simp [rank, turn, centers]
    omega
  · have eq : rank s = 9 := by simp [rank, turn, centers]
    omega

/-! ## Both colors -/

/-- Player `p` holds both centers. -/
def Owns (p : Player) (s : Board) : Bool :=
  match p with
  | .first => RMemory.bothCenters s.black
  | .second => RMemory.bothCenters s.gray

/-- After `p`'s move: `p` holds both centers, the opponent moves and has no ejection. -/
def SafeCenter (p : Player) (t : Rules.Position) : Prop :=
  Rules.winner t = none ∧ t.val.turn = p.other ∧ Owns p t.val = true ∧ RMemory.immediate t.val = false

theorem safeCenter_first (t : Rules.Position) : SafeCenter .first t ↔ inHG t = true := by
  simp [SafeCenter, Owns, inHG, Player.other, and_assoc]

theorem swap_back (s : Rules.Position) : RColorNonloss.colors.swap (ColorSwap.swap s) = s :=
  ColorSwap.swap_involution s

theorem safeCenter_swap (t : Rules.Position) (h : SafeCenter .second t) :
    inHG (ColorSwap.swap t) = true := by
  obtain ⟨live, turn, owns, quiet⟩ := h
  have imm := ImmediateWin.immediate_swap t live
  have live' := ImmediateWin.swap_live t live
  simp only [inHG, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
  refine ⟨⟨⟨live', ?_⟩, owns⟩, by rw [imm, quiet]⟩
  change t.val.turn.other = .second
  rw [turn]
  rfl

/-- Gray's results are Black's results on the color-swapped position. -/
theorem transfer_second {k : Nat} (s : Rules.Position)
    (win : ∃ σ : Strategy Rules.game .first, WinWithin σ (ColorSwap.swap s) k) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s k := by
  obtain ⟨σ, win⟩ := win
  have moved := (RColorNonloss.colors.winWithin_transfer_iff σ (ColorSwap.swap s) k).mpr win
  rw [swap_back] at moved
  exact ⟨_, moved⟩

theorem owner_to_move (p : Player) (s : Rules.Position) (live : Rules.winner s = none)
    (turn : s.val.turn = p) (owns : Owns p s.val = true) :
    ∃ σ : Strategy Rules.game p, WinWithin σ s 7 := by
  cases p with
  | first =>
    obtain ⟨⟨σ, win⟩, le⟩ := black_owner_to_move s live turn owns
    exact ⟨σ, WinWithin.mono win (Nat.le_trans le (table_le _))⟩
  | second =>
    apply transfer_second
    have live' := ImmediateWin.swap_live s live
    have turn' : (ColorSwap.swap s).val.turn = .first := by
      change s.val.turn.other = .first
      rw [turn]
      rfl
    obtain ⟨⟨σ, win⟩, le⟩ := black_owner_to_move (ColorSwap.swap s) live' turn' owns
    exact ⟨σ, WinWithin.mono win (Nat.le_trans le (table_le _))⟩

theorem owner_waiting (p : Player) (s : Rules.Position) (live : Rules.winner s = none)
    (turn : s.val.turn = p.other) (owns : Owns p s.val = true)
    (quiet : RMemory.immediate s.val = false) :
    ∃ σ : Strategy Rules.game p, WinWithin σ s 8 := by
  cases p with
  | first =>
    obtain ⟨⟨σ, win⟩, le⟩ := black_owner_waiting s live turn owns quiet
    have := table_le s.val
    exact ⟨σ, WinWithin.mono win (by omega)⟩
  | second =>
    apply transfer_second
    have live' := ImmediateWin.swap_live s live
    have turn' : (ColorSwap.swap s).val.turn = .second := by
      change s.val.turn.other = .second
      rw [turn]
      rfl
    have quiet' : RMemory.immediate (ColorSwap.swap s).val = false := by
      rw [ImmediateWin.immediate_swap s live, quiet]
    obtain ⟨⟨σ, win⟩, le⟩ := black_owner_waiting (ColorSwap.swap s) live' turn' owns quiet'
    have := table_le (ColorSwap.swap s).val
    exact ⟨σ, WinWithin.mono win (by omega)⟩

theorem safe_entry (p : Player) (s : Rules.Position) (live : Rules.winner s = none)
    (turn : s.val.turn = p) (entry : ∃ t, Rules.game.Move s t ∧ SafeCenter p t) :
    ∃ σ : Strategy Rules.game p, WinWithin σ s 9 := by
  cases p with
  | first =>
    obtain ⟨t, legal, safe⟩ := entry
    exact black_safe_entry s live turn ⟨t, legal, (safeCenter_first t).mp safe⟩
  | second =>
    apply transfer_second
    obtain ⟨t, legal, safe⟩ := entry
    have live' := ImmediateWin.swap_live s live
    have turn' : (ColorSwap.swap s).val.turn = .first := by
      change s.val.turn.other = .first
      rw [turn]
      rfl
    exact black_safe_entry (ColorSwap.swap s) live' turn'
      ⟨ColorSwap.swap t, (ColorSwap.move_iff s t).mp legal, safeCenter_swap t safe⟩

/-- The side to move against a center owner, without an ejection, loses:
it has no nonlosing strategy. -/
theorem waiting_side_loses (p : Player) (s : Rules.Position) (live : Rules.winner s = none)
    (turn : s.val.turn = p.other) (owns : Owns p s.val = true)
    (quiet : RMemory.immediate s.val = false) : ¬ Nonloss Rules.game p.other s := by
  obtain ⟨σ, win⟩ := owner_waiting p s live turn owns quiet
  exact FiniteWin.not_nonloss_other ⟨σ, win.winFrom⟩

end Abalone.CenterWin
