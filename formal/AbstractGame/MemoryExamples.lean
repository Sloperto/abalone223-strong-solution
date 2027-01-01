import AbstractGame.MemoryTransfer
import AbstractGame.Examples

/-!
Semantic checks for deterministic auxiliary memory. These examples concern the
abstract interface only; they do not instantiate an Abalone gate or frame.
-/

namespace AbstractGame.MemoryExamples

/-- All board choices are legal. The auxiliary bit can affect a choice while
the observed board is unchanged. This is an implementation example, not a
claim that memory is necessary for winning this game. -/
def choiceGame : Game Bool where
  turn _ := .first
  winner _ := none
  Move _ _ := True
  move_live _ := rfl
  live_move _ _ := ⟨false, trivial⟩

def toggle : MemoryExtension choiceGame Bool where
  update a _ _ := !a

def toggleStrategy : Strategy toggle.game .first where
  Memory := Unit
  init := ()
  choose _ x := (x.2, !x.2)
  update _ _ _ := ()
  legal _ _ _ _ := ⟨trivial, rfl⟩

def remembered : Strategy choiceGame .first := toggle.lower toggleStrategy false

theorem remembered_first_step :
    Reach remembered false 1 (true, ()) false :=
  Reach.step Reach.root trivial (fun _ => rfl)

theorem remembered_second_step :
    Reach remembered false 2 (false, ()) true :=
  Reach.step remembered_first_step trivial (fun _ => rfl)

/-- The very same observed board is reached with two distinct auxiliary values,
and the lowered strategy makes distinct choices there. -/
theorem remembered_same_board_different_choice :
    Reach remembered false 0 (false, ()) false ∧
    Reach remembered false 1 (true, ()) false ∧
    remembered.choose (false, ()) false = false ∧
    remembered.choose (true, ()) false = true :=
  ⟨Reach.root, remembered_first_step, rfl, rfl⟩

theorem no_stationary_choice_matches_these_prefixes :
    ¬ ∃ f : Bool → Bool,
      f false = remembered.choose (false, ()) false ∧
      f false = remembered.choose (true, ()) false := by
  rintro ⟨f, first, second⟩
  have impossible : false = true := first.symm.trans second
  cases impossible

/-- The first actual move lifts at ply one with its fixed new auxiliary value. -/
theorem remembered_lifts_same_ply :
    Reach toggleStrategy (false, false) 1 () (false, true) :=
  toggle.reach_lift toggleStrategy remembered_first_step

/-- The supplied initial auxiliary bit is fixed at ply zero. -/
theorem initial_aux_is_fixed :
    ¬ Reach remembered false 0 (true, ()) false := by
  intro reach
  have initial : ∀ {n : Nat} {m : remembered.Memory} {s : Bool},
      Reach remembered false n m s → n = 0 → m = (false, ()) := by
    intro n m s h
    refine Reach.rec (σ := remembered) (start := false)
      (motive := fun n m _ _ => n = 0 → m = (false, ())) ?_ ?_ h
    · intro _; rfl
    · intro n m s t _ _ _ _ impossible
      omega
  have impossible := congrArg Prod.fst (initial reach rfl)
  cases impossible

theorem remembered_nonloss : Nonloss choiceGame .first false := by
  apply toggle.nonloss_lower (a0 := false)
  refine ⟨toggleStrategy, ?_⟩
  intro n m x _
  change (none : Option Player) ≠ some Player.first.other
  simp

def escapeExtension : MemoryExtension Examples.escapeGame Bool where
  update a _ _ := !a

/-- This includes every legal opponent reply, in particular the losing exit. -/
theorem every_escape_reply_lifts (a : Bool) (t : Examples.Escape)
    (legal : Examples.escapeGame.Move .waiting t) :
    escapeExtension.game.Move (.waiting, a) (t, !a) :=
  escapeExtension.move_lift a legal

theorem both_escape_replies_lift :
    escapeExtension.game.Move (.waiting, false) (.waiting, true) ∧
    escapeExtension.game.Move (.waiting, false) (.loss, true) :=
  ⟨every_escape_reply_lifts false .waiting rfl,
    every_escape_reply_lifts false .loss rfl⟩

/-- A legal board reply does not allow the opponent to choose the new bit. -/
theorem arbitrary_aux_target_rejected :
    ¬ escapeExtension.game.Move (.waiting, false) (.loss, false) := by
  intro legal
  have impossible : false = true := legal.2
  cases impossible

theorem escape_winner_preserved (a : Bool) :
    escapeExtension.game.winner (.loss, a) = some .second := rfl

theorem escape_terminal_has_no_move (a b : Bool) (t : Examples.Escape) :
    ¬ escapeExtension.game.Move (.loss, a) (t, b) := by
  intro legal
  have impossible : Examples.Escape.loss = .waiting := legal.1
  cases impossible

theorem escape_extension_not_nonloss (a : Bool) :
    ¬ Nonloss escapeExtension.game .first (.waiting, a) := by
  intro safe
  exact Examples.escape_not_nonloss (escapeExtension.nonloss_lower safe)

/-- A deliberately unsound abstraction drops the opponent's losing exit while
retaining the same turn and winner functions. Move soundness alone is too weak. -/
def prunedEscape : Game Examples.Escape where
  turn := Examples.escapeGame.turn
  winner := Examples.escapeGame.winner
  Move s t := s = .waiting ∧ t = .waiting
  move_live h := by simp [Examples.escapeGame, h.1]
  live_move s live := by
    cases s with
    | waiting => exact ⟨.waiting, rfl, rfl⟩
    | loss => contradiction

def prunedStrategy : Strategy prunedEscape .first where
  Memory := Unit
  init := ()
  choose _ _ := .waiting
  update _ _ _ := ()
  legal _ _ _ turn := by contradiction

theorem pruned_reach_waiting {n : Nat} {m : Unit} {s : Examples.Escape}
    (reach : Reach prunedStrategy .waiting n m s) : s = .waiting := by
  refine Reach.rec (σ := prunedStrategy) (start := .waiting)
    (motive := fun _ _ s _ => s = .waiting) ?_ ?_ reach
  · rfl
  · intro n m s t _ legal _ _
    exact legal.2

theorem pruned_nonloss : Nonloss prunedEscape .first .waiting := by
  refine ⟨prunedStrategy, ?_⟩
  intro n m s reach
  have eq := pruned_reach_waiting reach
  simp [eq, prunedEscape, Examples.escapeGame, Player.other]

theorem pruned_moves_are_real {s t : Examples.Escape}
    (legal : prunedEscape.Move s t) : Examples.escapeGame.Move s t := legal.1

theorem pruned_losing_reply_missing :
    Examples.escapeGame.Move .waiting .loss ∧
    ¬ prunedEscape.Move .waiting .loss := by
  refine ⟨rfl, ?_⟩
  intro legal
  cases legal.2

/-- A positive Lean counterexample to transferring nonloss from a mere
subrelation of legal moves; the missing universal reply condition matters. -/
theorem sound_moves_alone_do_not_transfer_nonloss :
    Nonloss prunedEscape .first .waiting ∧
    ¬ Nonloss Examples.escapeGame .first .waiting :=
  ⟨pruned_nonloss, Examples.escape_not_nonloss⟩

end AbstractGame.MemoryExamples
