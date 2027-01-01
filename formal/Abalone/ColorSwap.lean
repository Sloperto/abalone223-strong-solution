import Abalone.RuleEquivalence

/-!
Color-and-turn relabeling of the actual first-ejection game. The geometric
action is unchanged: moving and opposing occupancies agree before and after
relabeling. The existing relational specification supplies the bridge to the
executable rules, including terminal priority and compulsory pass.
-/

namespace Abalone.ColorSwap
open AbstractGame

theorem disjoint_swap (s : Board) :
    Rules.disjoint s.swapColors = Rules.disjoint s := by
  simp only [Rules.disjoint, Board.swapColors, Bool.and_comm]

theorem live_swap (s : Board) :
    Rules.liveBoard s.swapColors = Rules.liveBoard s := by
  unfold Rules.liveBoard
  rw [disjoint_swap]
  change (Rules.disjoint s && Rules.count s.gray == 3 && Rules.count s.black == 3) = _
  simp only [Bool.and_comm, Bool.and_left_comm]

theorem valid_swap (s : Board) :
    Rules.validBoard s.swapColors = Rules.validBoard s := by
  unfold Rules.validBoard
  rw [live_swap, disjoint_swap]
  have firstSecond : (Player.first == Player.second) = false := by decide
  have secondFirst : (Player.second == Player.first) = false := by decide
  cases ht : s.turn <;>
    simp [Board.swapColors, ht, Player.other, firstSecond, secondFirst, Bool.and_comm]

/-- Exchange both occupancies and the player to move, preserving validity. -/
def swap (s : Rules.Position) : Rules.Position :=
  ⟨s.val.swapColors, by rw [valid_swap]; exact s.property⟩

@[simp] theorem swap_val (s : Rules.Position) : (swap s).val = s.val.swapColors := rfl

@[simp] theorem swap_involution (s : Rules.Position) : swap (swap s) = s :=
  Subtype.ext (Board.swapColors_involution s.val)

theorem swap_turn (s : Rules.Position) :
    Rules.game.turn (swap s) = (Rules.game.turn s).other := rfl

/-- Winner relabeling requires a valid position: two depleted colors are
excluded, so the executable winner's priority cannot break this identity. -/
theorem swap_winner (s : Rules.Position) :
    Rules.game.winner (swap s) = (Rules.game.winner s).map Player.other := by
  have valid := s.property
  simp only [Rules.validBoard, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at valid
  rcases valid with live | ⟨_, ⟨⟨hb,hg⟩,_⟩ | ⟨⟨hb,hg⟩,_⟩⟩
  · have swappedLive : Rules.liveBoard (swap s).val = true := by
      rw [swap_val, live_swap]
      exact live
    change Rules.boardWinner (swap s).val = (Rules.boardWinner s.val).map Player.other
    rw [Rules.live_board_no_winner s.val live,
      Rules.live_board_no_winner (swap s).val swappedLive]
    rfl
  · simp [Rules.game, Rules.winner, swap, Rules.boardWinner, Board.swapColors,
      hb, hg, Player.other]
  · simp [Rules.game, Rules.winner, swap, Rules.boardWinner, Board.swapColors,
      hb, hg, Player.other]

theorem spec_live_swap (s : Board) : MoveSpec.Live s.swapColors ↔ MoveSpec.Live s := by
  simp only [MoveSpec.Live, Board.swapColors]
  constructor
  · rintro ⟨disjoint, gray, black⟩
    exact ⟨fun cell h => disjoint cell ⟨h.2,h.1⟩,black,gray⟩
  · rintro ⟨disjoint, black, gray⟩
    exact ⟨fun cell h => disjoint cell ⟨h.2,h.1⟩,gray,black⟩

@[simp] theorem moving_swap (s : Board) : MoveSpec.moving s.swapColors = MoveSpec.moving s := by
  cases s with | mk black gray turn => cases turn <;> rfl

@[simp] theorem opposing_swap (s : Board) :
    MoveSpec.opposing s.swapColors = MoveSpec.opposing s := by
  cases s with | mk black gray turn => cases turn <;> rfl

theorem spec_result_swap (player : Player) (ownResult otherResult black gray : CellSet) :
    MoveSpec.Result player.other ownResult otherResult gray black ↔
      MoveSpec.Result player ownResult otherResult black gray := by
  cases player <;> simp only [Player.other, MoveSpec.Result, and_comm]

theorem spec_legal_forward {source target : Board} (legal : MoveSpec.LegalMove source target) :
    MoveSpec.LegalMove source.swapColors target.swapColors := by
  obtain ⟨live,turn,selected,axis,dir,ownResult,otherResult,formation,unit,action,result⟩ := legal
  refine ⟨(spec_live_swap source).mpr live,congrArg Player.other turn,
    selected,axis,dir,ownResult,otherResult,formation,unit,?_,?_⟩
  · simpa only [moving_swap, opposing_swap] using action
  · exact (spec_result_swap source.turn ownResult otherResult target.black target.gray).mpr result

theorem spec_legal_iff (source target : Board) :
    MoveSpec.LegalMove source target ↔ MoveSpec.LegalMove source.swapColors target.swapColors := by
  constructor
  · exact spec_legal_forward
  · intro legal
    simpa only [Board.swapColors_involution] using spec_legal_forward legal

theorem spec_pass_forward {source target : Board} (pass : MoveSpec.Pass source target) :
    MoveSpec.Pass source.swapColors target.swapColors := by
  obtain ⟨live,absent,black,gray,turn⟩ := pass
  refine ⟨(spec_live_swap source).mpr live,?_,gray,black,congrArg Player.other turn⟩
  rintro ⟨next,legal⟩
  have original := spec_legal_forward legal
  simp only [Board.swapColors_involution] at original
  exact absent ⟨next.swapColors,original⟩

theorem spec_pass_iff (source target : Board) :
    MoveSpec.Pass source target ↔ MoveSpec.Pass source.swapColors target.swapColors := by
  constructor
  · exact spec_pass_forward
  · intro pass
    simpa only [Board.swapColors_involution] using spec_pass_forward pass

theorem spec_turn_iff (source target : Board) :
    MoveSpec.Turn source target ↔ MoveSpec.Turn source.swapColors target.swapColors := by
  exact or_congr (spec_legal_iff source target) (spec_pass_iff source target)

/-- Full executable Move equivalence: includes ejection/termination and
compulsory pass, via the already proved independent Turn equivalence. -/
theorem move_iff (source target : Rules.Position) :
    Rules.game.Move source target ↔ Rules.game.Move (swap source) (swap target) := by
  rw [RuleEquivalence.game_move_iff, RuleEquivalence.game_move_iff]
  exact spec_turn_iff source.val target.val

end Abalone.ColorSwap
