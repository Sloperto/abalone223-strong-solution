import Abalone.RGame
import Abalone.RMemoryExamples

namespace Abalone.RulesExamples
open AbstractGame Cell10 Rules

def board (black gray : List Cell10) (turn : Player) : Board :=
  ⟨CellSet.ofList black,CellSet.ofList gray,turn⟩

def p0 : Position := ⟨RMemoryExamples.s0,by decide⟩
def p1 : Position := ⟨RMemoryExamples.s1,by decide⟩
def p2 : Position := ⟨RMemoryExamples.s2,by decide⟩
def p3 : Position := ⟨RMemoryExamples.s3,by decide⟩
def p4 : Position := ⟨RMemoryExamples.s4,by decide⟩
def p5 : Position := ⟨RMemoryExamples.s5,by decide⟩
def p6 : Position := ⟨RMemoryExamples.s6,by decide⟩
def p7 : Position := ⟨RMemoryExamples.s7,by decide⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem published_seven_moves_legal :
    game.Move p0 p1 ∧ game.Move p1 p2 ∧ game.Move p2 p3 ∧ game.Move p3 p4 ∧
    game.Move p4 p5 ∧ game.Move p5 p6 ∧ game.Move p6 p7 := by decide

theorem handoff_is_not_game_termination : winner p7 = none := by decide

def ejectStart : Position := ⟨board [a,b,e] [d,f,h] .first,by decide⟩
def ejectEnd : Position := ⟨board [a,e,h] [d,f] .second,by decide⟩
def slideEnd : Position := ⟨board [b,c,e] [d,f,h] .second,by decide⟩

set_option maxRecDepth 10000 in
theorem actual_ejection_legal : game.Move ejectStart ejectEnd := by decide
theorem actual_ejection_wins : winner ejectEnd = some .first := by decide

set_option maxRecDepth 10000 in
theorem legal_slide_does_not_eject : game.Move ejectStart slideEnd ∧ winner slideEnd = none := by decide

def blocked : Position := ⟨board [a,d,h] [b,e,i] .first,by decide⟩
theorem blocked_not_an_immediate_loss : winner blocked = none := by decide

set_option maxRecDepth 10000 in
theorem blocked_has_no_geometric_move : physicalTargets blocked = [] := by decide

theorem blocked_has_forced_pass :
    successors blocked = [passPosition blocked blocked_not_an_immediate_loss] :=
  forced_pass blocked_not_an_immediate_loss blocked_has_no_geometric_move

def triangleStart : Position := ⟨board [a,b,e] [d,h,i] .first,by decide⟩
def triangleEnd : Position := ⟨board [b,c,f] [d,h,i] .second,by decide⟩

set_option maxRecDepth 10000 in
theorem triangle_group_is_not_a_legal_move : ¬ game.Move triangleStart triangleEnd := by decide

theorem overlapping_board_rejected : validBoard (board [a,b,c] [a,d,e] .first) = false := by decide
theorem wrong_terminal_turn_rejected : validBoard (board [a,b,c] [d,e] .first) = false := by decide

theorem concrete_R_initial_memory : RGame.initialMemory p0 = RMemory.Memory.pending := by decide

end Abalone.RulesExamples
