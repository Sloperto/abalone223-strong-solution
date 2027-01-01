import Abalone.RMemory

/-!
Concrete controller reductions for the published seven-ply example. These
prove board encodings, frame-dependent named actions, and deterministic memory
updates. They do not assert legality in an Abalone game, geometric descent for
all replies, or a winning/nonloss base strategy.
-/

namespace Abalone.RMemoryExamples

open AbstractGame
open Cell10
open RMemory

def board (black gray : List Cell10) (turn : Player) : Board :=
  ⟨CellSet.ofList black, CellSet.ofList gray, turn⟩

def s0 : Board := board [a,b,j] [d,f,g] .first
def s1 : Board := board [a,e,j] [d,f,g] .second
def s2 : Board := board [a,e,j] [f,g,h] .first
def s3 : Board := board [e,i,j] [f,g,h] .second
def s4 : Board := board [e,i,j] [d,f,g] .first
def s5 : Board := board [e,h,j] [d,f,g] .second
def s6 : Board := board [e,h,j] [a,f,g] .first
def s7 : Board := board [d,e,j] [a,f,g] .second

def m0 : Memory := initialMemory s0
def m1 : Memory := update m0 s0 s1
def m2 : Memory := update m1 s1 s2
def m3 : Memory := update m2 s2 s3
def m4 : Memory := update m3 s3 s4
def m5 : Memory := update m4 s4 s5
def m6 : Memory := update m5 s5 s6
def m7 : Memory := update m6 s6 s7

theorem initial_pending : m0 = .pending := by decide

theorem first_gate_CJ_I : m1 = .active (makeRef .CJ .I s1) := by decide
theorem first_opponent_preserves : m2 = m1 := by decide
theorem first_response : decision m2 s2 = .response (action [a,e] [e,i]) := by decide

theorem second_gate_N_R : m3 = .active (makeRef .N .R s3) := by decide
theorem second_opponent_preserves : m4 = m3 := by decide
theorem second_response : decision m4 s4 = .response (action [i] [h]) := by decide

theorem third_gate_T_H : m5 = .active (makeRef .T .H s5) := by decide
theorem third_opponent_preserves : m6 = m5 := by decide
theorem third_response : decision m6 s6 = .response (action [h] [d]) := by decide

theorem final_base : m7 = .handed (.BASE (makeRef .BASE .I s7)) s7 := by decide

theorem final_handoff_stays_fixed (s t : Board) : update m7 s t = m7 := by
  rw [final_base]
  exact handed_lock _ _ _ _

/-- The constructor's target gate is measured inside the old R frame. -/
theorem normalized_target_ref_is_L :
    gate (transform .R s5) = some (makeRef .T .L (transform .R s5)) := by decide

theorem actual_target_ref_is_H : gate s5 = some (makeRef .T .H s5) := by decide

/-- Copying the normalized reference as an actual reference requests a marble
absent from the actual source. This is a positive geometric counterexample to
that copying rule, independently of any full game Move relation. -/
theorem normalized_ref_gives_wrong_action :
    responseAction (makeRef .T .L (transform .R s5)) s6 =
      some (action [a] [e]) ∧ s6.black.has a = false := by decide

theorem actual_ref_gives_present_origin :
    responseAction (makeRef .T .H s5) s6 = some (action [h] [d]) ∧
      s6.black.has h = true := by decide

theorem frame_composition_explains_difference : Frame4.compose .R .L = .H := rfl

def waiting : Board := board [a,c,f] [d,e,g] .second
def afterGray : Board := board [a,c,f] [d,e,j] .first
def fictitiousGray : Board := board [a,c,f] [d,e,j] .second

theorem retained_T_L : gate waiting = some (makeRef .T .L waiting) := by decide
theorem recomputing_gate_loses_reference : gate fictitiousGray = none := by decide
theorem old_reference_still_supplies_action :
    decision (.active (makeRef .T .L waiting)) afterGray =
      .response (action [c] [g]) := by decide

end Abalone.RMemoryExamples
