import Abalone.RSource
import Abalone.XBaseGeometry
import Abalone.RControllerCover

/-! The first real Black ply is a separate obligation from gate descent.
RSource is the original domain, not defined by this successful entry test.
The selected arrival must be an actual legal successor recognized by the
actual controller. No stored outcome or assumed base nonloss is queried. -/
namespace Abalone.REntry
open AbstractGame

def candidate (black gray : CellSet) : Board := ⟨black, gray, .first⟩

def candidates (black : CellSet) : List Board :=
  XFoundation.triples.map (candidate black)

theorem source_cover {s : Board} (h : RSource.admitted s = true) :
    ∃ black, black ∈ XFoundation.triples ∧ s ∈ candidates black := by
  have live := RSource.admitted_live h
  have turn := RSource.admitted_turn h
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at live
  refine ⟨s.black, XFoundation.triple_cover s.black live.1.2, ?_⟩
  apply List.mem_map.mpr
  refine ⟨s.gray, XFoundation.triple_cover s.gray live.2, ?_⟩
  cases s
  simp_all [candidate]

def hasGate (t : Rules.Position) : Bool := Rules.liveBoard t.val && (RMemory.gate t.val).isSome

def checkBoard (s : Board) : Bool :=
  if live : Rules.liveBoard s = true then
    if RMemory.initialMemory s == .pending then
      let p : Rules.Position := ⟨s, by simp only [Rules.validBoard, live, Bool.true_or]⟩
      (Rules.successors p).any hasGate || !RSource.admitted s
    else true
  else true

def checkFamily (black : CellSet) : Bool := (candidates black).all checkBoard

/-- Reorder an implication without weakening it. The potentially expensive
original source predicate is needed only if a live gate entry was not found. -/
theorem reordered_implication (source available : Bool) :
    (if source then available else true) = (available || !source) := by
  cases source <;> cases available <;> rfl

end Abalone.REntry
