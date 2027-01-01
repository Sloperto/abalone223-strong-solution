import Abalone.RTIComplete
import Abalone.RControllerCover

namespace Abalone.RTI
open AbstractGame

theorem source_of_frame (s : Rules.Position) (live : Rules.liveBoard s.val = true)
    (kind : Kind) (ref : RMemory.GateRef) (found : RMemory.gate s.val = some ref)
    (kindEq : ref.kind = kind.gate)
    (black : (transform ref.symmetry s.val).black = kind.shape) :
    Source (s,.active ref) := by
  have counts := live
  simp only [Rules.liveBoard,Bool.and_eq_true,beq_iff_eq] at counts
  have member := XFoundation.triple_cover (transform ref.symmetry s.val).gray
    ((XFoundation.transform_count ref.symmetry s.val.gray).trans counts.2)
  have turn : s.val.turn = .second := RControllerCover.gate_turn found
  have boardEq : board kind ref.symmetry (transform ref.symmetry s.val).gray = s.val := by
    unfold board
    rw [← black]
    have eq : Board.mk (transform ref.symmetry s.val).black
        (transform ref.symmetry s.val).gray .second = transform ref.symmetry s.val := by
      cases s with
      | mk val valid => cases val with
        | mk b g p => cases p <;> simp_all only [transform]
    rw [eq]
    exact transform_involution ref.symmetry s.val
  have entry : RMemory.enterActual s.val = .active ref := by
    unfold RMemory.enterActual
    rw [found]
    have ne : ¬ (ref.kind == .BASE) = true := by
      rw [kindEq]
      cases kind <;> decide
    exact ite_eq_right ne
  refine ⟨kind,ref.symmetry,List.mem_flatMap.mpr ⟨_,member,?_⟩⟩
  simp only [candidate,boardEq,dite_eq_left s.property,entry,kindEq,beq_self_eq_true,ite_true]
  exact List.mem_singleton.mpr rfl

/-- Every live actual controller entry whose kind is T or I is included. This
is an internal selector theorem, separate from covering the original R starts. -/
theorem actual_source (s : Rules.Position) (live : Rules.liveBoard s.val = true)
    (ref : RMemory.GateRef) (found : RMemory.gate s.val = some ref)
    (kind : ref.kind = .T ∨ ref.kind = .I) : Source (s,.active ref) := by
  have nonbase : ref.kind ≠ .BASE := by rcases kind with h | h <;> rw [h] <;> decide
  have matched := RControllerCover.gate_nonbase_matches found nonbase
  rw [(RControllerCover.gate_sound found).1] at matched
  rcases kind with kind | kind
  · apply source_of_frame s live .T ref found kind
    rw [kind] at matched
    simp only [RMemory.gateMatches,Bool.and_eq_true,RMemory.exactCells,beq_iff_eq] at matched
    exact matched.1
  · apply source_of_frame s live .I ref found kind
    rw [kind] at matched
    simp only [RMemory.gateMatches,Bool.and_eq_true,RMemory.exactCells,beq_iff_eq] at matched
    exact matched.1.1

end Abalone.RTI
