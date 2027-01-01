import Abalone.RMemory

/-! Structural facts about the actual gate selector. These hold before any
gate safety certificate, and do not define R by successful classification. -/
namespace Abalone.RControllerCover
open AbstractGame Cell10

def gateShapes : List CellSet :=
  [[a,c,e], [a,b,e], [a,b,f], [a,e,h], [b,e,i], [a,f,i], [a,e,j]].map CellSet.ofList

theorem findGate_sound {kind : RMemory.GateKind} {s : Board} {ref : RMemory.GateRef}
    (found : RMemory.findGate kind s = some ref) :
    ref.kind = kind ∧ ref.frame = transform ref.symmetry s ∧
      RMemory.gateMatches ref.kind ref.frame = true := by
  obtain ⟨sym, _, found⟩ := List.exists_of_findSome?_eq_some found
  split at found
  · have eq := Option.some.inj found
    subst ref
    exact ⟨rfl, rfl, by assumption⟩
  · contradiction

theorem gate_turn {s : Board} {ref : RMemory.GateRef}
    (found : RMemory.gate s = some ref) : s.turn = .second := by
  unfold RMemory.gate at found
  split at found
  · contradiction
  · rename_i turn
    by_cases same : s.turn = .second
    · exact same
    · simp only [bne_iff_ne] at turn
      exact False.elim (turn same)

theorem gate_sound {s : Board} {ref : RMemory.GateRef}
    (found : RMemory.gate s = some ref) :
    ref.frame = transform ref.symmetry s ∧
      (ref.kind = .BASE ∨ RMemory.gateMatches ref.kind ref.frame = true) := by
  unfold RMemory.gate at found
  split at found
  · contradiction
  · split at found
    · contradiction
    · split at found
      · have eq := Option.some.inj found
        subst ref
        exact ⟨rfl, Or.inl rfl⟩
      · split at found
        · contradiction
        · split at found
          · have eq := Option.some.inj found
            subst ref
            exact ⟨rfl, Or.inl rfl⟩
          · split at found
            · rename_i result saved anchorChosen
              have same := Option.some.inj found
              obtain ⟨sym, _, anchor⟩ := List.exists_of_findSome?_eq_some anchorChosen
              split at anchor
              · rw [← same, ← Option.some.inj anchor]
                exact ⟨rfl, Or.inl rfl⟩
              · contradiction
            · obtain ⟨kind, _, chosen⟩ := List.exists_of_findSome?_eq_some found
              have sound := findGate_sound chosen
              exact ⟨sound.2.1, Or.inr sound.2.2⟩

theorem gate_nonbase_matches {s : Board} {ref : RMemory.GateRef}
    (found : RMemory.gate s = some ref) (nonbase : ref.kind ≠ .BASE) :
    RMemory.gateMatches ref.kind ref.frame = true :=
  ((gate_sound found).2).resolve_left nonbase

theorem gate_shape {s : Board} {ref : RMemory.GateRef}
    (found : RMemory.gate s = some ref) (nonbase : ref.kind ≠ .BASE) :
    ref.frame.black ∈ gateShapes := by
  have matched := gate_nonbase_matches found nonbase
  rcases ref with ⟨kind, sym, frame⟩
  cases kind <;> simp_all [gateShapes, RMemory.gateMatches, RMemory.exactCells,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  rcases matched.1 with left | right <;> simp_all

theorem gate_no_gray_threat {s : Board} {ref : RMemory.GateRef}
    (found : RMemory.gate s = some ref) :
    RMemory.immediate s = false ∧ RMemory.bothCenters s.gray = false := by
  unfold RMemory.gate at found
  split at found
  · contradiction
  · split at found
    · contradiction
    · rename_i guarded
      cases hi : RMemory.immediate s <;> cases hg : RMemory.bothCenters s.gray <;>
        simp_all only [Bool.false_or, Bool.true_or, Bool.false_eq_true, not_false_eq_true,
          not_true_eq_false, and_self]

theorem gate_nonbase_no_completion {s : Board} {ref : RMemory.GateRef}
    (found : RMemory.gate s = some ref) (nonbase : ref.kind ≠ .BASE) :
    RMemory.hasCompletion s = false := by
  unfold RMemory.gate at found
  split at found
  · contradiction
  · split at found
    · contradiction
    · split at found
      · have eq := Option.some.inj found
        exact False.elim (nonbase (congrArg RMemory.GateRef.kind eq.symm))
      · split at found
        · contradiction
        · rename_i guarded
          cases hc : RMemory.hasCompletion s
          · rfl
          · exact False.elim (guarded hc)

theorem gate_positive {s : Board} {ref : RMemory.GateRef}
    (_found : RMemory.gate s = some ref) (nonbase : ref.kind ≠ .BASE) :
    0 < ref.height := by
  cases ref with
  | mk kind sym frame =>
    cases kind <;> simp_all [RMemory.GateRef.height, RMemory.GateKind.height]

theorem gate_height_bound {s : Board} {ref : RMemory.GateRef}
    (_found : RMemory.gate s = some ref) : ref.height ≤ 3 :=
  RMemory.gate_height_le_three ref

end Abalone.RControllerCover
