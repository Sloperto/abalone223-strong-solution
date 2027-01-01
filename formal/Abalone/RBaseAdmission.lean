import Abalone.RBaseGeometry

/-! Structural bridges from the actual controller's reasons to the independent
foundation predicate. No handoff/nonloss theorem is used by these bridges. -/
namespace Abalone.RFoundation
open AbstractGame Cell10

theorem immediate_admitted {s : Board} (live : Rules.liveBoard s = true)
    (turn : s.turn = .first) (immediate : RMemory.immediate s = true) :
    admitted s = true := by
  simp [admitted, live, turn, immediate]

theorem completion_admitted {s : Board} (live : Rules.liveBoard s = true)
    (turn : s.turn = .first) (completion : RMemory.hasCompletion s = true) :
    admitted s = true := by
  simp [admitted, live, turn, completion]

theorem robust_admitted {s : Board} (live : Rules.liveBoard s = true)
    (robust : RMemory.robust s.black = true)
    (phase : s.turn = .first ∨ RMemory.immediate s = false) : admitted s = true := by
  rcases phase with own | noWin <;> simp_all [admitted]

theorem center_admitted {s : Board} (live : Rules.liveBoard s = true)
    (center : RMemory.bothCenters s.black = true)
    (phase : s.turn = .first ∨ RMemory.immediate s = false) : admitted s = true := by
  exact robust_admitted live (by simp [RMemory.robust, center]) phase

private theorem found_kind {kind : RMemory.GateKind} {s : Board} {ref : RMemory.GateRef}
    (found : RMemory.findGate kind s = some ref) : ref.kind = kind := by
  obtain ⟨sym, _, hit⟩ := List.exists_of_findSome?_eq_some found
  split at hit
  · cases hit
    rfl
  · contradiction

theorem gate_base_admitted {s : Board} {ref : RMemory.GateRef}
    (live : Rules.liveBoard s = true) (gate : RMemory.gate s = some ref)
    (base : ref.kind = .BASE) : admitted s = true := by
  unfold RMemory.gate at gate
  split at gate
  · contradiction
  · rename_i turn
    have gray : s.turn = .second := by
      by_cases h : s.turn = .second
      · exact h
      · exact False.elim (turn (by simpa only [bne_iff_ne] using h))
    split at gate
    · contradiction
    · rename_i guards
      have safe : RMemory.immediate s = false := by
        have both : (RMemory.immediate s || RMemory.bothCenters s.gray) = false := by
          simpa only [Bool.not_eq_true] using guards
        exact (Bool.or_eq_false_iff.mp both).1
      have noGrayCenter : RMemory.bothCenters s.gray = false := by
        have both : (RMemory.immediate s || RMemory.bothCenters s.gray) = false := by
          simpa only [Bool.not_eq_true] using guards
        exact (Bool.or_eq_false_iff.mp both).2
      split at gate
      · rename_i center
        exact center_admitted live center (Or.inr safe)
      · split at gate
        · contradiction
        · rename_i completion
          have noCompletion : RMemory.hasCompletion s = false := by
            simpa only [Bool.not_eq_true] using completion
          split at gate
          · rename_i support
            simp_all [admitted]
          · split at gate
            · rename_i anchorRef anchor
              obtain ⟨sym, member, hit⟩ := List.exists_of_findSome?_eq_some anchor
              split at hit
              · rename_i present
                have framed : Frame4.all.any (fun sym => localFrame (transform sym s)) = true :=
                  List.any_eq_true.mpr ⟨sym, member, by simpa [localFrame, transform, gray] using present⟩
                simp [admitted, live, framed]
              · contradiction
            · obtain ⟨kind, member, hit⟩ := List.exists_of_findSome?_eq_some gate
              have eq := found_kind hit
              have notBase : kind ≠ RMemory.GateKind.BASE := by
                cases kind <;> simp_all
              exact False.elim (notBase (eq.symm.trans base))

theorem initial_handed_admitted {s entry : Board} {reason : RMemory.HandoffReason}
    (live : Rules.liveBoard s = true)
    (hand : RMemory.initialMemory s = .handed reason entry) : admitted s = true := by
  unfold RMemory.initialMemory at hand
  split at hand
  · contradiction
  · rename_i turn
    have black : s.turn = .first := by
      by_cases h : s.turn = .first
      · exact h
      · exact False.elim (turn (by simpa only [bne_iff_ne] using h))
    split at hand
    · rename_i first
      have choices : RMemory.immediate s = true ∨ RMemory.bothCenters s.black = true := by
        simpa only [Bool.or_eq_true] using first
      rcases choices with immediate | center
      · exact immediate_admitted live black immediate
      · exact center_admitted live center (Or.inl black)
    · split at hand
      · rename_i completion
        exact completion_admitted live black completion
      · split at hand
        · rename_i robust
          have shape : RMemory.robust s.black = true := by
            simp only [Bool.and_eq_true] at robust
            exact robust.2
          exact robust_admitted live shape (Or.inl black)
        · contradiction

theorem enter_handed_admitted {s entry : Board} {reason : RMemory.HandoffReason}
    (live : Rules.liveBoard s = true)
    (hand : RMemory.enterActual s = .handed reason entry) : admitted s = true := by
  unfold RMemory.enterActual at hand
  split at hand
  · contradiction
  · rename_i ref found
    split at hand
    · rename_i base
      exact gate_base_admitted live found (by simpa only [beq_iff_eq] using base)
    · contradiction

theorem initial_handed_entry {s entry : Board} {reason : RMemory.HandoffReason}
    (hand : RMemory.initialMemory s = .handed reason entry) : entry = s := by
  unfold RMemory.initialMemory at hand
  split at hand
  · contradiction
  · split at hand
    · cases hand
      rfl
    · split at hand
      · cases hand
        rfl
      · split at hand
        · cases hand
          rfl
        · contradiction

theorem enter_handed_entry {s entry : Board} {reason : RMemory.HandoffReason}
    (hand : RMemory.enterActual s = .handed reason entry) : entry = s := by
  unfold RMemory.enterActual at hand
  split at hand
  · contradiction
  · split at hand
    · cases hand
      rfl
    · contradiction

end Abalone.RFoundation
