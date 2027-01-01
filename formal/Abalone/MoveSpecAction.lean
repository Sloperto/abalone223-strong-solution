import Abalone.MoveSpecOperations
import Abalone.RawValidity

namespace Abalone.RuleEquivalence

theorem action_sound (own other ownResult otherResult : CellSet)
    (selected : List Cell10) (axis : Option MoveSpec.Vector) (dir : MoveSpec.Vector)
    (size : selected.length ≤ 3)
    (action : MoveSpec.Action own other selected axis dir ownResult otherResult) :
    Rules.applySegment ⟨own,other,.first⟩ ⟨selected,axis⟩ dir = some (ownResult,otherResult) := by
  obtain ⟨landed,chosen,translation,ownVacant,rearranged,motion⟩ := action
  have allOwn := (allOwn_iff own selected).mp chosen
  have mapped := translate_sound translation
  rw [entries_eq] at ownVacant
  have ownClear := (vacant_iff _ _).mp ownVacant
  have ownEq := (rearrange_iff _ _ _ _).mp rearranged
  rw [ownEq]
  rcases motion with slide | push
  · obtain ⟨otherVacant,rfl⟩ := slide
    rw [entries_eq] at otherVacant
    have otherClear := (vacant_iff _ _).mp otherVacant
    simp_all only [Rules.applySegment,Rules.own,Rules.opponent,beq_self_eq_true,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,bind,Option.bind]
  · obtain ⟨line,front,pushed,last,shifted,axisEq,inline,entryEq,run,nonempty,
        superior,endpoint,transport,otherRearranged⟩ := push
    subst axis
    rw [entries_eq] at entryEq
    have scanned := (scan_iff other dir 10 (some front) pushed last).mpr ⟨run,by omega⟩
    have contact := run_nonempty_contact run nonempty
    have inLine : (dir == line || dir == (-line.1,-line.2)) = true := by
      simpa only [MoveSpec.Inline,Bool.or_eq_true,beq_iff_eq] using inline
    have lastClear := (endpointFree_iff _ _).mp endpoint
    have shiftedEq := transport_sound transport
    have otherEq := (rearrange_iff _ _ _ _).mp otherRearranged
    have enough : (pushed.isEmpty || decide (pushed.length ≥ selected.length)) = false := by
      rw [List.isEmpty_eq_false_iff.mpr nonempty,
        decide_eq_false_iff_not.mpr (Nat.not_le.mpr superior)]
      rfl
    rw [otherEq,←shiftedEq]
    simp_all only [Rules.applySegment,Rules.own,Rules.opponent,beq_self_eq_true,
      Bool.not_true,Bool.false_eq_true,ite_false,ite_true,bind,Option.bind,
      List.any_cons,List.any_nil,Bool.or_false]

theorem action_complete (own other ownResult otherResult : CellSet)
    (selected : List Cell10) (axis : Option MoveSpec.Vector) (dir : MoveSpec.Vector)
    (computed : Rules.applySegment ⟨own,other,.first⟩ ⟨selected,axis⟩ dir =
      some (ownResult,otherResult)) :
    MoveSpec.Action own other selected axis dir ownResult otherResult := by
  unfold Rules.applySegment at computed
  simp only [Rules.own,Rules.opponent,beq_self_eq_true,ite_true] at computed
  split at computed
  · contradiction
  · rename_i chosen
    have allOwn : selected.all own.has = true := by simpa using chosen
    obtain ⟨landed,mapped,computed⟩ := Option.bind_eq_some_iff.mp computed
    split at computed
    · contradiction
    · rename_i vacant
      have ownClear : (landed.filter fun cell => !selected.contains cell).any own.has = false :=
        Bool.eq_false_iff.mpr vacant
      have prepare (ownEq : ownResult = Rules.replace own selected landed)
          (motion : (MoveSpec.Vacant other (MoveSpec.entries selected landed) ∧ otherResult = other) ∨
            MoveSpec.Push own other selected axis dir landed otherResult) :
          MoveSpec.Action own other selected axis dir ownResult otherResult := by
        refine ⟨landed,(allOwn_iff _ _).mpr allOwn,translate_complete _ _ _ mapped,?_,
          (rearrange_iff _ _ _ _).mpr ownEq,motion⟩
        rw [entries_eq]
        exact (vacant_iff _ _).mpr ownClear
      split at computed
      · rename_i freeOther
        have otherClear : (landed.filter fun cell => !selected.contains cell).any other.has = false :=
          by simpa using freeOther
        obtain ⟨ownEq,otherEq⟩ := Prod.mk.inj (Option.some.inj computed)
        apply prepare ownEq.symm
        left
        refine ⟨?_,otherEq.symm⟩
        rw [entries_eq]
        exact (vacant_iff _ _).mpr otherClear
      · obtain ⟨line,axisEq,computed⟩ := Option.bind_eq_some_iff.mp computed
        split at computed
        · contradiction
        · rename_i inLine
          have inLineBool : (dir == line || dir == (-line.1,-line.2)) = true := by
            apply Bool.of_not_eq_false
            intro off
            exact inLine (by rw [off]; rfl)
          have inline : MoveSpec.Inline line dir := by
            simpa only [MoveSpec.Inline,Bool.or_eq_true,beq_iff_eq] using inLineBool
          split at computed
          · rename_i front entryEq
            obtain ⟨pair,scanned,computed⟩ := Option.bind_eq_some_iff.mp computed
            rcases pair with ⟨pushed,last⟩
            split at computed
            · contradiction
            · rename_i superiority
              have strong : pushed ≠ [] ∧ pushed.length < selected.length := by
                simpa only [Bool.or_eq_true,List.isEmpty_iff,decide_eq_true_eq,not_or,Nat.not_le]
                  using superiority
              split at computed
              · contradiction
              · rename_i endpoint
                have lastClear : last.any own.has = false := Bool.eq_false_iff.mpr endpoint
                obtain ⟨ownEq,otherEq⟩ := Prod.mk.inj (Option.some.inj computed)
                apply prepare ownEq.symm
                right
                refine ⟨line,front,pushed,last,pushed.filterMap (fun cell => Rules.neighbor cell dir),
                  axisEq,inline,?_,((scan_iff _ _ _ _ _ _).mp scanned).1,strong.1,strong.2,
                  (endpointFree_iff _ _).mpr lastClear,transport_complete _ _,
                  (rearrange_iff _ _ _ _).mpr otherEq.symm⟩
                simpa only [entries_eq] using entryEq
          · contradiction

theorem action_iff (own other ownResult otherResult : CellSet)
    (selected : List Cell10) (axis : Option MoveSpec.Vector) (dir : MoveSpec.Vector)
    (size : selected.length ≤ 3) :
    MoveSpec.Action own other selected axis dir ownResult otherResult ↔
      Rules.applySegment ⟨own,other,.first⟩ ⟨selected,axis⟩ dir = some (ownResult,otherResult) :=
  ⟨action_sound own other ownResult otherResult selected axis dir size,
   action_complete own other ownResult otherResult selected axis dir⟩

end Abalone.RuleEquivalence
