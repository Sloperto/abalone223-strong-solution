import Abalone.MoveSpec
import Abalone.Rules

/-! The bridge from coordinate/list relations to the unchanged generator's
geometry and primitive operations. No game-state enumeration is used. -/

namespace Abalone.RuleEquivalence
open AbstractGame

@[simp] theorem all_cells (cell : Cell10) : cell ∈ Cell10.all := by cases cell <;> decide

theorem coord_injective {source target : Cell10} (eq : source.coord = target.coord) :
    source = target := by
  cases source <;> cases target <;> simp_all [Cell10.coord]

theorem neighbor_some_iff (source target : Cell10) (dir : MoveSpec.Vector) :
    Rules.neighbor source dir = some target ↔ MoveSpec.Step dir source target := by
  constructor
  · intro found
    have tested := List.find?_some found
    simpa only [beq_iff_eq,MoveSpec.Step] using tested
  · intro adjacent
    cases found : Rules.neighbor source dir with
    | none =>
      have missing := List.find?_eq_none.mp found
      have notTarget := missing target (all_cells target)
      simp only [beq_iff_eq] at notTarget
      exact False.elim (notTarget adjacent)
    | some actual =>
      have tested := List.find?_some found
      have actualStep : MoveSpec.Step dir source actual := by
        simpa only [beq_iff_eq,MoveSpec.Step] using tested
      have same := coord_injective (actualStep.trans adjacent.symm)
      exact congrArg some same

theorem neighbor_none_iff (source : Cell10) (dir : MoveSpec.Vector) :
    Rules.neighbor source dir = none ↔ MoveSpec.Outside dir source := by
  unfold Rules.neighbor MoveSpec.Outside MoveSpec.Step
  simp only [List.find?_eq_none, beq_iff_eq]
  constructor
  · intro missing target
    exact missing target (all_cells target)
  · intro missing target _
    exact missing target

theorem advance_iff (source : Cell10) (dir : MoveSpec.Vector) (next : Option Cell10) :
    MoveSpec.Advance dir source next ↔ Rules.neighbor source dir = next := by
  cases next with
  | none => exact (neighbor_none_iff source dir).symm
  | some target => exact (neighbor_some_iff source target dir).symm

theorem unit_iff (dir : MoveSpec.Vector) : MoveSpec.Unit dir ↔ dir ∈ Rules.directions := by
  simp [MoveSpec.Unit,Rules.directions]

theorem axis_iff (axis : MoveSpec.Vector) : MoveSpec.Axis axis ↔ axis ∈ Rules.axes := by
  simp [MoveSpec.Axis,Rules.axes]

theorem formation_length {selected : List Cell10} {axis : Option MoveSpec.Vector}
    (formation : MoveSpec.Formation selected axis) : selected.length ≤ 3 := by
  cases formation <;> simp

theorem formation_iff (group : Rules.Segment) :
    MoveSpec.Formation group.cells group.axis ↔ group ∈ Rules.segments := by
  constructor
  · intro formation
    cases group with
    | mk selected axis =>
      cases formation with
      | single cell =>
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨cell,all_cells cell,rfl⟩
      | pair source target axis positive adjacent =>
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨source,all_cells source,List.mem_flatMap.mpr ?_⟩
        refine ⟨axis,(axis_iff axis).mp positive,?_⟩
        simp only [(neighbor_some_iff source target axis).mpr adjacent]
        exact List.mem_append_left _ (by simp)
      | triple source middle target axis positive first second =>
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨source,all_cells source,List.mem_flatMap.mpr ?_⟩
        refine ⟨axis,(axis_iff axis).mp positive,?_⟩
        simp only [(neighbor_some_iff source middle axis).mpr first,
          (neighbor_some_iff middle target axis).mpr second]
        simp
  · intro member
    rcases List.mem_append.mp member with singles | lines
    · obtain ⟨cell,_,eq⟩ := List.mem_map.mp singles
      subst group
      exact MoveSpec.Formation.single cell
    · obtain ⟨source,_,member⟩ := List.mem_flatMap.mp lines
      obtain ⟨axis,positive,member⟩ := List.mem_flatMap.mp member
      have positive := (axis_iff axis).mpr positive
      cases first : Rules.neighbor source axis with
      | none => simp only [first,List.not_mem_nil] at member
      | some middle =>
        simp only [first,List.mem_append,List.mem_singleton] at member
        rcases member with eq | member
        · subst group
          exact MoveSpec.Formation.pair source middle axis positive ((neighbor_some_iff ..).mp first)
        · cases second : Rules.neighbor middle axis with
          | none => simp only [second,List.not_mem_nil] at member
          | some target =>
            simp only [second,List.mem_singleton] at member
            subst group
            exact MoveSpec.Formation.triple source middle target axis positive
              ((neighbor_some_iff ..).mp first) ((neighbor_some_iff ..).mp second)

theorem translate_sound {dir : MoveSpec.Vector} {selected landed : List Cell10}
    (translation : MoveSpec.Translate dir selected landed) :
    selected.mapM (fun cell => Rules.neighbor cell dir) = some landed := by
  induction translation with
  | nil => rfl
  | cons source target adjacent _ ih =>
    simp [List.mapM_cons,(neighbor_some_iff source target dir).mpr adjacent,ih]

theorem translate_complete (dir : MoveSpec.Vector) (selected landed : List Cell10)
    (computed : selected.mapM (fun cell => Rules.neighbor cell dir) = some landed) :
    MoveSpec.Translate dir selected landed := by
  induction selected generalizing landed with
  | nil =>
    have computed := Option.some.inj computed
    subst landed
    exact MoveSpec.Translate.nil
  | cons source rest ih =>
    cases first : Rules.neighbor source dir with
    | none => simp [List.mapM_cons,first] at computed
    | some target =>
      cases tail : rest.mapM (fun cell => Rules.neighbor cell dir) with
      | none => simp [List.mapM_cons,first,tail] at computed
      | some result =>
        simp [List.mapM_cons,first,tail] at computed
        subst landed
        exact MoveSpec.Translate.cons source target ((neighbor_some_iff ..).mp first) (ih result tail)

theorem translate_iff (dir : MoveSpec.Vector) (selected landed : List Cell10) :
    MoveSpec.Translate dir selected landed ↔
      selected.mapM (fun cell => Rules.neighbor cell dir) = some landed :=
  ⟨translate_sound,translate_complete dir selected landed⟩

theorem transport_sound {dir : MoveSpec.Vector} {selected landed : List Cell10}
    (translation : MoveSpec.Transport dir selected landed) :
    selected.filterMap (fun cell => Rules.neighbor cell dir) = landed := by
  induction translation with
  | nil => rfl
  | inside source target adjacent _ ih =>
    simp [(neighbor_some_iff source target dir).mpr adjacent,ih]
  | outside source off _ ih =>
    simp [(neighbor_none_iff source dir).mpr off,ih]

theorem transport_complete (dir : MoveSpec.Vector) (selected : List Cell10) :
    MoveSpec.Transport dir selected (selected.filterMap fun cell => Rules.neighbor cell dir) := by
  induction selected with
  | nil => exact MoveSpec.Transport.nil
  | cons source rest ih =>
    cases first : Rules.neighbor source dir with
    | none =>
      simpa only [List.filterMap_cons,first] using
        MoveSpec.Transport.outside source ((neighbor_none_iff source dir).mp first) ih
    | some target =>
      simpa only [List.filterMap_cons,first] using
        MoveSpec.Transport.inside source target ((neighbor_some_iff source target dir).mp first) ih

theorem transport_iff (dir : MoveSpec.Vector) (selected landed : List Cell10) :
    MoveSpec.Transport dir selected landed ↔
      selected.filterMap (fun cell => Rules.neighbor cell dir) = landed := by
  constructor
  · exact transport_sound
  · intro eq
    rw [←eq]
    exact transport_complete dir selected

end Abalone.RuleEquivalence
