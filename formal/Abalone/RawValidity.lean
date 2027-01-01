import Abalone.RawPreservation

/-! Raw preservation, the Position filter, and genuine compulsory pass.
The executable generator and the existing Game are unchanged. -/

namespace Abalone.Rules
open AbstractGame

theorem applySegment_second_as_first (p w : CellSet) (group : Segment) (dir : Int × Int) :
    applySegment ⟨p,w,.second⟩ group dir =
      (applySegment ⟨w,p,.first⟩ group dir).map Prod.swap := by
  simp [applySegment,own,opponent]
  split
  · rfl
  · cases hm : group.cells.mapM (fun cell => neighbor cell dir) with
    | none => rfl
    | some dest =>
      simp only [Option.bind_some]
      split
      · rfl
      · split
        · rfl
        · cases ha : group.axis with
          | none => rfl
          | some axis =>
            simp only [Option.bind_some]
            split
            · rfl
            · split
              · rename_i front eq
                cases hs : scan p dir 10 (some front) with
                | none => rfl
                | some pair =>
                  simp only [Option.bind_some]
                  split
                  · rfl
                  · split <;> rfl
              · rfl

/-- Normalized local conservation gives exactly 3/3 or a first-ejection
3/2 position, with the loser to move. -/
theorem applySegment_preserves_valid (s : Board) (group : Segment) (dir : Int × Int)
    (pair : CellSet × CellSet) (member : group ∈ segments) (unit : dir ∈ directions)
    (live : liveBoard s = true) (result : applySegment s group dir = some pair) :
    validBoard ⟨pair.1,pair.2,s.turn.other⟩ = true := by
  rcases s with ⟨black,gray,turn⟩
  rcases pair with ⟨outBlack,outGray⟩
  simp only [liveBoard,Bool.and_eq_true,beq_iff_eq] at live
  rcases live with ⟨⟨sep,hb⟩,hg⟩
  cases turn with
  | first =>
    obtain ⟨separated,kept,other⟩ :=
      applySegment_first_preserves black gray outBlack outGray group dir member unit sep result
    have ownCount : count outBlack = 3 := kept.trans hb
    rcases other with same | lost
    · have otherCount : count outGray = 3 := same.trans hg
      simp [validBoard,liveBoard,separated,ownCount,otherCount,Player.other]
    · have otherCount : count outGray = 2 := by omega
      simp [validBoard,separated,ownCount,otherCount,Player.other]
  | second =>
    rw [applySegment_second_as_first] at result
    obtain ⟨pair,move,swapped⟩ := Option.map_eq_some_iff.mp result
    have pairEq : pair = (outGray,outBlack) := by
      have eq := congrArg Prod.swap swapped
      simpa using eq
    subst pair
    have reverseSep : disjoint ⟨gray,black,.first⟩ = true := by
      simpa only [disjoint,Bool.and_comm] using sep
    obtain ⟨separated,kept,other⟩ :=
      applySegment_first_preserves gray black outGray outBlack group dir member unit reverseSep move
    have ownCount : count outGray = 3 := kept.trans hg
    have finalSep : disjoint ⟨outBlack,outGray,.first⟩ = true := by
      simpa only [disjoint,Bool.and_comm] using separated
    rcases other with same | lost
    · have otherCount : count outBlack = 3 := same.trans hb
      simp [validBoard,liveBoard,finalSep,ownCount,otherCount,Player.other]
    · have otherCount : count outBlack = 2 := by omega
      simp [validBoard,finalSep,ownCount,otherCount,Player.other]

/-- This holds even for an arbitrary source Board: a non-live source has no
raw targets, and every target of a live source is well formed. -/
theorem raw_target_valid {s t : Board} (step : t ∈ rawTargets s) : validBoard t = true := by
  unfold rawTargets at step
  split at step
  · simp at step
  · rename_i enabled
    have live : liveBoard s = true := by simpa using enabled
    obtain ⟨pair,action,rfl⟩ := List.mem_map.mp step
    obtain ⟨group,member,action⟩ := List.mem_flatMap.mp action
    obtain ⟨dir,unit,result⟩ := List.mem_filterMap.mp action
    exact applySegment_preserves_valid s group dir pair member unit live result

private theorem lift_values (xs : List Board) :
    (∀ target ∈ xs, validBoard target = true) →
    ((xs.filterMap fun target =>
      if h : validBoard target = true then some (⟨target,h⟩ : Position) else none).map
        Subtype.val) = xs := by
  induction xs with
  | nil => intro _; rfl
  | cons head tail ih =>
    intro valid
    have headValid := valid head (by simp)
    have tailValid : ∀ target ∈ tail, validBoard target = true :=
      fun target member => valid target (by simp [member])
    simp only [List.filterMap_cons,dite_eq_left headValid,List.map_cons]
    rw [ih tailValid]

/-- Exact ordered-list equality, including multiplicities. The validity
filter cannot drop, reorder, merge, or add raw targets. -/
theorem physical_values (s : Position) :
    (physicalTargets s).map Subtype.val = rawTargets s.val := by
  exact lift_values (rawTargets s.val) (fun _ step => raw_target_valid step)

theorem physical_mem_iff {s t : Position} :
    t ∈ physicalTargets s ↔ t.val ∈ rawTargets s.val := by
  rw [← physical_values s]
  constructor
  · intro member
    exact List.mem_map.mpr ⟨t,member,rfl⟩
  · intro member
    obtain ⟨target,member,eq⟩ := List.mem_map.mp member
    have same : target = t := Subtype.ext eq
    exact same ▸ member

theorem raw_never_dropped (s : Position) {target : Board} (step : target ∈ rawTargets s.val) :
    ∃ lifted ∈ physicalTargets s, lifted.val = target := by
  rw [← physical_values s] at step
  exact List.mem_map.mp step

theorem physical_length (s : Position) : (physicalTargets s).length = (rawTargets s.val).length := by
  simpa only [List.length_map] using congrArg List.length (physical_values s)

theorem physical_empty_iff (s : Position) : physicalTargets s = [] ↔ rawTargets s.val = [] := by
  have eq := congrArg List.length (physical_values s)
  simp only [List.length_map] at eq
  constructor <;> intro empty
  · apply List.eq_nil_of_length_eq_zero
    simpa only [empty,List.length_nil] using eq.symm
  · apply List.eq_nil_of_length_eq_zero
    simpa only [empty,List.length_nil] using eq

/-- Filtering cannot create a spurious compulsory pass. -/
theorem forced_pass_raw {s : Position} (live : winner s = none)
    (blocked : rawTargets s.val = []) : successors s = [passPosition s live] :=
  forced_pass live ((physical_empty_iff s).mpr blocked)

end Abalone.Rules
