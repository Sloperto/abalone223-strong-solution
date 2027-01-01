import Abalone.MoveSpecAction

/-! Soundness and completeness against an independent declarative relation.
No 8,400-state enumeration is used in either direction. -/

namespace Abalone.RuleEquivalence
open AbstractGame

theorem application_iff (s : Board) (group : Rules.Segment) (dir : MoveSpec.Vector)
    (pair : CellSet × CellSet) (formation : MoveSpec.Formation group.cells group.axis) :
    Rules.applySegment s group dir = some pair ↔
      ∃ ownResult otherResult,
        MoveSpec.Action (MoveSpec.moving s) (MoveSpec.opposing s)
          group.cells group.axis dir ownResult otherResult ∧
        MoveSpec.Result s.turn ownResult otherResult pair.1 pair.2 := by
  have size := formation_length formation
  rcases s with ⟨black,gray,turn⟩
  rcases group with ⟨selected,axis⟩
  rcases pair with ⟨outBlack,outGray⟩
  cases turn with
  | first =>
    constructor
    · intro computed
      exact ⟨outBlack,outGray,action_complete black gray outBlack outGray selected axis dir computed,
        rfl,rfl⟩
    · rintro ⟨ownResult,otherResult,action,output⟩
      obtain ⟨rfl,rfl⟩ := output
      exact action_sound black gray outBlack outGray selected axis dir size action
  | second =>
    rw [Rules.applySegment_second_as_first]
    constructor
    · intro computed
      obtain ⟨pair,computed,output⟩ := Option.map_eq_some_iff.mp computed
      have eq : pair = (outGray,outBlack) := by
        have swapped := congrArg Prod.swap output
        simpa using swapped
      subst pair
      exact ⟨outGray,outBlack,action_complete gray black outGray outBlack selected axis dir computed,
        rfl,rfl⟩
    · rintro ⟨ownResult,otherResult,action,output⟩
      obtain ⟨rfl,rfl⟩ := output
      have computed := action_sound gray black outGray outBlack selected axis dir size action
      simp only [computed,Option.map_some,Prod.swap]

theorem raw_sound {source target : Board} (generated : target ∈ Rules.rawTargets source) :
    MoveSpec.LegalMove source target := by
  unfold Rules.rawTargets at generated
  split at generated
  · simp at generated
  · rename_i enabled
    have live : Rules.liveBoard source = true := by simpa using enabled
    obtain ⟨pair,member,rfl⟩ := List.mem_map.mp generated
    obtain ⟨group,selected,member⟩ := List.mem_flatMap.mp member
    obtain ⟨dir,unit,computed⟩ := List.mem_filterMap.mp member
    have formation := (formation_iff group).mpr selected
    obtain ⟨ownResult,otherResult,action,output⟩ :=
      (application_iff source group dir pair formation).mp computed
    exact ⟨(live_iff source).mpr live,rfl,group.cells,group.axis,dir,ownResult,otherResult,
      formation,(unit_iff dir).mpr unit,action,output⟩

theorem raw_complete {source target : Board} (legal : MoveSpec.LegalMove source target) :
    target ∈ Rules.rawTargets source := by
  obtain ⟨live,turn,selected,axis,dir,ownResult,otherResult,formation,unit,action,output⟩ := legal
  let group : Rules.Segment := ⟨selected,axis⟩
  have member : group ∈ Rules.segments := (formation_iff group).mp formation
  have computed : Rules.applySegment source group dir = some (target.black,target.gray) :=
    (application_iff source group dir (target.black,target.gray) formation).mpr
      ⟨ownResult,otherResult,action,output⟩
  have sourceLive := (live_iff source).mp live
  unfold Rules.rawTargets
  simp only [sourceLive,Bool.not_true,Bool.false_eq_true,ite_false]
  apply List.mem_map.mpr
  refine ⟨(target.black,target.gray),List.mem_flatMap.mpr ?_,?_⟩
  · exact ⟨group,member,List.mem_filterMap.mpr ⟨dir,(unit_iff dir).mp unit,computed⟩⟩
  · cases target
    simp_all

/-- All boards, both colors, live and terminal: equality of the legal-move
relation and raw-list membership. Lists may still contain duplicate actions. -/
theorem raw_iff_spec (source target : Board) :
    target ∈ Rules.rawTargets source ↔ MoveSpec.LegalMove source target :=
  ⟨raw_sound,raw_complete⟩

theorem legal_preserves_valid {source target : Board} (legal : MoveSpec.LegalMove source target) :
    Rules.validBoard target = true :=
  Rules.raw_target_valid (raw_complete legal)

theorem physical_iff_spec (source target : Rules.Position) :
    target ∈ Rules.physicalTargets source ↔ MoveSpec.LegalMove source.val target.val := by
  rw [Rules.physical_mem_iff,raw_iff_spec]

theorem raw_empty_iff_no_legal (source : Board) :
    Rules.rawTargets source = [] ↔ ¬ ∃ target, MoveSpec.LegalMove source target := by
  constructor
  · intro empty ⟨target,legal⟩
    have member := raw_complete legal
    simp only [empty,List.not_mem_nil] at member
  · intro absent
    cases computed : Rules.rawTargets source with
    | nil => rfl
    | cons head tail =>
      exact False.elim (absent ⟨head,raw_sound (by simp only [computed,List.mem_cons_self])⟩)

theorem source_live_iff (source : Rules.Position) :
    MoveSpec.Live source.val ↔ Rules.winner source = none := by
  constructor
  · intro live
    exact Rules.live_board_no_winner source.val ((live_iff source.val).mp live)
  · intro live
    exact (live_iff source.val).mpr (Rules.live_of_no_winner source live)

/-- The full first-ejection/compulsory-pass Game also agrees with the
independent relation. This does not cover the loss/draw immobility variants. -/
theorem game_move_iff (source target : Rules.Position) :
    Rules.game.Move source target ↔ MoveSpec.Turn source.val target.val := by
  constructor
  · rintro ⟨live,member⟩
    by_cases blocked : Rules.physicalTargets source = []
    · right
      rw [Rules.forced_pass live blocked] at member
      have eq := List.mem_singleton.mp member
      subst target
      refine ⟨(source_live_iff source).mpr live,?_,rfl,rfl,rfl⟩
      exact (raw_empty_iff_no_legal source.val).mp ((Rules.physical_empty_iff source).mp blocked)
    · left
      rw [Rules.no_added_pass live blocked] at member
      exact (physical_iff_spec source target).mp member
  · intro turn
    rcases turn with legal | pass
    · have live := (source_live_iff source).mp legal.1
      have member := (physical_iff_spec source target).mpr legal
      have notBlocked : Rules.physicalTargets source ≠ [] := by
        intro empty
        simp only [empty,List.not_mem_nil] at member
      exact ⟨live,by rw [Rules.no_added_pass live notBlocked]; exact member⟩
    · obtain ⟨sourceLive,absent,black,gray,turn⟩ := pass
      have live := (source_live_iff source).mp sourceLive
      have blocked := (Rules.physical_empty_iff source).mpr ((raw_empty_iff_no_legal source.val).mpr absent)
      have boardEq : target.val = Rules.flipBoard source.val := by
        cases eqTarget : target.val
        cases eqSource : source.val
        simp_all [Rules.flipBoard]
      have eq : target = Rules.passPosition source live := Subtype.ext boardEq
      refine ⟨live,?_⟩
      rw [Rules.forced_pass live blocked,eq]
      exact List.mem_singleton_self _

end Abalone.RuleEquivalence
