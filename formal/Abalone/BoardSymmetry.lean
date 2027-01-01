import Abalone.RuleEquivalence
import AbstractGame.Symmetry

/-!
# The four board symmetries preserve the actual game

`RGeometry.Frame4` already gives the four cell permutations I/L/H/R and proves
that each is an axial-coordinate map (`frameCell_coord`). Each map is affine;
its linear part `dirMap` sends the six unit directions to the six unit
directions. From this alone, every clause of the declarative move
specification `MoveSpec` is carried across: one-cell steps, formations,
translations, opposing runs, transports, occupancy rearrangements, the live
condition and compulsory pass. A formation whose axis becomes negative under
the map (possible for L, H and R) is listed in reverse order. The executable game follows from
`RuleEquivalence.game_move_iff`. No position or move list is enumerated; the
finite facts used concern the ten cells and six directions only.
-/

namespace Abalone.BoardSymmetry
open AbstractGame MoveSpec

/-! ## Directions -/

/-- The linear part of each frame's axial-coordinate map. -/
def dirMap : Frame4 → MoveSpec.Vector → MoveSpec.Vector
  | .I, d => d
  | .L, d => (-d.1 - d.2, d.2)
  | .H, d => (d.1 + d.2, -d.2)
  | .R, d => (-d.1, -d.2)

def neg (d : MoveSpec.Vector) : MoveSpec.Vector := (-d.1, -d.2)

@[simp] theorem dirMap_involution (f : Frame4) (d : MoveSpec.Vector) :
    dirMap f (dirMap f d) = d := by
  rcases d with ⟨x, y⟩
  cases f <;> simp [dirMap] <;> omega

theorem dirMap_neg (f : Frame4) (d : MoveSpec.Vector) : dirMap f (neg d) = neg (dirMap f d) := by
  rcases d with ⟨x, y⟩
  cases f <;> simp [dirMap, neg] <;> omega

@[simp] theorem neg_neg (d : MoveSpec.Vector) : neg (neg d) = d := by
  rcases d with ⟨x, y⟩
  simp only [neg, Int.neg_neg]

/-- Each frame's coordinate map is affine with linear part `dirMap`. -/
theorem coord_add (f : Frame4) (p d : MoveSpec.Vector) :
    f.coord (p.1 + d.1, p.2 + d.2) = ((f.coord p).1 + (dirMap f d).1, (f.coord p).2 + (dirMap f d).2) := by
  rcases p with ⟨x, y⟩
  rcases d with ⟨u, v⟩
  cases f <;> simp [Frame4.coord, dirMap] <;> omega

theorem step_map (f : Frame4) {d : MoveSpec.Vector} {s t : Cell10} (h : Step d s t) :
    Step (dirMap f d) (frameCell f s) (frameCell f t) := by
  unfold Step at *
  rw [frameCell_coord, frameCell_coord, h, coord_add]

theorem step_map_iff (f : Frame4) (d : MoveSpec.Vector) (s t : Cell10) :
    Step (dirMap f d) (frameCell f s) (frameCell f t) ↔ Step d s t := by
  constructor
  · intro h
    simpa only [dirMap_involution, frameCell_involution] using step_map f h
  · exact step_map f

theorem outside_map_iff (f : Frame4) (d : MoveSpec.Vector) (s : Cell10) :
    Outside (dirMap f d) (frameCell f s) ↔ Outside d s := by
  constructor
  · intro h t step
    exact h (frameCell f t) ((step_map_iff f d s t).mpr step)
  · intro h t step
    apply h (frameCell f t)
    rw [← step_map_iff f d s (frameCell f t), frameCell_involution]
    exact step

theorem unit_map (f : Frame4) {d : MoveSpec.Vector} (h : MoveSpec.Unit d) :
    MoveSpec.Unit (dirMap f d) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases f <;> (unfold MoveSpec.Unit; decide)

/-- A positive axis maps to a positive axis or to the negative of one. -/
theorem axis_map (f : Frame4) {a : MoveSpec.Vector} (h : Axis a) :
    Axis (dirMap f a) ∨ Axis (neg (dirMap f a)) := by
  rcases h with rfl | rfl | rfl <;> cases f <;> (unfold Axis; decide)

theorem inline_map (f : Frame4) {a d : MoveSpec.Vector} (h : Inline a d) :
    Inline (dirMap f a) (dirMap f d) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right
    have := dirMap_neg f a
    simp only [neg] at this
    exact this

theorem inline_neg_iff (a d : MoveSpec.Vector) : Inline (neg a) d ↔ Inline a d := by
  rcases a with ⟨x, y⟩
  simp only [Inline, neg, Int.neg_neg]
  exact or_comm


theorem step_neg {d : MoveSpec.Vector} {s t : Cell10} (h : Step d s t) : Step (neg d) t s := by
  unfold Step at *
  rw [h]
  refine Prod.ext ?_ ?_ <;> simp only [neg] <;> omega

/-! ## Occupancies and cell lists -/

@[simp] theorem has_transform (f : Frame4) (s : CellSet) (cell : Cell10) :
    (CellSet.transform f s).has cell = s.has (frameCell f cell) := by
  simp [CellSet.transform]

theorem mem_map_frame (f : Frame4) (cell : Cell10) (l : List Cell10) :
    cell ∈ l.map (frameCell f) ↔ frameCell f cell ∈ l := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    simpa only [frameCell_involution] using hx
  · intro h
    exact List.mem_map.mpr ⟨frameCell f cell, h, frameCell_involution f cell⟩

theorem advance_map (f : Frame4) {d : MoveSpec.Vector} {s : Cell10} {next : Option Cell10}
    (h : Advance d s next) : Advance (dirMap f d) (frameCell f s) (next.map (frameCell f)) := by
  cases next with
  | none => exact (outside_map_iff f d s).mpr h
  | some t => exact step_map f h

theorem translate_map (f : Frame4) {d : MoveSpec.Vector} {sel landed : List Cell10}
    (h : Translate d sel landed) :
    Translate (dirMap f d) (sel.map (frameCell f)) (landed.map (frameCell f)) := by
  induction h with
  | nil => exact Translate.nil
  | cons s t adj _ ih => exact Translate.cons _ _ (step_map f adj) ih

theorem run_map (f : Frame4) {other : CellSet} {d : MoveSpec.Vector}
    {start : Option Cell10} {pushed : List Cell10} {last : Option Cell10}
    (h : Run other d start pushed last) :
    Run (CellSet.transform f other) (dirMap f d) (start.map (frameCell f))
      (pushed.map (frameCell f)) (last.map (frameCell f)) := by
  induction h with
  | outside => exact Run.outside
  | empty cell vacant =>
      exact Run.empty _ (by simp only [has_transform, frameCell_involution]; exact vacant)
  | stone cell occupied next advance _ ih =>
      exact Run.stone _ (by simp only [has_transform, frameCell_involution]; exact occupied)
        _ (advance_map f advance) ih

theorem transport_map (f : Frame4) {d : MoveSpec.Vector} {pushed shifted : List Cell10}
    (h : Transport d pushed shifted) :
    Transport (dirMap f d) (pushed.map (frameCell f)) (shifted.map (frameCell f)) := by
  induction h with
  | nil => exact Transport.nil
  | inside s t adj _ ih => exact Transport.inside _ _ (step_map f adj) ih
  | outside s off _ ih => exact Transport.outside _ ((outside_map_iff f d s).mpr off) ih

theorem entries_map (f : Frame4) (sel landed : List Cell10) :
    entries (sel.map (frameCell f)) (landed.map (frameCell f)) =
      (entries sel landed).map (frameCell f) := by
  unfold entries
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply, mem_map_frame, frameCell_involution]

theorem allOwn_map (f : Frame4) {own : CellSet} {sel : List Cell10} (h : AllOwn own sel) :
    AllOwn (CellSet.transform f own) (sel.map (frameCell f)) := by
  intro cell member
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
  simpa only [has_transform, frameCell_involution] using h x hx

theorem vacant_map (f : Frame4) {s : CellSet} {cells : List Cell10} (h : Vacant s cells) :
    Vacant (CellSet.transform f s) (cells.map (frameCell f)) := by
  intro cell member
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
  simpa only [has_transform, frameCell_involution] using h x hx

theorem rearrange_map (f : Frame4) {old result : CellSet} {removed added : List Cell10}
    (h : Rearrange old removed added result) :
    Rearrange (CellSet.transform f old) (removed.map (frameCell f)) (added.map (frameCell f))
      (CellSet.transform f result) := by
  intro cell
  simp only [has_transform, mem_map_frame]
  exact h (frameCell f cell)

theorem endpointFree_map (f : Frame4) {own : CellSet} {last : Option Cell10}
    (h : EndpointFree own last) :
    EndpointFree (CellSet.transform f own) (last.map (frameCell f)) := by
  intro cell hl
  cases last with
  | none => simp at hl
  | some x =>
      simp only [Option.map_some, Option.some.injEq] at hl
      subst hl
      simpa only [has_transform, frameCell_involution] using h x rfl

theorem push_map (f : Frame4) {own other otherResult : CellSet} {sel landed : List Cell10}
    {axis : Option MoveSpec.Vector} {d : MoveSpec.Vector}
    (h : Push own other sel axis d landed otherResult) :
    Push (CellSet.transform f own) (CellSet.transform f other) (sel.map (frameCell f))
      (axis.map (dirMap f)) (dirMap f d) (landed.map (frameCell f))
      (CellSet.transform f otherResult) := by
  obtain ⟨line, front, pushed, last, shifted, hax, inline, hentries, run, nonempty, shorter,
    free, transport, rearrange⟩ := h
  refine ⟨dirMap f line, frameCell f front, pushed.map (frameCell f), last.map (frameCell f),
    shifted.map (frameCell f), by rw [hax]; rfl, inline_map f inline, ?_, run_map f run, ?_, ?_,
    endpointFree_map f free, transport_map f transport, rearrange_map f rearrange⟩
  · rw [entries_map, hentries]; rfl
  · intro hnil
    exact nonempty (List.map_eq_nil_iff.mp hnil)
  · simpa only [List.length_map] using shorter

theorem action_map (f : Frame4) {own other ownResult otherResult : CellSet}
    {sel : List Cell10} {axis : Option MoveSpec.Vector} {d : MoveSpec.Vector}
    (h : Action own other sel axis d ownResult otherResult) :
    Action (CellSet.transform f own) (CellSet.transform f other) (sel.map (frameCell f))
      (axis.map (dirMap f)) (dirMap f d) (CellSet.transform f ownResult)
      (CellSet.transform f otherResult) := by
  obtain ⟨landed, all, translate, vacant, rearrange, rest⟩ := h
  refine ⟨landed.map (frameCell f), allOwn_map f all, translate_map f translate, ?_,
    rearrange_map f rearrange, ?_⟩
  · rw [entries_map]; exact vacant_map f vacant
  · rcases rest with ⟨free, same⟩ | push
    · left
      refine ⟨?_, by rw [same]⟩
      rw [entries_map]; exact vacant_map f free
    · right
      exact push_map f push

/-! ## Reversing a formation whose image axis is negative -/

theorem translate_append {d : MoveSpec.Vector} {l₁ m₁ l₂ m₂ : List Cell10}
    (h₁ : Translate d l₁ m₁) (h₂ : Translate d l₂ m₂) : Translate d (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons s t adj _ ih => exact Translate.cons s t adj ih

theorem translate_reverse {d : MoveSpec.Vector} {sel landed : List Cell10}
    (h : Translate d sel landed) : Translate d sel.reverse landed.reverse := by
  induction h with
  | nil => exact Translate.nil
  | cons s t adj _ ih =>
      simp only [List.reverse_cons]
      exact translate_append ih (Translate.cons s t adj Translate.nil)

theorem entries_reverse (sel landed : List Cell10) :
    entries sel.reverse landed.reverse = (entries sel landed).reverse := by
  unfold entries
  rw [List.filter_reverse]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [List.mem_reverse]

theorem action_reverse {own other ownResult otherResult : CellSet} {sel : List Cell10}
    {line d : MoveSpec.Vector}
    (h : Action own other sel (some line) d ownResult otherResult) :
    Action own other sel.reverse (some (neg line)) d ownResult otherResult := by
  obtain ⟨landed, all, translate, vacant, rearrange, rest⟩ := h
  refine ⟨landed.reverse, ?_, translate_reverse translate, ?_, ?_, ?_⟩
  · intro cell member
    exact all cell (List.mem_reverse.mp member)
  · rw [entries_reverse]
    intro cell member
    exact vacant cell (List.mem_reverse.mp member)
  · intro cell
    simp only [List.mem_reverse]
    exact rearrange cell
  · rcases rest with ⟨free, same⟩ | push
    · left
      refine ⟨?_, same⟩
      rw [entries_reverse]
      intro cell member
      exact free cell (List.mem_reverse.mp member)
    · right
      obtain ⟨line', front, pushed, last, shifted, hax, inline, hentries, run, nonempty, shorter,
        free, transport, rearrange'⟩ := push
      simp only [Option.some.injEq] at hax
      subst hax
      refine ⟨neg line, front, pushed, last, shifted, rfl, (inline_neg_iff line d).mpr inline,
        ?_, run, nonempty, ?_, free, transport, rearrange'⟩
      · rw [entries_reverse, hentries]; rfl
      · simpa only [List.length_reverse] using shorter

/-! ## Counts, live boards and the full move relation -/

theorem mem_all (cell : Cell10) : cell ∈ Cell10.all := by
  cases cell <;> decide

theorem count_transform (f : Frame4) (s : CellSet) :
    (Cell10.all.filter (CellSet.transform f s).has).length = (Cell10.all.filter s.has).length := by
  have perm : (Cell10.all.map (frameCell f)).Perm Cell10.all := by cases f <;> decide
  have same : Cell10.all.filter (CellSet.transform f s).has =
      Cell10.all.filter (s.has ∘ frameCell f) := by
    apply List.filter_congr
    intro x _
    simp
  rw [same]
  calc (Cell10.all.filter (s.has ∘ frameCell f)).length
      = ((Cell10.all.filter (s.has ∘ frameCell f)).map (frameCell f)).length :=
        (List.length_map _).symm
    _ = ((Cell10.all.map (frameCell f)).filter s.has).length := by rw [List.filter_map]
    _ = (Cell10.all.filter s.has).length := (perm.filter s.has).length_eq

theorem live_map (f : Frame4) {s : Board} (h : MoveSpec.Live s) : MoveSpec.Live (transform f s) := by
  obtain ⟨disjoint, black, gray⟩ := h
  refine ⟨fun cell both => disjoint (frameCell f cell) ?_, ?_, ?_⟩
  · simpa [transform] using both
  · simpa only [transform, count_transform] using black
  · simpa only [transform, count_transform] using gray

theorem moving_transform (f : Frame4) (s : Board) :
    moving (transform f s) = CellSet.transform f (moving s) := by
  cases s with | mk black gray turn => cases turn <;> rfl

theorem opposing_transform (f : Frame4) (s : Board) :
    opposing (transform f s) = CellSet.transform f (opposing s) := by
  cases s with | mk black gray turn => cases turn <;> rfl

theorem result_map (f : Frame4) {player : Player} {ownResult otherResult black gray : CellSet}
    (h : Result player ownResult otherResult black gray) :
    Result player (CellSet.transform f ownResult) (CellSet.transform f otherResult)
      (CellSet.transform f black) (CellSet.transform f gray) := by
  cases player <;> simp only [Result] at h ⊢ <;> exact ⟨by rw [h.1], by rw [h.2]⟩

theorem legal_map (f : Frame4) {source target : Board} (h : LegalMove source target) :
    LegalMove (transform f source) (transform f target) := by
  obtain ⟨live, turn, sel, axis, d, ownResult, otherResult, formation, unit, action, result⟩ := h
  refine ⟨live_map f live, turn, ?_⟩
  have act := action_map f action
  rw [← moving_transform, ← opposing_transform] at act
  have res := result_map f result
  cases formation with
  | single cell =>
      exact ⟨[frameCell f cell], none, dirMap f d, _, _, Formation.single _, unit_map f unit, act, res⟩
  | pair s t a pos adj =>
      rcases axis_map f pos with positive | negative
      · exact ⟨[frameCell f s, frameCell f t], some (dirMap f a), dirMap f d, _, _,
          Formation.pair _ _ _ positive (step_map f adj), unit_map f unit, act, res⟩
      · exact ⟨[frameCell f t, frameCell f s], some (neg (dirMap f a)), dirMap f d, _, _,
          Formation.pair _ _ _ negative (step_neg (step_map f adj)), unit_map f unit,
          action_reverse act, res⟩
  | triple s mid t a pos first second =>
      rcases axis_map f pos with positive | negative
      · exact ⟨[frameCell f s, frameCell f mid, frameCell f t], some (dirMap f a), dirMap f d, _, _,
          Formation.triple _ _ _ _ positive (step_map f first) (step_map f second),
          unit_map f unit, act, res⟩
      · exact ⟨[frameCell f t, frameCell f mid, frameCell f s], some (neg (dirMap f a)),
          dirMap f d, _, _,
          Formation.triple _ _ _ _ negative (step_neg (step_map f second))
            (step_neg (step_map f first)),
          unit_map f unit, action_reverse act, res⟩

theorem legal_iff (f : Frame4) (source target : Board) :
    LegalMove (transform f source) (transform f target) ↔ LegalMove source target := by
  constructor
  · intro h
    simpa only [transform_involution] using legal_map f h
  · exact legal_map f

theorem pass_map (f : Frame4) {source target : Board} (h : Pass source target) :
    Pass (transform f source) (transform f target) := by
  obtain ⟨live, absent, black, gray, turn⟩ := h
  refine ⟨live_map f live, ?_, by simp only [transform, black], by simp only [transform, gray],
    turn⟩
  rintro ⟨next, legal⟩
  apply absent
  exact ⟨transform f next, by simpa only [transform_involution] using legal_map f legal⟩

theorem turn_iff (f : Frame4) (source target : Board) :
    Turn (transform f source) (transform f target) ↔ Turn source target := by
  constructor
  · rintro (legal | pass)
    · exact Or.inl ((legal_iff f source target).mp legal)
    · exact Or.inr (by simpa only [transform_involution] using pass_map f pass)
  · rintro (legal | pass)
    · exact Or.inl (legal_map f legal)
    · exact Or.inr (pass_map f pass)

/-! ## The executable game -/

theorem rcount_transform (f : Frame4) (s : CellSet) :
    Rules.count (CellSet.transform f s) = Rules.count s :=
  count_transform f s

theorem disjoint_transform (f : Frame4) (s : Board) :
    Rules.disjoint (transform f s) = Rules.disjoint s := by
  unfold Rules.disjoint
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h cell _
    simpa [transform] using h (frameCell f cell) (mem_all _)
  · intro h cell _
    simpa [transform] using h (frameCell f cell) (mem_all _)

theorem valid_transform (f : Frame4) (s : Board) :
    Rules.validBoard (transform f s) = Rules.validBoard s := by
  unfold Rules.validBoard Rules.liveBoard
  rw [disjoint_transform]
  simp only [transform, rcount_transform]

theorem boardWinner_transform (f : Frame4) (s : Board) :
    Rules.boardWinner (transform f s) = Rules.boardWinner s := by
  unfold Rules.boardWinner
  simp only [transform, rcount_transform]

/-- The board symmetry as a map of valid positions. -/
def pos (f : Frame4) (s : Rules.Position) : Rules.Position :=
  ⟨transform f s.val, by rw [valid_transform]; exact s.property⟩

@[simp] theorem pos_val (f : Frame4) (s : Rules.Position) : (pos f s).val = transform f s.val := rfl

/-- Each of the four board symmetries is a symmetry of the actual game. -/
def symmetry (f : Frame4) : Symmetry Rules.game where
  map := pos f
  involution s := Subtype.ext (transform_involution f s.val)
  turn_map _ := rfl
  winner_map s := boardWinner_transform f s.val
  move_iff s t := by
    rw [RuleEquivalence.game_move_iff, RuleEquivalence.game_move_iff]
    exact turn_iff f s.val t.val


end Abalone.BoardSymmetry
