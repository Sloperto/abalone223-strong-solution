import Abalone.LevelCheck
import Abalone.BoardSymmetry
import Abalone.ColorSwap

/-!
# Eight images of a board, representatives and orbit checks

Shared by the representative certificates of the level table and the distance
table. The four board symmetries, each with or without the color swap, give
eight images of a board (`img`); they compose as a group of involutions
(`img_comp`, `img_self`). A board whose index is least among its eight images is
a representative (`canonical8`), and every board has one (`exists_canonical8`).
If a value is constant on the orbit of every live representative (`orbitConst`),
it is invariant under all eight images on every live board
(`invariant_of_orbits`). The game symmetries carry successors to successors
(`mem_successors_pos`, `mem_successors_swap`), and the level table lookups are
invariant once the table is (`wlev_pos`, `wlev_swap`). No family theorem of the
level or distance certificate is used here.
-/

namespace Abalone.BoardImages
open AbstractGame Abalone.LevelCheck

/-! ## Representatives under the four board symmetries -/

def canonical (b : Board) : Bool := Frame4.all.all fun f => decide (index b ≤ index (transform f b))

theorem frame_mem (f : Frame4) : f ∈ Frame4.all := by cases f <;> decide

/-- The frame whose image has the least index. -/
def best (b : Board) : Frame4 :=
  if index b ≤ index (transform .L b) ∧ index b ≤ index (transform .H b) ∧
      index b ≤ index (transform .R b) then .I
  else if index (transform .L b) ≤ index (transform .H b) ∧
      index (transform .L b) ≤ index (transform .R b) then .L
  else if index (transform .H b) ≤ index (transform .R b) then .H
  else .R

theorem best_min (b : Board) (g : Frame4) : index (transform (best b) b) ≤ index (transform g b) := by
  unfold best
  repeat' split
  all_goals (cases g <;> (try simp only [transform_I] at *) <;> omega)

theorem exists_canonical (b : Board) : ∃ f, canonical (transform f b) = true := by
  refine ⟨best b, ?_⟩
  simp only [canonical, List.all_eq_true, decide_eq_true_eq]
  intro g _
  rw [← transform_compose]
  exact best_min b _

/-! ## Eight images and their representatives -/

/-- The eight images of a board: four board symmetries, each with or without the color swap. -/
def img (f : Frame4) (c : Bool) (b : Board) : Board := if c then transform f b.swapColors else transform f b

/-- The seven images other than the board itself. -/
def imgs (b : Board) : List Board :=
  [transform .L b, transform .H b, transform .R b, b.swapColors,
   transform .L b.swapColors, transform .H b.swapColors, transform .R b.swapColors]

/-- Board symmetries first: in most families they fail at the first comparison. -/
def canonical8 (b : Board) : Bool :=
  canonical b && Frame4.all.all fun f => decide (index b ≤ index (transform f b.swapColors))

theorem exists_canonical8 (b : Board) :
    ∃ f, canonical8 (transform f b) = true ∨ canonical8 (transform f b.swapColors) = true := by
  by_cases le : index (transform (best b) b) ≤ index (transform (best b.swapColors) b.swapColors)
  · refine ⟨best b, Or.inl ?_⟩
    simp only [canonical8, canonical, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun g _ => ?_, fun g _ => ?_⟩
    · rw [← transform_compose]
      exact best_min b _
    · rw [Board.swapColors_transform, ← transform_compose]
      exact Nat.le_trans le (best_min b.swapColors _)
  · refine ⟨best b.swapColors, Or.inr ?_⟩
    have lt := Nat.lt_of_not_le le
    simp only [canonical8, canonical, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun g _ => ?_, fun g _ => ?_⟩
    · rw [← transform_compose]
      exact best_min b.swapColors _
    · rw [Board.swapColors_transform, ← transform_compose, Board.swapColors_involution]
      exact Nat.le_trans (Nat.le_of_lt lt) (best_min b _)

theorem img_comp (f g : Frame4) (c d : Bool) (b : Board) :
    img f c (img g d b) = img (f.compose g) (c != d) b := by
  cases c <;> cases d <;>
    simp [img, transform_compose, Board.swapColors_transform, Board.swapColors_involution]

theorem compose_self (f : Frame4) : f.compose f = .I := by cases f <;> rfl

theorem img_self (f : Frame4) (c : Bool) (b : Board) : img f c (img f c b) = b := by
  rw [img_comp, compose_self]
  cases c <;> simp [img]

theorem img_mem (f : Frame4) (c : Bool) (b : Board) : img f c b = b ∨ img f c b ∈ imgs b := by
  cases f <;> cases c <;> simp [img, imgs]

theorem live_img (f : Frame4) (c : Bool) (b : Board) :
    Rules.liveBoard (img f c b) = Rules.liveBoard b := by
  have frame (s : Board) : Rules.liveBoard (transform f s) = Rules.liveBoard s := by
    unfold Rules.liveBoard
    rw [BoardSymmetry.disjoint_transform]
    simp only [transform, BoardSymmetry.rcount_transform]
  cases c
  · exact frame b
  · simp only [img, ite_true]
    rw [frame, ColorSwap.live_swap]

/-! ## Orbit checks -/

/-- A value is the same at the board and at its seven other images. -/
def orbitConst {α : Type} [DecidableEq α] (v : Board → α) (b : Board) : Bool :=
  (imgs b).all fun t => decide (v t = v b)

theorem orbit_eq {α : Type} [DecidableEq α] {v : Board → α} {r : Board}
    (ok : orbitConst v r = true) (f : Frame4) (c : Bool) : v (img f c r) = v r := by
  rcases img_mem f c r with same | member
  · rw [same]
  · exact of_decide_eq_true (List.all_eq_true.mp ok _ member)

/-- Orbit constancy at every live representative gives invariance on every live board. -/
theorem invariant_of_orbits {α : Type} [DecidableEq α] (v : Board → α)
    (h : ∀ b, Rules.liveBoard b = true → canonical8 b = true → orbitConst v b = true)
    (b : Board) (live : Rules.liveBoard b = true) (f : Frame4) (c : Bool) :
    v (img f c b) = v b := by
  have pick : ∃ g e, canonical8 (img g e b) = true := by
    obtain ⟨g, canon | canon⟩ := exists_canonical8 b
    · exact ⟨g, false, by simpa [img] using canon⟩
    · exact ⟨g, true, by simpa [img] using canon⟩
  obtain ⟨g, e, canon⟩ := pick
  have rlive : Rules.liveBoard (img g e b) = true := by rw [live_img]; exact live
  have ok := h _ rlive canon
  have back : b = img g e (img g e b) := (img_self g e b).symm
  have hb := orbit_eq ok g e
  rw [← back] at hb
  have hfb := orbit_eq ok (f.compose g) (c != e)
  rw [← img_comp, ← back] at hfb
  exact hfb.trans hb.symm

theorem member_candidates (b : Board) (live : Rules.liveBoard b = true) :
    b ∈ LevelCheck.candidates b.black := by
  have counts := live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at counts
  have gray := XFoundation.triple_cover b.gray counts.2
  refine List.mem_flatMap.mpr ⟨b.gray, gray, ?_⟩
  cases b with
  | mk black g turn => cases turn <;> simp

/-! ## Successors at an image under a board symmetry -/

theorem winner_pos (f : Frame4) (t : Rules.Position) :
    Rules.winner (BoardSymmetry.pos f t) = Rules.winner t :=
  (BoardSymmetry.symmetry f).winner_map t

@[simp] theorem pos_pos (f : Frame4) (u : Rules.Position) :
    BoardSymmetry.pos f (BoardSymmetry.pos f u) = u :=
  (BoardSymmetry.symmetry f).involution u

theorem mem_successors_pos (f : Frame4) {s : Rules.Position} (live : Rules.winner s = none) (u : Rules.Position) :
    u ∈ Rules.successors (BoardSymmetry.pos f s) ↔
      BoardSymmetry.pos f u ∈ Rules.successors s := by
  have key := (BoardSymmetry.symmetry f).move_iff s (BoardSymmetry.pos f u)
  change (Rules.winner (BoardSymmetry.pos f s) = none ∧
      BoardSymmetry.pos f (BoardSymmetry.pos f u) ∈ Rules.successors (BoardSymmetry.pos f s)) ↔
    (Rules.winner s = none ∧ BoardSymmetry.pos f u ∈ Rules.successors s) at key
  rw [pos_pos, winner_pos] at key
  simpa only [live, true_and] using key

theorem any_pos (f : Frame4) {s : Rules.Position} (live : Rules.winner s = none) (p : Rules.Position → Bool) :
    (Rules.successors (BoardSymmetry.pos f s)).any p =
      (Rules.successors s).any (fun v => p (BoardSymmetry.pos f v)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨u, hu, pu⟩
    refine ⟨BoardSymmetry.pos f u, (mem_successors_pos f live u).mp hu, ?_⟩
    rw [pos_pos f u]
    exact pu
  · rintro ⟨v, hv, pv⟩
    refine ⟨BoardSymmetry.pos f v, (mem_successors_pos f live _).mpr ?_, pv⟩
    rw [pos_pos f v]
    exact hv

theorem all_pos (f : Frame4) {s : Rules.Position} (live : Rules.winner s = none) (p : Rules.Position → Bool) :
    (Rules.successors (BoardSymmetry.pos f s)).all p =
      (Rules.successors s).all (fun v => p (BoardSymmetry.pos f v)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h v hv
    apply h
    exact (mem_successors_pos f live _).mpr (by rw [pos_pos f v]; exact hv)
  · intro h u hu
    have := h (BoardSymmetry.pos f u) ((mem_successors_pos f live u).mp hu)
    rwa [pos_pos f u] at this

/-! ## Successors at the color swap -/

theorem winner_swap_none (t : Rules.Position) :
    (Rules.winner (ColorSwap.swap t) = none) ↔ Rules.winner t = none := by
  have h := ColorSwap.swap_winner t
  change Rules.winner (ColorSwap.swap t) = (Rules.winner t).map Player.other at h
  rw [h]
  cases Rules.winner t <;> simp

theorem mem_successors_swap {s : Rules.Position} (live : Rules.winner s = none) (u : Rules.Position) :
    u ∈ Rules.successors (ColorSwap.swap s) ↔ ColorSwap.swap u ∈ Rules.successors s := by
  have key := ColorSwap.move_iff s (ColorSwap.swap u)
  change (Rules.winner s = none ∧ ColorSwap.swap u ∈ Rules.successors s) ↔
    (Rules.winner (ColorSwap.swap s) = none ∧
      ColorSwap.swap (ColorSwap.swap u) ∈ Rules.successors (ColorSwap.swap s)) at key
  rw [ColorSwap.swap_involution] at key
  simpa only [live, (winner_swap_none s).mpr live, true_and] using key.symm

theorem any_swap {s : Rules.Position} (live : Rules.winner s = none) (p : Rules.Position → Bool) :
    (Rules.successors (ColorSwap.swap s)).any p =
      (Rules.successors s).any (fun v => p (ColorSwap.swap v)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨u, hu, pu⟩
    refine ⟨ColorSwap.swap u, (mem_successors_swap live u).mp hu, ?_⟩
    rw [ColorSwap.swap_involution]
    exact pu
  · rintro ⟨v, hv, pv⟩
    refine ⟨ColorSwap.swap v, (mem_successors_swap live _).mpr ?_, pv⟩
    rw [ColorSwap.swap_involution]
    exact hv

theorem all_swap {s : Rules.Position} (live : Rules.winner s = none) (p : Rules.Position → Bool) :
    (Rules.successors (ColorSwap.swap s)).all p =
      (Rules.successors s).all (fun v => p (ColorSwap.swap v)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h v hv
    apply h
    exact (mem_successors_swap live _).mpr (by rw [ColorSwap.swap_involution]; exact hv)
  · intro h u hu
    have := h (ColorSwap.swap u) ((mem_successors_swap live u).mp hu)
    rwa [ColorSwap.swap_involution] at this

/-! ## Level-table lookups at images -/

def CodeSym : Prop := ∀ b : Board, Rules.liveBoard b = true → ∀ f : Frame4, code (transform f b) = code b

def CodeSwap : Prop := ∀ b : Board, Rules.liveBoard b = true → code b.swapColors = code b

theorem wlev_pos (sym : CodeSym) (f : Frame4) (t : Rules.Position) :
    wlev (BoardSymmetry.pos f t) = wlev t := by
  unfold wlev
  rw [winner_pos]
  by_cases hw : Rules.winner t = none
  · have live := Rules.live_of_no_winner t hw
    simp [hw, sym t.val live f]
  · simp [hw]

theorem llev_pos (sym : CodeSym) (f : Frame4) (t : Rules.Position) :
    llev (BoardSymmetry.pos f t) = llev t := by
  unfold llev
  rw [winner_pos]
  by_cases hw : Rules.winner t = none
  · have live := Rules.live_of_no_winner t hw
    simp [hw, sym t.val live f]
  · simp [hw]

theorem wlev_swap (tsw : CodeSwap) (t : Rules.Position) : wlev (ColorSwap.swap t) = wlev t := by
  unfold wlev
  by_cases hw : Rules.winner t = none
  · have live := Rules.live_of_no_winner t hw
    simp [hw, (winner_swap_none t).mpr hw, tsw t.val live]
  · have hw' : ¬ Rules.winner (ColorSwap.swap t) = none := fun h => hw ((winner_swap_none t).mp h)
    simp [hw, hw']

theorem llev_swap (tsw : CodeSwap) (t : Rules.Position) : llev (ColorSwap.swap t) = llev t := by
  unfold llev
  by_cases hw : Rules.winner t = none
  · have live := Rules.live_of_no_winner t hw
    simp [hw, (winner_swap_none t).mpr hw, tsw t.val live]
  · have hw' : ¬ Rules.winner (ColorSwap.swap t) = none := fun h => hw ((winner_swap_none t).mp h)
    simp [hw, hw']

/-! ## The 120 Black triples, as the family certificates enumerate them -/

open Abalone.Cell10 in
def blackWords : List (List Cell10) :=
  [[a,b,c],
   [a,b,d],
   [a,b,e],
   [a,b,f],
   [a,b,g],
   [a,b,h],
   [a,b,i],
   [a,b,j],
   [a,c,d],
   [a,c,e],
   [a,c,f],
   [a,c,g],
   [a,c,h],
   [a,c,i],
   [a,c,j],
   [a,d,e],
   [a,d,f],
   [a,d,g],
   [a,d,h],
   [a,d,i],
   [a,d,j],
   [a,e,f],
   [a,e,g],
   [a,e,h],
   [a,e,i],
   [a,e,j],
   [a,f,g],
   [a,f,h],
   [a,f,i],
   [a,f,j],
   [a,g,h],
   [a,g,i],
   [a,g,j],
   [a,h,i],
   [a,h,j],
   [a,i,j],
   [b,c,d],
   [b,c,e],
   [b,c,f],
   [b,c,g],
   [b,c,h],
   [b,c,i],
   [b,c,j],
   [b,d,e],
   [b,d,f],
   [b,d,g],
   [b,d,h],
   [b,d,i],
   [b,d,j],
   [b,e,f],
   [b,e,g],
   [b,e,h],
   [b,e,i],
   [b,e,j],
   [b,f,g],
   [b,f,h],
   [b,f,i],
   [b,f,j],
   [b,g,h],
   [b,g,i],
   [b,g,j],
   [b,h,i],
   [b,h,j],
   [b,i,j],
   [c,d,e],
   [c,d,f],
   [c,d,g],
   [c,d,h],
   [c,d,i],
   [c,d,j],
   [c,e,f],
   [c,e,g],
   [c,e,h],
   [c,e,i],
   [c,e,j],
   [c,f,g],
   [c,f,h],
   [c,f,i],
   [c,f,j],
   [c,g,h],
   [c,g,i],
   [c,g,j],
   [c,h,i],
   [c,h,j],
   [c,i,j],
   [d,e,f],
   [d,e,g],
   [d,e,h],
   [d,e,i],
   [d,e,j],
   [d,f,g],
   [d,f,h],
   [d,f,i],
   [d,f,j],
   [d,g,h],
   [d,g,i],
   [d,g,j],
   [d,h,i],
   [d,h,j],
   [d,i,j],
   [e,f,g],
   [e,f,h],
   [e,f,i],
   [e,f,j],
   [e,g,h],
   [e,g,i],
   [e,g,j],
   [e,h,i],
   [e,h,j],
   [e,i,j],
   [f,g,h],
   [f,g,i],
   [f,g,j],
   [f,h,i],
   [f,h,j],
   [f,i,j],
   [g,h,i],
   [g,h,j],
   [g,i,j],
   [h,i,j]]

theorem tripleWords_eq : XFoundation.tripleWords = blackWords := by decide

end Abalone.BoardImages
