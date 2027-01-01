import Abalone.ImmediateWin

/-!
# Center strategy: rank certificate

v1.1 section 3 as an occupancy rank. Black holds both centers e, f.
`rhoB` is the rank on Black's turn: 1 with an immediate ejection, otherwise
3 for a third marble on an end cell a, c, h, j, 5 on b or i, and on d or g
5 when an end cell entry is free of the attacking row pair, else 7.
On Gray's turn the rank `rankG` is one more than the largest `rhoB` of Gray's
actual replies. The kernel checks, for every live board with Black on e and f:
on Black's turn an immediate ejection or an actual move to a Gray turn with
both centers, no Gray ejection and smaller rank; on Gray's turn (without a Gray
ejection) that every actual reply is live, keeps both Black centers and lowers
the rank. It also checks the uniform bounds 3/5/7 and 4/6/8 by third marble.
No outcome labels or distance tables are used; ranks are not exact distances.
-/

namespace Abalone.CenterWin
open AbstractGame Cell10

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

def rhoB (s : Board) : Nat :=
  if RMemory.immediate s then 1
  else if s.black.has a || s.black.has c || s.black.has h || s.black.has j then 3
  else if s.black.has b || s.black.has i then 5
  else if s.black.has d then
    (if (!(s.black.has a || s.gray.has a) && !(s.gray.has b && s.gray.has c)) ||
        (!(s.black.has h || s.gray.has h) && !(s.gray.has i && s.gray.has j)) then 5 else 7)
  else
    (if (!(s.black.has c || s.gray.has c) && !(s.gray.has a && s.gray.has b)) ||
        (!(s.black.has j || s.gray.has j) && !(s.gray.has h && s.gray.has i)) then 5 else 7)

def inHG (t : Rules.Position) : Bool :=
  Rules.winner t == none && t.val.turn == .second && RMemory.bothCenters t.val.black && !RMemory.immediate t.val

def rankG (t : Rules.Position) : Nat :=
  1 + (Rules.successors t).foldl (fun m u => max m (rhoB u.val)) 0

def checkBlack (s : Rules.Position) : Bool :=
  RMemory.immediate s.val || (Rules.successors s).any fun t => inHG t && decide (rankG t < rhoB s.val)

def checkGray (s : Rules.Position) : Bool :=
  RMemory.immediate s.val || (Rules.successors s).all fun u =>
    Rules.winner u == none && u.val.turn == .first && RMemory.bothCenters u.val.black && decide (rhoB u.val < rankG s)

def table (s : Board) : Nat :=
  if s.black.has a || s.black.has c || s.black.has h || s.black.has j then 3
  else if s.black.has b || s.black.has i then 5 else 7

def checkBoard (s : Board) : Bool :=
  if h : Rules.liveBoard s = true then
    if RMemory.bothCenters s.black then
      let p : Rules.Position := ⟨s, by simp only [Rules.validBoard, h, Bool.true_or]⟩
      if s.turn == .first then checkBlack p && decide (rhoB s ≤ table s)
      else checkGray p && (RMemory.immediate s || decide (rankG p ≤ table s + 1))
    else true
  else true

def candidates (black : CellSet) : List Board :=
  XFoundation.triples.flatMap fun gray => [⟨black, gray, .first⟩, ⟨black, gray, .second⟩]

def checkFamily (black : CellSet) : Bool := (candidates black).all checkBoard

theorem checked_aef : checkFamily (CellSet.ofList [a,e,f]) = true := by decide +kernel
theorem checked_bef : checkFamily (CellSet.ofList [b,e,f]) = true := by decide +kernel
theorem checked_cef : checkFamily (CellSet.ofList [c,e,f]) = true := by decide +kernel
theorem checked_def : checkFamily (CellSet.ofList [d,e,f]) = true := by decide +kernel
theorem checked_efg : checkFamily (CellSet.ofList [e,f,g]) = true := by decide +kernel
theorem checked_efh : checkFamily (CellSet.ofList [e,f,h]) = true := by decide +kernel
theorem checked_efi : checkFamily (CellSet.ofList [e,f,i]) = true := by decide +kernel
theorem checked_efj : checkFamily (CellSet.ofList [e,f,j]) = true := by decide +kernel

def centerWords : List (List Cell10) := [[a,e,f],[b,e,f],[c,e,f],[d,e,f],[e,f,g],[e,f,h],[e,f,i],[e,f,j]]

theorem checked_all : (centerWords.map CellSet.ofList).all checkFamily = true := by
  simp only [centerWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    checked_aef, checked_bef, checked_cef, checked_def, checked_efg, checked_efh, checked_efi, checked_efj, Bool.true_and]

private theorem center_cover_triples :
    XFoundation.triples.all (fun s =>
      !RMemory.bothCenters s || (centerWords.map CellSet.ofList).contains s) = true := by
  decide +kernel

/-- A three-marble set containing both centers is one of the eight families. -/
theorem center_cover (s : CellSet) (three : Rules.count s = 3)
    (centers : RMemory.bothCenters s = true) : s ∈ centerWords.map CellSet.ofList := by
  have h := List.all_eq_true.mp center_cover_triples s (XFoundation.triple_cover s three)
  simp only [centers, Bool.not_true, Bool.false_or, List.contains_iff_mem] at h
  exact h

theorem checked_board (s : Board) (live : Rules.liveBoard s = true)
    (centers : RMemory.bothCenters s.black = true) : checkBoard s = true := by
  have counts := live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at counts
  have family := center_cover s.black counts.1.2 centers
  have gray := XFoundation.triple_cover s.gray counts.2
  have member : s ∈ candidates s.black := by
    refine List.mem_flatMap.mpr ⟨s.gray, gray, ?_⟩
    cases turn : s.turn with
    | first => exact List.mem_cons.mpr (Or.inl (by cases s; simp_all))
    | second => exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by cases s; simp_all)))
  exact List.all_eq_true.mp ((List.all_eq_true.mp checked_all) s.black family) s member

end Abalone.CenterWin
