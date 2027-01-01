import Abalone.XBaseGeometry

/-! Independent occupancy foundations for all published R handoff exits.
This is a safety invariant, not a WDL table or a finite-rank win theorem.
Only genuine Black winning terminals are external exits. Existing X bases
remain unchanged. Neither R gates nor R's nonloss theorem are premises. -/
namespace Abalone.RFoundation
open AbstractGame Cell10

def braceBlack (s : Board) : Bool :=
  (RMemory.exactCells s.black [a,d,e] && !RMemory.exactCells s.gray [b,c,f]) ||
  (RMemory.exactCells s.black [c,d,e] && !RMemory.exactCells s.gray [b,f,g]) ||
  (RMemory.exactCells s.black [a,d,f] &&
    !(s.gray.has e && RMemory.hasAny s.gray [b,h]))

/-- AK and PF4 include the actual Black replies between their Gray anchors.
The final two PF4 clauses are its two exits to robust shapes. -/
def cycleBlack (s : Board) : Bool :=
  (RMemory.exactCells s.black [a,f,g] && RMemory.exactCells s.gray [d,e,h]) ||
  (RMemory.exactCells s.black [a,i,j] && RMemory.exactCells s.gray [b,d,e]) ||
  (RMemory.exactCells s.black [a,c,e] &&
    (RMemory.exactCells s.gray [d,f,g] || RMemory.exactCells s.gray [b,d,f] ||
      RMemory.exactCells s.gray [f,h,j])) ||
  (RMemory.exactCells s.black [a,b,e] && RMemory.exactCells s.gray [d,f,j])

def localFrame (s : Board) : Bool :=
  if s.turn == .first then braceBlack s || cycleBlack s else RMemory.anchor s

def admitted (s : Board) : Bool :=
  Rules.liveBoard s &&
    ((s.turn == .first && (RMemory.immediate s || RMemory.hasCompletion s)) ||
      (RMemory.robust s.black && (s.turn == .first || !RMemory.immediate s)) ||
      (s.turn == .second && !RMemory.immediate s && !RMemory.bothCenters s.gray &&
        !RMemory.hasCompletion s && RMemory.oneCenter s.black &&
        RMemory.supported s.black && RMemory.supportedTarget s) ||
      Frame4.all.any (fun sym => localFrame (transform sym s)))

theorem admitted_live {s : Board} (h : admitted s = true) : Rules.liveBoard s = true := by
  simp only [admitted, Bool.and_eq_true] at h
  exact h.1

theorem admitted_valid {s : Board} (h : admitted s = true) : Rules.validBoard s = true := by
  simp only [Rules.validBoard, admitted_live h, Bool.true_or]

def candidate (black gray : CellSet) (turn : Player) : Board := ⟨black,gray,turn⟩

def candidates (black : CellSet) : List Board :=
  XFoundation.triples.flatMap fun gray =>
    [candidate black gray .first, candidate black gray .second]

theorem admitted_cover {s : Board} (h : admitted s = true) :
    ∃ black, black ∈ XFoundation.triples ∧ s ∈ candidates black := by
  have live := admitted_live h
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at live
  have black := XFoundation.triple_cover s.black live.1.2
  have gray := XFoundation.triple_cover s.gray live.2
  refine ⟨s.black, black, List.mem_flatMap.mpr ⟨s.gray, gray, ?_⟩⟩
  cases turn : s.turn with
  | first => exact List.mem_cons.mpr (Or.inl (by cases s; simp_all [candidate]))
  | second => exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by cases s; simp_all [candidate])))

/-- W0 executes an actual winning move. W1 is used only for nonloss, by its
safe central entry; this definition makes no finite-time victory claim. -/
def preferred (s : Board) (t : Rules.Position) : Bool :=
  if RMemory.immediate s then Rules.winner t == some .first
  else Rules.winner t == some .first || admitted t.val

def checkBoard (s : Board) : Bool :=
  if h : admitted s = true then
    let p : Rules.Position := ⟨s, admitted_valid h⟩
    if s.turn == .first then (Rules.successors p).any (preferred s)
    else (Rules.successors p).all (fun t => Rules.winner t == some .first || admitted t.val)
  else true

def checkFamily (black : CellSet) : Bool := (candidates black).all checkBoard

end Abalone.RFoundation
