import Abalone.CenterLowerMap
import Abalone.XBaseGeometry
open AbstractGame Abalone Abalone.Cell10

/-! Why Gray's `ab→bc` suffices in two tables of appendix C, `def/abi;B` and
`ghi/abf;B`. With Gray on b, c and a third cell, Black ejects at once exactly
when Black holds two cells on a line through a Gray marble and the edge: with
Gray on b, c, i the pairs a-e (pushes i), h-e and j-f (push b); with Gray on
b, c, f only h-e (f blocks j-f-b, and a-e-i pushes nothing). Each table has one
Black move that makes such a pair; every other move is answered by `ab→bc`. -/

namespace Abalone.CenterLowerPairs
open Abalone.CenterLowerMap (noExit blackEnded)

def pair (x : CellSet) (p q : Cell10) : Bool := x.has p && x.has q

/-- The pairs that eject against Gray on b, c, i. -/
def threatI (x : CellSet) : Bool := pair x a e || pair x e h || pair x f j

/-- The pair that ejects against Gray on b, c, f. -/
def threatF (x : CellSet) : Bool := pair x e h

/-- On the live board with this Black set, this Gray set and Black to move,
Black has no immediate exit exactly when there is no pair. -/
def scan (gray : CellSet) (threat : CellSet → Bool) (black : CellSet) : Bool :=
  if hv : Rules.validBoard ⟨black, gray, .first⟩ = true then
    !Rules.liveBoard ⟨black, gray, .first⟩ || noExit ⟨⟨black, gray, .first⟩, hv⟩ == !threat black
  else true

theorem scan_i : XFoundation.triples.all (scan (CellSet.ofList [b,c,i]) threatI) = true := by decide +kernel

theorem scan_f : XFoundation.triples.all (scan (CellSet.ofList [b,c,f]) threatF) = true := by decide +kernel

theorem of_scan {gray : CellSet} {threat : CellSet → Bool}
    (all : XFoundation.triples.all (scan gray threat) = true)
    (u : Rules.Position) (g : u.val.gray = gray) (turn : u.val.turn = .first)
    (live : Rules.winner u = none) : noExit u = !threat u.val.black := by
  have board := Rules.live_of_no_winner u live
  have three : Rules.count u.val.black = 3 := by
    simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at board
    exact board.1.2
  have row := List.all_eq_true.mp all _ (XFoundation.triple_cover _ three)
  rcases u with ⟨⟨bl, gr, tn⟩, hv⟩
  simp only at g turn board ⊢
  subst g turn
  unfold scan at row
  simp only [hv, ↓reduceDIte] at row
  simp only [board, Bool.not_true, Bool.false_or, beq_iff_eq] at row
  exact row

/-- Gray on b, c, i: Black has no immediate exit iff Black holds none of a-e, h-e, j-f. -/
theorem bci_noExit (u : Rules.Position) (g : u.val.gray = CellSet.ofList [b,c,i])
    (turn : u.val.turn = .first) (live : Rules.winner u = none) :
    noExit u = !threatI u.val.black := of_scan scan_i u g turn live

/-- Gray on b, c, f: Black has no immediate exit iff Black does not hold h-e. -/
theorem bcf_noExit (u : Rules.Position) (g : u.val.gray = CellSet.ofList [b,c,f])
    (turn : u.val.turn = .first) (live : Rules.winner u = none) :
    noExit u = !threatF u.val.black := of_scan scan_f u g turn live

/-- Gray has a reply that puts Gray on `gray` with Black to move, and after it
Black has already lost a marble or holds no pair. -/
def answered (gray : CellSet) (threat : CellSet → Bool) (t : Rules.Position) : Bool :=
  (Rules.successors t).any fun u => decide (u.val.gray = gray) && decide (u.val.turn = .first) &&
    (blackEnded u || (Rules.winner u == none && !threat u.val.black))

def abi : Rules.Position := StructuralNamed.pos [d,e,f] [a,b,i] .first (by decide)
def abf : Rules.Position := StructuralNamed.pos [g,h,i] [a,b,f] .first (by decide)

/-- In `def/abi;B` every Black move but d→h (to `efh`) is answered onto b, c, i. -/
theorem abi_rule : (Rules.successors abi).all (fun t => Rules.winner t != none ||
    decide (t.val.black = CellSet.ofList [e,f,h]) || answered (CellSet.ofList [b,c,i]) threatI t) = true := by
  decide +kernel

/-- In `ghi/abf;B` every Black move but i→e (to `egh`) is answered onto b, c, f. -/
theorem abf_rule : (Rules.successors abf).all (fun t => Rules.winner t != none ||
    decide (t.val.black = CellSet.ofList [e,g,h]) || answered (CellSet.ofList [b,c,f]) threatF t) = true := by
  decide +kernel

theorem good_of_answered {gray : CellSet} {threat : CellSet → Bool}
    (crit : ∀ u : Rules.Position, u.val.gray = gray → u.val.turn = .first → Rules.winner u = none →
      noExit u = !threat u.val.black)
    {t : Rules.Position} (h : answered gray threat t = true) :
    ∃ u ∈ Rules.successors t, u.val.gray = gray ∧ u.val.turn = .first ∧
      (blackEnded u = true ∨ noExit u = true) := by
  simp only [answered, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨u, mem, ⟨g, turn⟩, rest⟩ := h
  refine ⟨u, mem, g, turn, ?_⟩
  rcases rest with ended | ⟨live, none⟩
  · exact Or.inl ended
  · exact Or.inr (by rw [crit u g turn live, none]; rfl)

/-- The 3-ply boundary of appendix C at `def/abi;B`, from the pairs alone, for
every Black move except d→h. -/
theorem abi_good (t : Rules.Position) (mem : t ∈ Rules.successors abi) (live : Rules.winner t = none)
    (other : t.val.black ≠ CellSet.ofList [e,f,h]) :
    ∃ u ∈ Rules.successors t, u.val.gray = CellSet.ofList [b,c,i] ∧ u.val.turn = .first ∧
      (blackEnded u = true ∨ noExit u = true) := by
  have h := List.all_eq_true.mp abi_rule t mem
  simp only [live, bne_self_eq_false, Bool.false_or, other, decide_false] at h
  exact good_of_answered bci_noExit h

/-- The same at `ghi/abf;B` for every Black move except i→e. -/
theorem abf_good (t : Rules.Position) (mem : t ∈ Rules.successors abf) (live : Rules.winner t = none)
    (other : t.val.black ≠ CellSet.ofList [e,g,h]) :
    ∃ u ∈ Rules.successors t, u.val.gray = CellSet.ofList [b,c,f] ∧ u.val.turn = .first ∧
      (blackEnded u = true ∨ noExit u = true) := by
  have h := List.all_eq_true.mp abf_rule t mem
  simp only [live, bne_self_eq_false, Bool.false_or, other, decide_false] at h
  exact good_of_answered bcf_noExit h

end Abalone.CenterLowerPairs
