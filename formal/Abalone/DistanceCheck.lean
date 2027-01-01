import Abalone.StrongSolution
import Abalone.DistanceTable

/-!
# Checking the distance table against the actual successors

`dist s` reads the table entry of a board. For a live W position with entry k,
the actual successors (computed once) must contain either an ending move with
k = 1 or an L successor at distance k − 1, and every ending move must have
k = 1 and every L successor distance at least k − 1. For a live L position,
every successor must be a live W position at distance at most k − 1, and one
must be at exactly k − 1. Every entry of a W or L position lies in 1..12.
`DistanceColorRepFamilies` runs this on representative live boards and `DistanceColorRep`
extends it to every live board by symmetry; `Distance` turns it into the exact optimal win time.
-/

namespace Abalone.DistanceCheck
open AbstractGame Abalone.LevelCheck

def dist (s : Board) : Nat := (DistanceTable.table >>> (4 * index s)) % 16

def isWb (t : Rules.Position) : Bool := (wlev t).isSome
def isLb (t : Rules.Position) : Bool := (llev t).isSome
def ended (t : Rules.Position) : Bool := !(Rules.winner t == none)

/-- A successor that realizes a W entry k. -/
def goodW (k : Nat) (t : Rules.Position) : Bool :=
  (ended t && k == 1) || (isLb t && dist t.val + 1 == k)

/-- A successor that does not beat a W entry k. -/
def okW (k : Nat) (t : Rules.Position) : Bool :=
  (!ended t || k == 1) && (!isLb t || decide (k ≤ dist t.val + 1))

/-- A successor that realizes an L entry k. -/
def goodL (k : Nat) (t : Rules.Position) : Bool := isWb t && dist t.val + 1 == k

/-- A successor within an L entry k. -/
def okL (k : Nat) (t : Rules.Position) : Bool := !ended t && isWb t && decide (dist t.val + 1 ≤ k)

def stepW (k : Nat) (acc : Bool × Bool) (t : Rules.Position) : Bool × Bool :=
  match acc with
  | (g, ok) => (g || goodW k t, ok && okW k t)

def stepL (k : Nat) (acc : Bool × Bool) (t : Rules.Position) : Bool × Bool :=
  match acc with
  | (g, ok) => (g || goodL k t, ok && okL k t)

def both : Bool × Bool → Bool
  | (g, ok) => g && ok

def inRange (k : Nat) : Bool := decide (1 ≤ k) && decide (k ≤ 12)

def checkPos (s : Rules.Position) : Bool :=
  if isWb s then
    inRange (dist s.val) && both ((Rules.successors s).foldl (stepW (dist s.val)) (false, true))
  else if isLb s then
    inRange (dist s.val) && both ((Rules.successors s).foldl (stepL (dist s.val)) (false, true))
  else true

def checkBoard (s : Board) : Bool :=
  if h : Rules.liveBoard s = true then
    checkPos ⟨s, by simp only [Rules.validBoard, h, Bool.true_or]⟩
  else true

def checkFamily (black : CellSet) : Bool := (LevelCheck.candidates black).all checkBoard

end Abalone.DistanceCheck
