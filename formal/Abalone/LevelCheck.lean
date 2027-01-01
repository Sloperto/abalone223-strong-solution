import Abalone.StructuralNamed
import Abalone.LevelTable

/-!
# Checking the level table against the actual successors

`code s` reads the table entry of a board; `wlev`/`llev` decode it for live
positions (terminal positions have no level). For a live position the check
computes the actual successors once and folds two aggregates: the least L level
among successors (`agg.1`) and, if every successor has a W level, the largest
(`agg.2`, else none). The entry must then equal the level these determine:
W 0 / L 0 by the boundary test, otherwise one more than the aggregate.
`LevelRep` derives this check on every live board from eight-image representatives;
`corr` below turns it into equality with the stage-1 Bool levels `wle`/`lle` at every k.
-/

namespace Abalone.LevelCheck
open AbstractGame Abalone.StructuralWin

def choose3 : Nat → Nat → Nat
  | n, 1 => n
  | n, 2 => n * (n - 1) / 2
  | n, 3 => n * (n - 1) * (n - 2) / 6
  | _, _ => 0

/-- Colex rank of a three-cell set (0 to 119). -/
def rank (s : CellSet) : Nat :=
  (Cell10.all.foldl (fun (acc : Nat × Nat) cell =>
    if s.has cell then (acc.1 + 1, acc.2 + choose3 cell.index (acc.1 + 1)) else acc) (0, 0)).2

def index (s : Board) : Nat :=
  240 * rank s.black + 2 * rank s.gray + (match s.turn with | .first => 0 | .second => 1)

def code (s : Board) : Nat := (LevelTable.table >>> (4 * index s)) % 16

def decodeW : Nat → Option Nat
  | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 3 | 5 => some 4 | 6 => some 5
  | _ => none

def decodeL : Nat → Option Nat
  | 7 => some 0 | 8 => some 1 | 9 => some 2 | 10 => some 3 | 11 => some 4 | 12 => some 5 | 13 => some 6
  | _ => none

def wlev (s : Rules.Position) : Option Nat :=
  if Rules.winner s == none then decodeW (code s.val) else none

def llev (s : Rules.Position) : Option Nat :=
  if Rules.winner s == none then decodeL (code s.val) else none

def le? : Option Nat → Nat → Bool
  | some j, k => decide (j ≤ k)
  | none, _ => false

def optMin : Option Nat → Option Nat → Option Nat
  | none, y => y
  | some a, none => some a
  | some a, some b => some (min a b)

def optMaxAll : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

def step (acc : Option Nat × Option Nat) (t : Rules.Position) : Option Nat × Option Nat :=
  match acc with
  | (m, M) => (optMin (llev t) m, optMaxAll (wlev t) M)

def agg (ts : List Rules.Position) : Option Nat × Option Nat := ts.foldl step (none, some 0)

def expectedW (s : Rules.Position) (m : Option Nat) : Option Nat :=
  if wle 0 s then some 0 else m.map (· + 1)

def expectedL (s : Rules.Position) (M : Option Nat) : Option Nat :=
  if lle 0 s then some 0 else M.map (· + 1)

def checkPos (s : Rules.Position) : Bool :=
  match agg (Rules.successors s) with
  | (m, M) => wlev s == expectedW s m && llev s == expectedL s M

def checkBoard (s : Board) : Bool :=
  if h : Rules.liveBoard s = true then
    checkPos ⟨s, by simp only [Rules.validBoard, h, Bool.true_or]⟩
  else true

def candidates (black : CellSet) : List Board :=
  XFoundation.triples.flatMap fun gray => [⟨black, gray, .first⟩, ⟨black, gray, .second⟩]

def checkFamily (black : CellSet) : Bool := (candidates black).all checkBoard

end Abalone.LevelCheck
