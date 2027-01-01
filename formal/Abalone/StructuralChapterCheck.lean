import Abalone.StrongSolution
import Abalone.BoardImages
import Abalone.StructuralChapterTable

/-!
# The DB-G chapter's budgets: definitions and the one-step table check

`proofs/STRUCTURAL_DISTANCE_BOUND.md` measures wins by the boundary cost `kappa`, the
safe center entry cost b, the concession cost q and the Q-entry cost. Here they are
stated from the rules (`baseLe`, `concession`, `qLe`, `entryLe`). The table
`StructuralChapterTable` stores the exact values at every live board. `step` checks
one position against its successors, using only the table, so it needs the rules only
through "some successor" and "all successors". `StructuralChapter` turns this into the
chapter's statements.
-/

namespace Abalone.StructuralChapter
open AbstractGame Abalone Abalone.Cell10 Abalone.BoardImages

/-! ## The chapter's definitions -/

/-- The center table: the third marble decides the cost for the owner to move. -/
def tableOf (o : CellSet) : Nat :=
  if o.has a || o.has c || o.has h || o.has j then 3
  else if o.has b || o.has i then 5 else 7

/-- The cost of a boundary board for its winner; 0 if the board is not at the boundary. -/
def kappa (s : Board) : Nat :=
  if RMemory.immediate s then 1
  else if RMemory.bothCenters (RMemory.own s) then tableOf (RMemory.own s)
  else if RMemory.bothCenters (RMemory.other s) then tableOf (RMemory.other s) + 1
  else 0

/-- C0: the side to move has an ejection or holds both centers. -/
def c0 (s : Board) : Bool := RMemory.immediate s || RMemory.bothCenters (RMemory.own s)

/-- The side that just moved holds both centers and the side to move has no ejection. -/
def safeArrival (s : Board) : Bool := RMemory.bothCenters (RMemory.other s) && !RMemory.immediate s

/-- `t` is the result of a safe center entry. -/
def safeEntry (t : Rules.Position) : Bool := Rules.winner t == none && safeArrival t.val

/-- b(s) ≤ n: C0 goes first; otherwise some safe entry is within `n`. -/
def baseLe (n : Nat) (s : Rules.Position) : Bool :=
  if c0 s.val then decide (kappa s.val ≤ n)
  else (Rules.successors s).any fun t => safeEntry t && decide (kappa t.val + 1 ≤ n)

/-- Q: not C0, and every move leaves the opponent with C0 or a safe entry. -/
def concession (s : Rules.Position) : Bool :=
  !c0 s.val && (Rules.successors s).all fun t =>
    Rules.winner t == none && (c0 t.val || (Rules.successors t).any safeEntry)

/-- q(s) ≤ n. -/
def qLe : Nat → Rules.Position → Bool
  | 0, _ => false
  | n + 1, s => concession s && (Rules.successors s).all (baseLe n)

/-- The Q-entry cost of `s` is at most `n`. -/
def entryLe : Nat → Rules.Position → Bool
  | 0, _ => false
  | n + 1, s => (Rules.successors s).any fun t => Rules.winner t == none && qLe n t

/-! ## The table -/

def word (b : Board) : Nat := (StructuralChapterTable.table >>> (32 * LevelCheck.index b)) % 4294967296

/-- The table word of a position; 0 after the game has ended. -/
def wp (t : Rules.Position) : Nat := if Rules.winner t == none then word t.val else 0

def fK (w : Nat) : Nat := w % 16
def fB (w : Nat) : Nat := w / 16 % 16
def fQ (w : Nat) : Nat := w / 256 % 16
def fE (w : Nat) : Nat := w / 4096 % 16
def fU (w : Nat) : Nat := w / 65536 % 16
def isC0 (w : Nat) : Bool := w / 1048576 % 2 == 1
def isSafe (w : Nat) : Bool := w / 2097152 % 2 == 1
def isWin (w : Nat) : Bool := w / 4194304 % 2 == 1
def isLoss (w : Nat) : Bool := w / 8388608 % 2 == 1
def fTag (w : Nat) : Nat := w / 16777216 % 16
def enterDeep (w : Nat) : Bool := w / 268435456 % 2 == 1
def enterX (w : Nat) : Bool := w / 536870912 % 2 == 1
def enterT (w : Nat) : Bool := w / 1073741824 % 2 == 1
def enterQ (w : Nat) : Bool := w / 2147483648 % 2 == 1

def tagQStar : Nat := 1
def tagXStar : Nat := 2
def tagDeepB : Nat := 3
def tagDeepW : Nat := 4
def tagDeepL : Nat := 5
def tagLongN : Nat := 6

/-! ## The one-step check -/

def stepB (w : Nat) (ts : List Rules.Position) : Bool :=
  if isC0 w then fB w == fK w
  else
    ts.all (fun t => !isSafe (wp t) || (fB w != 0 && decide (fB w ≤ fK (wp t) + 1))) &&
      (fB w == 0 || ts.any fun t => isSafe (wp t) && fK (wp t) + 1 == fB w)

def stepQ (w : Nat) (ts : List Rules.Position) : Bool :=
  if !isC0 w && ts.all (fun t => fB (wp t) != 0) then
    fQ w != 0 && ts.all (fun t => decide (fB (wp t) + 1 ≤ fQ w)) &&
      ts.any fun t => fB (wp t) + 1 == fQ w
  else fQ w == 0

def stepE (w : Nat) (ts : List Rules.Position) : Bool :=
  if ts.any (fun t => fQ (wp t) != 0) then
    fE w != 0 && ts.all (fun t => fQ (wp t) == 0 || decide (fE w ≤ fQ (wp t) + 1)) &&
      ts.any fun t => fQ (wp t) != 0 && fQ (wp t) + 1 == fE w
  else fE w == 0

/-- The budget of a win: C0/C1, a Q entry, a move into a loss, or a deep B win. -/
def winRule (w : Nat) (ts : List Rules.Position) : Bool :=
  (fB w != 0 && fU w == fB w) || (fE w != 0 && fU w == fE w) ||
    fTag w == tagDeepB ||
    ts.any fun t => isLoss (wp t) && fU (wp t) + 1 == fU w

/-- The budget of a loss: a concession, the boundary, or all moves into wins. -/
def lossRule (w : Nat) (ts : List Rules.Position) : Bool :=
  (fQ w != 0 && fU w == fQ w) || (!isC0 w && fK w != 0 && fU w == fK w) ||
    ts.all fun t => isWin (wp t) && decide (fU (wp t) + 1 ≤ fU w)

def stepU (w : Nat) (ts : List Rules.Position) : Bool :=
  (!isWin w || (fU w != 0 && winRule w ts)) && (!isLoss w || (fU w != 0 && lossRule w ts))

def stepEnter (w : Nat) (ts : List Rules.Position) : Bool :=
  enterDeep w == ts.any (fun t => fTag (wp t) == tagDeepB || fTag (wp t) == tagDeepW) &&
    enterX w == ts.any (fun t => fTag (wp t) == tagXStar) &&
    enterT w == ts.any (fun t => fTag (wp t) == tagLongN) &&
    enterQ w == ts.any (fun t => fTag (wp t) == tagQStar)

def step (s : Rules.Position) : Bool :=
  stepB (word s.val) (Rules.successors s) && stepQ (word s.val) (Rules.successors s) &&
    stepE (word s.val) (Rules.successors s) && stepU (word s.val) (Rules.successors s) &&
    stepEnter (word s.val) (Rules.successors s)

def checkBoard (b : Board) : Bool :=
  if h : Rules.liveBoard b = true then step (StrongSolution.posOf b h) else true

/-- At a representative: one table value on the whole orbit, and the one-step check. -/
def repCheck (b : Board) : Bool :=
  !Rules.liveBoard b || (!canonical8 b || (orbitConst word b && checkBoard b))

def repFamily (black : CellSet) : Bool := (LevelCheck.candidates black).all repCheck

end Abalone.StructuralChapter
