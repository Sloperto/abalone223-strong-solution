import Abalone.StrongSolution
import Abalone.RSourceTable

/-!
# Lean's R membership against the Python implementation of v1's R₀ ∪ C

`rbit s` reads the bit table generated from the Python definition. The check
compares it with `RSource.admitted` on every live board (`RSourceFamilies`).
The boundary "Lean's R = v1's R" thus splits in three: Lean's R = the table
(kernel), the table = the Python definition's output (regeneration, outside the
proof), the Python definition = v1's prose (human review).
-/

namespace Abalone.RSourceCheck
open AbstractGame

def rbit (s : Board) : Bool := (RSourceTable.table >>> LevelCheck.index s) % 2 == 1

def checkBoard (s : Board) : Bool :=
  if Rules.liveBoard s then RSource.admitted s == rbit s else true

def checkFamily (black : CellSet) : Bool := (LevelCheck.candidates black).all checkBoard

end Abalone.RSourceCheck
