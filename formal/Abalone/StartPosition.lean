import Abalone.StrongSolution

/-!
# The standard start is drawn

The standard start puts Black on `c g j` and Gray on `a d h` (README, `query.py`).
With either side to move it lies in the residual set Z of the strong solution,
so both players have a nonlosing strategy and neither can force a win.
The same holds for the color-swapped placement `adh/cgj`, the image of the start
under the horizontal reflection; the vertical reflection fixes the start. So the
statement does not depend on how a drawing of the start is oriented or which
color is called Black.
The `decide`s evaluate the winner and the stage-1 levels W and L at these
boards; the draw itself is `StrongSolution.draw`. That this board is the start
position of the source paper is a human reading of its figure
(`docs/RULE_SOURCE_CHECK.md`), not a Lean statement.
-/

namespace Abalone.StartPosition
open AbstractGame Abalone.Cell10 Abalone.StructuralWin Abalone.StrongSolution

/-- The standard start `cgj/adh`, Black to move. -/
def start := StructuralNamed.pos [c,g,j] [a,d,h] .first (by decide)
/-- The same board, Gray to move. -/
def startG := StructuralNamed.pos [c,g,j] [a,d,h] .second (by decide)
/-- The color-swapped start `adh/cgj`, Black to move. -/
def startSwap := StructuralNamed.pos [a,d,h] [c,g,j] .first (by decide)
/-- The color-swapped start, Gray to move. -/
def startSwapG := StructuralNamed.pos [a,d,h] [c,g,j] .second (by decide)

theorem start_residual : Z start :=
  ⟨by decide, show ¬ (W start = true) by decide, show ¬ (L start = true) by decide⟩

theorem startG_residual : Z startG :=
  ⟨by decide, show ¬ (W startG = true) by decide, show ¬ (L startG = true) by decide⟩

theorem startSwap_residual : Z startSwap :=
  ⟨by decide, show ¬ (W startSwap = true) by decide, show ¬ (L startSwap = true) by decide⟩

theorem startSwapG_residual : Z startSwapG :=
  ⟨by decide, show ¬ (W startSwapG = true) by decide, show ¬ (L startSwapG = true) by decide⟩

/-- From the standard start or its color swap, whoever moves first, both players
avoid losing and neither player has a finite win. -/
theorem start_draw (s : Rules.Position)
    (h : s = start ∨ s = startG ∨ s = startSwap ∨ s = startSwapG) :
    Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s ∧
    ¬ FiniteWin Rules.game .first s ∧ ¬ FiniteWin Rules.game .second s := by
  have residual : Z s := by
    rcases h with rfl | rfl | rfl | rfl
    · exact start_residual
    · exact startG_residual
    · exact startSwap_residual
    · exact startSwapG_residual
  obtain ⟨n1, n2⟩ := draw s residual
  exact ⟨n1, n2, n2.not_finiteWin_other, n1.not_finiteWin_other⟩

end Abalone.StartPosition
