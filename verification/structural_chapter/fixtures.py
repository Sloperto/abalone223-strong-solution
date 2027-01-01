"""Concrete fixtures for the DB-G chapter's Lean statements.

Each entry is (expected exit code, complete Lean source, diagnostic substring).
Negative entries are genuinely false claims: `decide` must prove them false.
"""

PREFIX = """import Abalone.StructuralChapter
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.StructuralWin
set_option maxRecDepth 100000
def p (x : Board) (h : Rules.liveBoard x = true := by decide) : Rules.Position := StrongSolution.posOf x h
"""

POSITIVES = {
    'named_costs': (0, PREFIX + """
example : qLe 10 (p qStar) = true := by decide +kernel
example : entryLe 11 (p xStar) = true := by decide +kernel
example : concession (p (board [a,d,e] [b,c,f] .first)) = true := by decide +kernel
example : slowShape (board [a,f,g] [b,c,e] .first) = true := by decide +kernel
example : baseLe 9 (p xStar) = false := by decide +kernel
""", None),
    'chapter_agrees_with_the_claims': (0, """import Abalone.StructuralChapter
import Abalone.StructuralDistanceMap
open AbstractGame Abalone Abalone.StructuralWin
example (s : Rules.Position) (live : Rules.winner s = none) (w : W s = true) :
    StructuralDistanceMap.Won s.val.turn s 12 := StructuralChapter.dbg_W s live w
example (s : Rules.Position) (live : Rules.winner s = none) (l : L s = true) :
    ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 12 := StructuralChapter.dbg_L s live l
""", None),
    'budget_bounds_the_distance_table': (0, """import Abalone.StructuralChapter
import Abalone.Distance
open AbstractGame Abalone Abalone.StructuralWin
example (s : Rules.Position) (live : Rules.winner s = none) (l : L s = true) :
    DistanceCheck.dist s.val ≤ StructuralChapter.fU (StructuralChapter.word s.val) :=
  (Distance.optimal_L s live l _).mp (StructuralChapter.loss_budget s live l)
""", None),
}

NEGATIVES = {
    'qstar_claimed_fast': (1, PREFIX + """
example : qLe 8 (p qStar) = true := by decide +kernel
""", 'proved that the proposition'),
    'xstar_claimed_fast': (1, PREFIX + """
example : entryLe 9 (p xStar) = true := by decide +kernel
""", 'proved that the proposition'),
    'xstar_budget_lowered': (1, PREFIX + """
example : winRule (word xStar - 65536) (Rules.successors (p xStar)) = true := by decide +kernel
""", 'proved that the proposition'),
    'long_loss_budget_lowered': (1, PREFIX + """
example : lossRule (word (longLosses[0]'(by decide)) - 65536)
    (Rules.successors (p (longLosses[0]'(by decide)))) = true := by decide +kernel
""", 'proved that the proposition'),
    'row_removed': (1, PREFIX + """
example : rowsOk (nxRows.drop 1) (orbits nxBoards) [xStar] = true := by decide +kernel
""", 'proved that the proposition'),
    'excluded_shape_bdf_claimed_slow': (1, PREFIX + """
example : slowShape (board [b,d,f] [a,i,j] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    'unlisted_entry_claimed': (1, PREFIX + """
example : (orbits nxBoards).contains (board [a,b,h] [d,g,i] .second) = true := by decide +kernel
""", 'proved that the proposition'),
}

FIXTURES = {**POSITIVES, **NEGATIVES}
