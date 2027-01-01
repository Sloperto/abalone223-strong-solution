"""Concrete fixtures for R's central starts (proofs_v2/R_START_ENTRIES.ko.md, sections 1-4).

Each entry is (expected exit code, complete Lean source, diagnostic substring). The positive entry's
boards and arrivals were printed by the rule prototype (.review/start_entries_20261126/q4.py), not
typed by hand. Negative entries are genuinely false claims about the chapter's boundaries; `decide`
must reject them with the verdict "proved that the proposition ... is false".
"""

PREFIX = """import Abalone.RStartCentral
open AbstractGame Abalone Abalone.Cell10 Abalone.RBaseGates Abalone.RStartCentral
set_option maxRecDepth 100000
def bd (bl gr : List Cell10) (t : Player) : Board := ⟨CellSet.ofList bl, CellSet.ofList gr, t⟩
"""

FALSE = 'proved that the proposition'

FIXTURES = {
    # The chapter's rows hold: the rule's move, and what its arrival is.
    'chapter_rows': (0, PREFIX + """
-- 3.1 SE: aeh/cdg (ae→ei, gate abe), aeh/cgj (a→d, brace), aej/bcd (ae→ei, gate abf).
example : startTarget (bd [a,e,h] [c,d,g] .first) = (bd [e,h,i] [c,d,g] .second) := by decide
example : level (bd [e,h,i] [c,d,g] .second) = 2 := by decide
example : startTarget (bd [a,e,h] [c,g,j] .first) = (bd [d,e,h] [c,g,j] .second) := by decide
example : level (bd [d,e,h] [c,g,j] .second) = 0 := by decide
example : startTarget (bd [a,e,j] [b,c,d] .first) = (bd [e,i,j] [b,c,d] .second) := by decide
example : level (bd [e,i,j] [b,c,d] .second) = 1 := by decide
-- 3.2 abe.
example : startTarget (bd [a,b,e] [d,f,g] .first) = (bd [a,c,e] [d,f,g] .second) := by decide
example : level (bd [a,c,e] [d,f,g] .second) = 1 := by decide
-- 3.2 ace: the bridges C1 and C2 play a→d; against dfg, c→b reaches A1.
example : startTarget (bd [a,c,e] [b,f,g] .first) = (bd [c,d,e] [b,f,g] .second) := by decide
example : level (bd [c,d,e] [b,f,g] .second) = 0 := by decide
example : startTarget (bd [a,c,e] [f,g,h] .first) = (bd [c,d,e] [f,g,h] .second) := by decide
example : level (bd [c,d,e] [f,g,h] .second) = 0 := by decide
example : startTarget (bd [a,c,e] [d,f,g] .first) = (bd [a,b,e] [d,f,g] .second) := by decide
example : level (bd [a,b,e] [d,f,g] .second) = 0 := by decide
-- 3.2 aeh, aei (height 3 and 2), aej (K0's image, and the gate abf).
example : startTarget (bd [a,e,h] [c,d,f] .first) = (bd [a,b,e] [c,d,f] .second) := by decide
example : level (bd [a,b,e] [c,d,f] .second) = 2 := by decide
example : startTarget (bd [a,e,i] [c,f,j] .first) = (bd [a,e,h] [c,f,j] .second) := by decide
example : level (bd [a,e,h] [c,f,j] .second) = 3 := by decide
example : startTarget (bd [a,e,i] [c,f,h] .first) = (bd [a,e,j] [c,f,h] .second) := by decide
example : level (bd [a,e,j] [c,f,h] .second) = 2 := by decide
example : startTarget (bd [a,e,j] [c,f,g] .first) = (bd [a,b,j] [c,f,g] .second) := by decide
example : level (bd [a,b,j] [c,f,g] .second) = 0 := by decide
example : startTarget (bd [a,e,j] [f,g,h] .first) = (bd [e,i,j] [f,g,h] .second) := by decide
example : level (bd [e,i,j] [f,g,h] .second) = 1 := by decide
-- 3.2 bce, bei, bej, cej.
example : startTarget (bd [b,c,e] [d,f,i] .first) = (bd [b,e,g] [d,f,i] .second) := by decide
example : level (bd [b,e,g] [d,f,i] .second) = 0 := by decide
example : startTarget (bd [b,e,i] [d,f,j] .first) = (bd [e,h,i] [d,f,j] .second) := by decide
example : level (bd [e,h,i] [d,f,j] .second) = 2 := by decide
example : startTarget (bd [b,e,j] [a,c,f] .first) = (bd [e,h,j] [a,c,f] .second) := by decide
example : level (bd [e,h,j] [a,c,f] .second) = 1 := by decide
example : startTarget (bd [c,e,j] [b,d,f] .first) = (bd [c,e,i] [b,d,f] .second) := by decide
example : level (bd [c,e,i] [b,d,f] .second) = 1 := by decide
example : startTarget (bd [c,e,j] [a,d,f] .first) = (bd [b,e,j] [a,d,f] .second) := by decide
example : level (bd [b,e,j] [a,d,f] .second) = 1 := by decide
-- 2.2 the W1 list: one centre (ace; cej against Gray's hi), no centre (ab→ef).
example : startTarget (bd [a,c,e] [b,d,g] .first) = (bd [a,e,f] [b,d,g] .second) := by decide
example : centerSafe (bd [a,e,f] [b,d,g] .second) = true := by decide
example : startTarget (bd [c,e,j] [a,h,i] .first) = (bd [c,e,f] [a,h,i] .second) := by decide
example : centerSafe (bd [c,e,f] [a,h,i] .second) = true := by decide
example : startTarget (bd [a,b,h] [d,g,i] .first) = (bd [e,f,h] [d,g,i] .second) := by decide
example : centerSafe (bd [e,f,h] [d,g,i] .second) = true := by decide
-- 2.1 braced Black: BR3's W1 row; and a start that has a W1 where BR3 goes to the base instead.
example : startTarget (bd [b,d,e] [c,f,j] .first) = (bd [b,e,f] [c,g,j] .second) := by decide
example : centerSafe (bd [b,e,f] [c,g,j] .second) = true := by decide
example : startTarget (bd [a,d,e] [b,f,h] .first) = (bd [d,e,i] [b,f,h] .second) := by decide
example : level (bd [d,e,i] [b,f,h] .second) = 0 := by decide
example : RSource.safeCenter (bd [a,d,e] [b,f,h] .first) = true := by decide +kernel
-- 1.1, 1.3: starts and non-starts, computed from R's definition.
example : RSource.admitted (bd [a,c,e] [b,f,g] .first) = true := by decide +kernel
example : central (bd [a,c,e] [b,f,g] .first) = true := by decide +kernel
example : RSource.admitted (bd [a,e,h] [c,d,g] .first) = true := by decide +kernel
example : RSource.admitted (bd [a,e,i] [b,c,d] .first) = false := by decide +kernel
example : RSource.admitted (bd [a,b,e] [f,g,j] .first) = false := by decide +kernel
example : RSource.admitted (bd [a,c,e] [f,g,j] .first) = false := by decide +kernel
example : RSource.admitted (bd [b,e,j] [c,f,g] .first) = false := by decide +kernel
example : RSource.admitted (bd [a,e,h] [c,f,j] .first) = false := by decide +kernel
example : RSource.admitted (bd [c,e,j] [d,f,g] .first) = false := by decide +kernel
-- The bridge C3 is a start, but not a central one (the next unit).
example : RSource.admitted (bd [a,b,j] [f,g,i] .first) = true := by decide +kernel
example : central (bd [a,b,j] [f,g,i] .first) = false := by decide +kernel
-- The theorems' statements.
example (s : Rules.Position) (h : Start s) :
    ∃ q : Rules.Position, Rules.game.Move s q ∧ q.val = startTarget s.val ∧
      (W1 q ∨ level q.val < outside) := theorem_S s h
example (s : Rules.Position) (h : Start s) :
    ((strategy s).choose (strategy s).init s).val = startTarget s.val := first_move s h
example (s : Rules.Position) (h : Start s) : Nonloss Rules.game .first s := nonloss s h
example (s : Rules.Position) (h : Start s) {n : Nat} {memory : HandoffMemory After later}
    {x : Rules.Position} (reach : Reach (strategy s) s n memory x) (elapsed : 7 ≤ n) :
    ∃ (b : {t : Rules.Position // After t}) (b' : {t : Rules.Position // Arrive t})
      (m : (arrival b').Memory), memory = HandoffMemory.base b (HandoffMemory.base b' m) :=
  handoff_by_seven s h reach elapsed
""", None),
    # 3.1: aei/bcd has no surviving answer.
    'se_aei_bcd_claimed_start': (1, PREFIX + """
example : RSource.admitted (bd [a,e,i] [b,c,d] .first) = true := by decide
""", FALSE),
    # 3.2: ace/fgj has one surviving answer against a safe centre grab and is no bridge.
    'sp_ace_fgj_claimed_start': (1, PREFIX + """
example : RSource.admitted (bd [a,c,e] [f,g,j] .first) = true := by decide
""", FALSE),
    # 3.2: X is not a start.
    'x_claimed_start': (1, PREFIX + """
example : RSource.admitted (bd [a,e,h] [c,f,j] .first) = true := by decide
""", FALSE),
    # 2.1: a block (ade against bcf) is not a start.
    'block_claimed_start': (1, PREFIX + """
example : RSource.admitted (bd [a,d,e] [b,c,f] .first) = true := by decide
""", FALSE),
    # 1.3: the bridge C3 is not a central start.
    'outer_claimed_central': (1, PREFIX + """
example : central (bd [a,b,j] [f,g,i] .first) = true := by decide
""", FALSE),
    # 3.1: at aeh/cgj the rule plays a→d, not the aeh gate's h→d.
    'other_move_claimed': (1, PREFIX + """
example : startTarget (bd [a,e,h] [c,g,j] .first) = (bd [a,d,e] [c,g,j] .second) := by decide
""", FALSE),
    # 3.2 aej: bracing by a→d against cfg lands on a pre-block board, not on the base.
    'pre_block_arrival_claimed_base': (1, PREFIX + """
example : level (bd [d,e,j] [c,f,g] .second) = 0 := by decide
""", FALSE),
    # 3.2 aei: i→h against cfj reaches the gate aeh (height 3), not the base.
    'gate_arrival_claimed_base': (1, PREFIX + """
example : level (bd [a,e,h] [c,f,j] .second) = 0 := by decide
""", FALSE),
    # 2.2: against Gray's bc, aei's i→f is not a W1 (bc ejects a).
    'w1_claimed_against_bc': (1, PREFIX + """
example : centerSafe (bd [a,e,f] [b,c,g] .second) = true := by decide
""", FALSE),
}
