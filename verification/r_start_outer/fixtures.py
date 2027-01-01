"""Concrete fixtures for R's outer starts and the whole of R (proofs_v2/R_START_ENTRIES.ko.md, section 5).

Each entry is (expected exit code, complete Lean source, diagnostic substring). The positive entry's
boards and arrivals were printed by the rule prototype (.review/start_entries_20261126/qB.py), not
typed by hand. Negative entries are genuinely false claims about the chapter's boundaries; `decide`
must reject them with the verdict "proved that the proposition ... is false".
"""

PREFIX = """import Abalone.RStartOuter
open AbstractGame Abalone Abalone.Cell10 Abalone.RBaseGates Abalone.RStartOuter
set_option maxRecDepth 100000
def bd (bl gr : List Cell10) (t : Player) : Board := ⟨CellSet.ofList bl, CellSet.ofList gr, t⟩
"""

FALSE = 'proved that the proposition'

FIXTURES = {
    # The chapter's rows hold: the rule's move, and what its arrival is.
    'chapter_rows': (0, PREFIX + """
-- 5.1 abc: b→f, the gate ace (left-right).
example : outerTarget (bd [a,b,c] [d,e,g] .first) = (bd [a,c,f] [d,e,g] .second) := by decide
example : level (bd [a,c,f] [d,e,g] .second) = 1 := by decide
-- 5.1 the same board with Gray on f: frame L.
example : outerTarget (bd [a,b,c] [d,f,g] .first) = (bd [a,c,e] [d,f,g] .second) := by decide
example : level (bd [a,c,e] [d,f,g] .second) = 1 := by decide
-- 5.1 robust brace cdf.
example : outerTarget (bd [b,c,d] [e,g,i] .first) = (bd [c,d,f] [e,g,i] .second) := by decide
example : level (bd [c,d,f] [e,g,i] .second) = 0 := by decide
-- 5.1 the gate abf.
example : outerTarget (bd [a,b,i] [d,e,g] .first) = (bd [a,b,f] [d,e,g] .second) := by decide
example : level (bd [a,b,f] [d,e,g] .second) = 1 := by decide
-- 5.1 A1 (left-right).
example : outerTarget (bd [b,c,j] [d,e,g] .first) = (bd [b,c,f] [d,e,g] .second) := by decide
example : level (bd [b,c,f] [d,e,g] .second) = 0 := by decide
-- 5.1 the gate aej (half turn), height 2.
example : outerTarget (bd [a,g,j] [b,e,h] .first) = (bd [a,f,j] [b,e,h] .second) := by decide
example : level (bd [a,f,j] [b,e,h] .second) = 2 := by decide
-- 5.1 cgj: g→f, the gate aeh, height 3.
example : outerTarget (bd [c,g,j] [a,e,h] .first) = (bd [c,f,j] [a,e,h] .second) := by decide
example : level (bd [c,f,j] [a,e,h] .second) = 3 := by decide
-- 5.1 cgj: j→f, brace cfg.
example : outerTarget (bd [c,g,j] [d,e,i] .first) = (bd [c,f,g] [d,e,i] .second) := by decide
example : level (bd [c,f,g] [d,e,i] .second) = 0 := by decide
-- 5.1 C3: ij→fg reaches K1.
example : outerTarget (bd [a,i,j] [b,d,e] .first) = (bd [a,f,g] [b,d,e] .second) := by decide
example : level (bd [a,f,g] [b,d,e] .second) = 0 := by decide
-- 5.1 agi: g→j reaches K0.
example : outerTarget (bd [a,g,i] [d,e,h] .first) = (bd [a,i,j] [d,e,h] .second) := by decide
example : level (bd [a,i,j] [d,e,h] .second) = 0 := by decide
-- 5.1 agi: g→j reaches K2.
example : outerTarget (bd [a,g,i] [b,e,h] .first) = (bd [a,i,j] [b,e,h] .second) := by decide
example : level (bd [a,i,j] [b,e,h] .second) = 0 := by decide
-- 5.1 bci: bc→fg, brace fgi.
example : outerTarget (bd [b,c,i] [e,h,j] .first) = (bd [f,g,i] [e,h,j] .second) := by decide
example : level (bd [f,g,i] [e,h,j] .second) = 0 := by decide
-- 5.2 acd: d→e, the gate ace.
example : outerTarget (bd [a,c,d] [b,g,h] .first) = (bd [a,c,e] [b,g,h] .second) := by decide
example : level (bd [a,c,e] [b,g,h] .second) = 1 := by decide
-- 5.2 acd: c→f against the forbidden bgj.
example : outerTarget (bd [a,c,d] [b,g,j] .first) = (bd [a,d,f] [b,g,j] .second) := by decide
example : level (bd [a,d,f] [b,g,j] .second) = 0 := by decide
-- 5.2 ach: a→e, the gate aej (up-down).
example : outerTarget (bd [a,c,h] [b,g,j] .first) = (bd [c,e,h] [b,g,j] .second) := by decide
example : level (bd [c,e,h] [b,g,j] .second) = 2 := by decide
-- 5.2 cdh: dh→ae, the gate ace.
example : outerTarget (bd [c,d,h] [b,g,i] .first) = (bd [a,c,e] [b,g,i] .second) := by decide
example : level (bd [a,c,e] [b,g,i] .second) = 1 := by decide
-- 5.2 cdh: c→f, brace adf (up-down).
example : outerTarget (bd [c,d,h] [b,g,j] .first) = (bd [d,f,h] [b,g,j] .second) := by decide
example : level (bd [d,f,h] [b,g,j] .second) = 0 := by decide
-- 5.2 adh: a→e against the pre-block.
example : outerTarget (bd [a,d,h] [b,g,j] .first) = (bd [d,e,h] [b,g,j] .second) := by decide
example : level (bd [d,e,h] [b,g,j] .second) = 0 := by decide
-- 5.2 a victim h: h→e.
example : outerTarget (bd [b,d,h] [c,i,j] .first) = (bd [b,d,e] [c,i,j] .second) := by decide
example : level (bd [b,d,e] [c,i,j] .second) = 0 := by decide
-- 5.2 robust brace bdf.
example : outerTarget (bd [b,d,j] [a,c,g] .first) = (bd [b,d,f] [a,c,g] .second) := by decide
example : level (bd [b,d,f] [a,c,g] .second) = 0 := by decide
-- 5: starts and non-starts, computed from R's definition.
example : RSource.admitted (bd [a,i,j] [b,d,e] .first) = true := by decide +kernel
example : RStartCentral.central (bd [a,i,j] [b,d,e] .first) = false := by decide +kernel
example : RSource.admitted (bd [b,d,h] [c,i,j] .first) = true := by decide +kernel
example : RSource.admitted (bd [c,g,j] [a,e,h] .first) = true := by decide +kernel
example : RSource.admitted (bd [b,g,j] [a,e,h] .first) = false := by decide +kernel
example : RSource.admitted (bd [b,d,i] [a,c,e] .first) = false := by decide +kernel
example : RSource.admitted (bd [a,b,d] [e,g,j] .first) = false := by decide +kernel
example : RSource.admitted (bd [a,b,c] [d,e,i] .first) = false := by decide +kernel
example : RSource.admitted (bd [a,c,h] [g,i,j] .first) = false := by decide +kernel
example : RSource.admitted (bd [a,d,h] [b,c,g] .first) = false := by decide +kernel
-- 5.3: at a central start the first move is unit A's.
example : firstTarget (bd [a,c,e] [b,f,g] .first) = RStartCentral.startTarget (bd [a,c,e] [b,f,g] .first) := by
  decide +kernel
-- The theorems' statements.
example (s : Rules.Position) (h : RSource.Source s) :
    ∃ q : Rules.Position, Rules.game.Move s q ∧ q.val = firstTarget s.val ∧
      (W1 q ∨ level q.val < outside) := theorem_S s h
example (s : Rules.Position) (h : RSource.Source s) :
    ((strategy s).choose (strategy s).init s).val = firstTarget s.val := first_move s h
example (s : Rules.Position) (h : RSource.Source s) : Nonloss Rules.game .first s := nonloss s h
example (s : Rules.Position) (h : RSource.Source s) {n : Nat}
    {memory : HandoffMemory RStartCentral.After RStartCentral.later}
    {x : Rules.Position} (reach : Reach (strategy s) s n memory x) (elapsed : 7 ≤ n) :
    ∃ (b : {t : Rules.Position // RStartCentral.After t}) (b' : {t : Rules.Position // Arrive t})
      (m : (arrival b').Memory), memory = HandoffMemory.base b (HandoffMemory.base b' m) :=
  handoff_by_seven s h reach elapsed
""", None),
    # 5.2.4: the fourteen EE placements where the rule fails are not starts.
    'ee_failure_claimed_start': (1, PREFIX + """
example : RSource.admitted (bd [a,c,h] [g,i,j] .first) = true := by decide
""", FALSE),
    # 5.1.4 (1): bdi against ace has one surviving answer against a safe centre grab.
    'oe_one_answer_claimed_start': (1, PREFIX + """
example : RSource.admitted (bd [b,d,i] [a,c,e] .first) = true := by decide
""", FALSE),
    # 5.1.4 (1): bgj/aeh is X.
    'x_claimed_start': (1, PREFIX + """
example : RSource.admitted (bd [b,g,j] [a,e,h] .first) = true := by decide
""", FALSE),
    # 5.1.2 O5 (라): Black with at most one neighbour of f.
    'one_neighbour_claimed_start': (1, PREFIX + """
example : RSource.admitted (bd [a,b,d] [e,g,j] .first) = true := by decide
""", FALSE),
    # 5.1.3: at C3 the rule plays ij→fg, not i→f.
    'c3_other_move_claimed': (1, PREFIX + """
example : outerTarget (bd [a,i,j] [b,d,e] .first) = (bd [a,f,j] [b,d,e] .second) := by decide
""", FALSE),
    # 5.2.3: at cdh/bgi the rule plays dh→ae, not the brace h→e.
    'cdh_other_move_claimed': (1, PREFIX + """
example : outerTarget (bd [c,d,h] [b,g,i] .first) = (bd [c,d,e] [b,g,i] .second) := by decide
""", FALSE),
    # 5.1.3: the brace afg against cde is a pre-block board, not the base.
    'pre_block_arrival_claimed_base': (1, PREFIX + """
example : level (bd [a,f,g] [c,d,e] .second) = 0 := by decide
""", FALSE),
    # 5.2.4: ace against gij is the forbidden placement of the gate ace.
    'forbidden_gate_claimed': (1, PREFIX + """
example : level (bd [a,c,e] [g,i,j] .second) = 1 := by decide
""", FALSE),
    # 5.2: an outer start is not central.
    'outer_claimed_central': (1, PREFIX + """
example : RStartCentral.central (bd [a,c,d] [b,g,h] .first) = true := by decide
""", FALSE),
}
