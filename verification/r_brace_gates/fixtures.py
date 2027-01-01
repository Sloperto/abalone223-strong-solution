"""Concrete fixtures for R's base and seven gates (proofs_v2/R_BRACE_AND_GATES.ko.md).

Each entry is (expected exit code, complete Lean source, diagnostic substring). Negative entries are
genuinely false claims about the chapter's boundaries; `decide` must reject them with the verdict
"proved that the proposition ... is false".
"""

PREFIX = """import Abalone.RBaseGates
open AbstractGame Abalone Abalone.Cell10 Abalone.RBaseGates
set_option maxRecDepth 100000
def bd (bl gr : List Cell10) (t : Player) : Board := ⟨CellSet.ofList bl, CellSet.ofList gr, t⟩
"""

FALSE = 'proved that the proposition'

FIXTURES = {
    # The chapter's examples hold.
    'chapter_examples': (0, PREFIX + """
-- 4.3: abf/deg is a gate of height 1, and Black's ab→bc reaches A1's mirror image bcf/deg.
example : level (bd [a,b,f] [d,e,g] .second) = 1 := by decide
example : ruleTarget (bd [a,b,f] [d,e,g] .first) = bd [b,c,f] [d,e,g] .second := by decide
example : base (bd [b,c,f] [d,e,g] .second) = true := by decide
-- 4.4: aej is height 2; 4.5: aeh and bei are height 3.
example : level (bd [a,e,j] [c,f,h] .second) = 2 := by decide
example : level (bd [a,e,h] [c,d,f] .second) = 3 := by decide
example : level (bd [b,e,i] [d,f,g] .second) = 3 := by decide
-- The forced pass board of 4.2 is a gate board.
example : level (bd [b,e,i] [a,d,h] .second) = 3 := by decide
-- X is inside the aeh gate.
example : level (bd [a,e,h] [c,f,j] .second) = 3 := by decide
-- 2.4: bde's W1 row pushes f to g when g is empty.
example : ruleTarget (bd [b,d,e] [c,f,j] .first) = bd [b,e,f] [c,g,j] .second := by decide
-- 3.1: K1's Black answer to be→eh is fg→ij, back to K0.
example : ruleTarget (bd [a,f,g] [d,e,h] .first) = bd [a,i,j] [d,e,h] .second := by decide
-- 2.3/3.1: K1 is cde/bfg;Gray under L, a Gray turn, hence in the brace base (a block is a Black turn).
example : braceBase (bd [a,f,g] [b,d,e] .second) = true := by decide
-- The heights.
example : gates.map Gate.height = [1, 1, 1, 2, 2, 3, 3] := rfl
-- The theorems' statements.
example (s : Rules.Position) (h : base s.val = true) : Nonloss Rules.game .first s := theorem_B s h
example (s : Rules.Position) (one : 1 ≤ level s.val) (lt : level s.val < outside) :
    Nonloss Rules.game .first s := gate_nonloss s one lt
""", None),
    # 2.5: a pre-block board is not in the base.
    'pre_block_claimed_base': (1, PREFIX + """
example : base (bd [a,d,e] [c,f,j] .second) = true := by decide
""", FALSE),
    # 4.1: the ace gate leaves out bgj.
    'ace_bgj_claimed_gate': (1, PREFIX + """
example : level (bd [a,c,e] [b,g,j] .second) < outside := by decide
""", FALSE),
    # 0: a board where Gray's centre push is safe is not allowed, hence no gate.
    'unpermitted_claimed_gate': (1, PREFIX + """
example : level (bd [a,c,e] [b,f,g] .second) < outside := by decide
""", FALSE),
    # 4.1: the bei gate leaves out cgj.
    'bei_cgj_claimed_gate': (1, PREFIX + """
example : level (bd [b,e,i] [c,g,j] .second) < outside := by decide
""", FALSE),
    # 4.3: the new height of abf/deg is 1, not the old 2.
    'abf_deg_claimed_old_height': (1, PREFIX + """
example : level (bd [a,b,f] [d,e,g] .second) = 2 := by decide
""", FALSE),
    # 4.4: aej is 2, not the old 3.
    'aej_claimed_old_height': (1, PREFIX + """
example : level (bd [a,e,j] [c,f,h] .second) = 3 := by decide
""", FALSE),
    # 2.4: without bde's push row, b→a would go to a pre-block board.
    'bde_claimed_b_to_a': (1, PREFIX + """
example : ruleTarget (bd [b,d,e] [c,f,j] .first) = bd [a,d,e] [c,f,j] .second := by decide
""", FALSE),
    # The check is not vacuous: the old N move b→c from abf/deg reaches a height-1 gate, not the base.
    'old_n_move_claimed_base': (1, PREFIX + """
example : level (bd [a,c,f] [d,e,g] .second) = 0 := by decide
""", FALSE),
}
