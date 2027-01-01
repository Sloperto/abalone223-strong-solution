"""Concrete fixtures for the lower bound 12, for a human reader (proofs_v2/DISTANCE_LOWER.ko.md).

Each entry is (expected exit code, complete Lean source, diagnostic substring). The boards and moves of
the positive entries are the chapter's (its table was printed by .review/lower_v2_20261127/ctable.py and
genlean.py). Negative entries are genuinely false claims: their Python mirror
(.review/lower_v2_20261127/negs.py, negs2.py, negs3.py) evaluates each check to false first, and the
positive `negations` entry proves in Lean that each claim behind a rejection evaluates to `false`. A
`decide +kernel` rejection must be the verdict "proved that the proposition ... is false"; a stronger bound
than a check gives must fail to typecheck.
"""

PREFIX = """import Abalone.LowerHuman
open AbstractGame Abalone Abalone.Cell10 Abalone.LowerHuman
set_option maxRecDepth 100000
"""

# Tables that differ from the chapter's in one place. Rows are numbered from 1 in the chapter's 9.3 and from
# 0 in Lean; `negations` checks the three rows named here.
VARIANTS = PREFIX + """
/-- Without row 30 `afh/cde` f→b (4), row 18 `abj/egi` a→d (3) or row 45 `bgh/dej` b→f (5). -/
def no30 : List (Board × Board) := movesIn Frame4.all (rows.eraseIdx 29)
def no18 : List (Board × Board) := movesIn Frame4.all (rows.eraseIdx 17)
def no45 : List (Board × Board) := movesIn Frame4.all (rows.eraseIdx 44)
/-- Row 45 with the move of the old row 7 in this frame, g→c (7). -/
def old45 : List (Board × Board) := movesIn Frame4.all (rows.set 44 ([b,g,h], [d,e,j], [b,c,h]))
/-- The rows as written, without their mirror images; and without the left-right images. -/
def bare : List (Board × Board) := movesIn [.I] rows
def noL : List (Board × Board) := movesIn [.I, .H, .R] rows
"""

FALSE = 'proved that the proposition'

FIXTURES = {
    # The chapter's table and closings, and the theorems' statements.
    'chapter_table': (0, PREFIX + """
example : rows.length = 50 := rows_length
example : moves.length = 200 := moves_length
-- 4: the root abh/deg plays b→f and reaches M1.
example : replyIn moves (board [a,b,h] [d,e,g] .first) = some h05.val := by decide +kernel
-- 4: row 30 afh/cde f→b, and its left-right image.
example : replyIn moves (board [a,f,h] [c,d,e] .first) = some (board [a,b,h] [c,d,e] .second) := by
  decide +kernel
example : replyIn moves (transform .L (board [a,f,h] [c,d,e] .first)) =
    some (transform .L (board [a,b,h] [c,d,e] .second)) := by decide +kernel
-- 5: row 45 bgh/dej b→f reaches fgh/dej.
example : replyIn moves (board [b,g,h] [d,e,j] .first) = some (board [f,g,h] [d,e,j] .second) := by
  decide +kernel
-- 1.1 entries: W1 efj/acd (from fhj/acd h→e), the base fgi/bde, the gate aej/dfg of height 2.
example : RBaseGates.centerSafe (board [e,f,j] [a,c,d] .second) = true := by decide +kernel
example : RBaseGates.level (board [f,g,i] [b,d,e] .second) = 0 := by decide +kernel
example : RBaseGates.level (board [a,e,j] [d,f,g] .second) = 2 := by decide +kernel
example : closes (board [a,e,j] [d,f,g] .second) = true := by decide +kernel
-- 2: the floor of V3 at aci/bde, budget 3.
example : holdB 3 (mk [a,c,i] [b,d,e] .first (by decide)) = true := by decide +kernel
-- The theorems.
example : GrayNoWin v3 4 := v3_no_four
example : GrayNoWin v5 6 := v5_no_six
example : GrayNoWin h05 10 := h05_no_ten
example : GrayNoWin h04 10 := h04_no_ten
example : ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ h01 11 := h01_no_eleven
example : ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ h02 11 := h02_no_eleven
example : ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ h03 11 := h03_no_eleven
example (ms : List (Board × Board)) (n : Nat) (u : Rules.Position) (turn : u.val.turn = .first)
    (live : Rules.winner u = none) (hu : holdWith ms n u = true) : GrayNoWin u n :=
  holdWith_sound ms n u turn live hu
""", None),
    # The same positions and statements as the old proofs, with the colours swapped where they were.
    'old_statements': (0, """import Abalone.LowerHuman
import Abalone.LowerPrincipal
open AbstractGame Abalone Abalone.Cell10
-- The roots are the old roots, so Theorem L states the old statements as they are.
example : LowerHuman.h01 = StructuralNamed.pos [a,b,h] [d,e,g] .first (by decide) := rfl
example : LowerHuman.h02 = StructuralNamed.pos [a,c,h] [d,e,g] .first (by decide) := rfl
example : LowerHuman.h03 = StructuralNamed.pos [c,h,j] [a,b,d] .first (by decide) := rfl
example : ¬ ∃ σ : Strategy Rules.game .second,
    WinWithin σ (StructuralNamed.pos [a,b,h] [d,e,g] .first (by decide)) 11 := LowerHuman.h01_no_eleven
example : ¬ ∃ σ : Strategy Rules.game .second,
    WinWithin σ (StructuralNamed.pos [a,c,h] [d,e,g] .first (by decide)) 11 := LowerHuman.h02_no_eleven
example : ¬ ∃ σ : Strategy Rules.game .second,
    WinWithin σ (StructuralNamed.pos [c,h,j] [a,b,d] .first (by decide)) 11 := LowerHuman.h03_no_eleven
-- V3, V5, M1 and M2 are the colour swaps of the old boards.
theorem v3_swap : LowerHuman.v3 = ColorSwap.swap DistanceLowerMap.befPos := Subtype.ext (by decide)
theorem v5_swap : LowerHuman.v5 = ColorSwap.swap DistanceLowerMap.efgPos := Subtype.ext (by decide)
theorem h05_swap : LowerHuman.h05 = ColorSwap.swap LowerDodge.h05 := Subtype.ext (by decide)
theorem h04_swap : LowerHuman.h04 = ColorSwap.swap LowerDodge.h04 := Subtype.ext (by decide)
theorem swap_iff (s : Rules.Position) (n : Nat) :
    LowerHuman.GrayNoWin (ColorSwap.swap s) n ↔ DistanceLowerMap.NoWin .first s n := by
  constructor
  · intro h
    have k := DistanceLowerMap.NoWin.swap (p := .second) h
    rw [ColorSwap.swap_involution] at k
    exact k
  · exact DistanceLowerMap.NoWin.swap
example : LowerHuman.GrayNoWin LowerHuman.v3 4 ↔ DistanceLowerMap.NoWin .first DistanceLowerMap.befPos 4 := by
  rw [v3_swap]; exact swap_iff _ _
example : LowerHuman.GrayNoWin LowerHuman.v5 6 ↔ DistanceLowerMap.NoWin .first DistanceLowerMap.efgPos 6 := by
  rw [v5_swap]; exact swap_iff _ _
example : LowerHuman.GrayNoWin LowerHuman.h05 10 ↔ DistanceLowerMap.NoWin .first LowerDodge.h05 10 := by
  rw [h05_swap]; exact swap_iff _ _
example : LowerHuman.GrayNoWin LowerHuman.h04 10 ↔ DistanceLowerMap.NoWin .first LowerDodge.h04 10 := by
  rw [h04_swap]; exact swap_iff _ _
-- The old theorems, from the new ones.
example : DistanceLowerMap.NoWin .first DistanceLowerMap.befPos 4 :=
  (swap_iff _ _).mp (v3_swap ▸ LowerHuman.v3_no_four)
example : DistanceLowerMap.NoWin .first DistanceLowerMap.efgPos 6 :=
  (swap_iff _ _).mp (v5_swap ▸ LowerHuman.v5_no_six)
example : DistanceLowerMap.NoWin .first LowerDodge.h05 10 :=
  (swap_iff _ _).mp (h05_swap ▸ LowerHuman.h05_no_ten)
example : DistanceLowerMap.NoWin .first LowerDodge.h04 10 :=
  (swap_iff _ _).mp (h04_swap ▸ LowerHuman.h04_no_ten)
""", None),
    # Every claim rejected below evaluates to false; the row numbers name the rows the variants change.
    'negations': (0, VARIANTS + """
example : rows[29]? = some ([a,f,h], [c,d,e], [a,b,h]) := rfl
example : rows[17]? = some ([a,b,j], [e,g,i], [b,d,j]) := rfl
example : rows[44]? = some ([b,g,h], [d,e,j], [f,g,h]) := rfl
example : holdG 4 v3 = false := by decide +kernel
example : holdG 6 v5 = false := by decide +kernel
example : holdG 10 h05 = false := by decide +kernel
example : holdG 10 h04 = false := by decide +kernel
example : holdB 12 h01 = false := by decide +kernel
example : holdB 12 h02 = false := by decide +kernel
example : holdB 12 h03 = false := by decide +kernel
example : holdGWith no30 9 h05 = false := by decide +kernel
example : holdWith no30 11 h01 = false := by decide +kernel
example : holdGWith no18 5 v5 = false := by decide +kernel
example : holdGWith no45 9 h04 = false := by decide +kernel
example : holdGWith old45 9 h04 = false := by decide +kernel
example : holdWith old45 11 h03 = false := by decide +kernel
example : holdGWith bare 3 v3 = false := by decide +kernel
example : holdWith bare 11 h01 = false := by decide +kernel
example : holdWith noL 11 h01 = false := by decide +kernel
example : closes (board [c,d,e] [a,f,g] .second) = false := by decide +kernel
example : closes (board [a,c,f] [b,d,e] .second) = false := by decide +kernel
example : RMemory.immediate h01.val = false := by decide +kernel
""", None),
    # One ply more than each theorem: the check fails.
    'v3_budget_plus_one': (1, PREFIX + """
example : holdG 4 v3 = true := by decide +kernel
""", FALSE),
    'v5_budget_plus_one': (1, PREFIX + """
example : holdG 6 v5 = true := by decide +kernel
""", FALSE),
    'h05_budget_plus_one': (1, PREFIX + """
example : holdG 10 h05 = true := by decide +kernel
""", FALSE),
    'h04_budget_plus_one': (1, PREFIX + """
example : holdG 10 h04 = true := by decide +kernel
""", FALSE),
    'root_budget_plus_one': (1, PREFIX + """
example : holdB 12 h01 = true := by decide +kernel
""", FALSE),
    # A stronger bound than the check gives does not typecheck.
    'v3_five_claimed': (1, PREFIX + """
example : GrayNoWin v3 5 := holdG_sound (by decide) rfl v3_check
""", 'mismatch'),
    'root_twelve_claimed': (1, PREFIX + """
example : ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ h01 12 := hold_sound 11 h01 rfl (by decide) roots_check.1
""", 'mismatch'),
    # A row removed: 4 needs row 30, 3 needs row 18, 5 needs row 45.
    'row_30_removed': (1, VARIANTS + """
example : holdGWith no30 9 h05 = true := by decide +kernel
""", FALSE),
    'row_18_removed': (1, VARIANTS + """
example : holdGWith no18 5 v5 = true := by decide +kernel
""", FALSE),
    'row_45_removed': (1, VARIANTS + """
example : holdGWith no45 9 h04 = true := by decide +kernel
""", FALSE),
    # 7: the move of the old row 7 does not do at row 45.
    'row_45_old_move': (1, VARIANTS + """
example : holdGWith old45 9 h04 = true := by decide +kernel
""", FALSE),
    # 0: the rows need their mirror images (the table is not symmetric without them).
    'rows_without_frames': (1, VARIANTS + """
example : holdWith bare 11 h01 = true := by decide +kernel
""", FALSE),
    'left_right_frame_dropped': (1, VARIANTS + """
example : holdWith noL 11 h01 = true := by decide +kernel
""", FALSE),
    # 1.1: wrong entries. cde/afg is a pre-placement of the brace cde (the previous chapter, 2.5): not the
    # base; acf/bde is the floor's arrival in 2.
    'pre_gate_claimed_entry': (1, PREFIX + """
example : closes (board [c,d,e] [a,f,g] .second) = true := by decide +kernel
""", FALSE),
    'floor_arrival_claimed_entry': (1, PREFIX + """
example : closes (board [a,c,f] [b,d,e] .second) = true := by decide +kernel
""", FALSE),
    'root_claimed_w0': (1, PREFIX + """
example : RMemory.immediate h01.val = true := by decide +kernel
""", FALSE),
}
