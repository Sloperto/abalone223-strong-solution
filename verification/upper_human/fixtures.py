"""Concrete fixtures for the upper bound and the longest win (proofs_v2/DISTANCE_UPPER.ko.md).

Each entry is (expected exit code, complete Lean source, diagnostic substring). The boards and moves of
the positive entries are the chapter's. Of the nineteen rejections, seventeen are genuinely false Boolean
claims and two are bounds stronger than the theorems give. The Python mirror
(.review/distance_upper_20261129/u9.py, and for the board-level forms fixtures_try/mirror_claims.py)
evaluates each Boolean claim to false first, and the positive `negations` entry proves in Lean that
every Boolean claim behind a rejection evaluates to `false` and that each variant with nothing removed
is the module's own check. A `decide +kernel` rejection must be the verdict "proved that the
proposition ... is false"; a stronger bound than a theorem gives must fail to typecheck.
"""

PREFIX = """import Abalone.UpperHuman
open AbstractGame Abalone Abalone.Cell10 Abalone.EBDefense Abalone.SDefense Abalone.StrongHuman Abalone.UpperHuman
open Abalone.RBaseGates (isWord)
set_option maxRecDepth 100000
"""

# The rows below are read by the checker and compared with the chapter's tables.
# 2: the four frames (id, left-right, up-down, half turn) of the three slow shapes.
TEN_WORDS = [('adf', 'ceg', 'dfh', 'egj'), ('afg', 'cde', 'fgh', 'dej'), ('deg', 'dfg', 'deg', 'dfg')]
# 2: Gray's two cells on the frames of b, c for the four copies of afg.
AFG_GRAY = ('bc', 'ab', 'ij', 'hi')
# 3: the 29 placements (Black, Gray) of S chapter 2.4 in the order of the chapter's table, and the
# three whose Gray is a slow shape.
Q29 = [('ade', 'bcf'), ('cde', 'bfg'),
       ('adf', 'bce'), ('adf', 'beg'), ('adf', 'beh'), ('adf', 'bei'), ('adf', 'bej'), ('adf', 'ceh'),
       ('adf', 'egh'), ('adf', 'ehi'), ('adf', 'ehj'),
       ('abe', 'fgj'), ('aei', 'bcf'), ('aei', 'cfg'), ('aej', 'bcf'), ('aej', 'bfg'), ('bce', 'fgi'),
       ('bce', 'fgj'), ('bce', 'fij'), ('bei', 'cfj'),
       ('bej', 'afg'), ('bej', 'fgi'),
       ('cej', 'abf'), ('cej', 'afg'), ('cej', 'bfg'), ('cej', 'bfi'), ('cej', 'fgh'), ('cej', 'fgi'),
       ('cej', 'fhi')]
SLOW3 = [('bej', 'afg'), ('cej', 'afg'), ('cej', 'fgh')]
# 4: BX1–BX6 (Black, Gray, Black's move, Black after).
BX_ROWS = [('ade', 'bcj', 'ae→ei', 'dei'), ('aeh', 'cdg', 'eh→fi', 'afi'), ('aeh', 'cdj', 'eh→fi', 'afi'),
           ('aeh', 'cgj', 'e→f', 'afh'), ('beh', 'cij', 'h→d', 'bde'), ('ceh', 'aij', 'eh→be', 'bce')]
# 5.1: the class of the arrivals of SD1–SD6.
SD_KINDS = ['S', 'N', 'S', 'S', 'S', 'S']
# 3: one Black move out of each H_L root (Black, Gray, the move, Black after), after which Gray has neither
# W0 nor W1: the roots are not Q.
HL_OUT = [('aeh', 'cfj', 'h→d', 'ade'), ('ace', 'fgj', 'a→d', 'cde'), ('afh', 'deg', 'h→i', 'afi')]
# 2: with Black on adf, b = 9 only with Gray on these cells.
ADF_SLOW = 'bch'
# 1.2: `bce/aij;회` and its q by the cheapest W1 (the chapter's table writes 8, by the previous chapter's answer).
BCE_Q = ('bce', 'aij', 6)


def cells(w):
    return '[' + ','.join(w) + ']'


def rows_lean(rows):
    return ',\n   '.join('(' + cells(b) + ', ' + cells(g) + ')' for b, g in rows)


TEN_LEAN = ',\n     '.join('[' + ', '.join('CellSet.ofList ' + cells(w) for w in r) + ']' for r in TEN_WORDS)
ADF_DEG_LEAN = ', '.join(cells(w) for w in TEN_WORDS[0] + TEN_WORDS[2][:2])
AFG_LEAN = ', '.join('(' + cells(w) + ', ' + cells(g) + ')' for w, g in zip(TEN_WORDS[1], AFG_GRAY))
HL_LEAN = ',\n   '.join('(board ' + cells(b) + ' ' + cells(g) + ' .first, board ' + cells(t) + ' ' + cells(g) +
                       ' .second)' for b, g, _, t in HL_OUT)
BCE_LEAN = 'board ' + cells(BCE_Q[0]) + ' ' + cells(BCE_Q[1]) + ' .second'
BX_LEAN = ',\n   '.join('(board ' + cells(b) + ' ' + cells(g) + ' .first, board ' + cells(t) + ' ' + cells(g) +
                       ' .second)' for b, g, _, t in BX_ROWS)
KINDS_LEAN = ', '.join('.' + k for k in SD_KINDS)

# Checks that differ from the module's in one place, and a QE row with one evidence flipped.
# The `negations` entry shows that each with nothing removed is the module's check.
VARIANTS = PREFIX + """
/-- `q8Ok` with the list of Q* as an argument. -/
def q8With (qs : List Board) (x : Board) : Bool := !isS x || !quiet x || qs.contains x || quietIn 8 x
/-- `wqOk` with the QP boards as an argument; QP1 (row 0) or QP2 (row 1) removed. -/
def wqWithout (qp : List Board) (x : Board) : Bool :=
  !isS x || ((RSource.targets x).all fun t => !qStarBoards.contains t.swapColors) ||
    (qp.contains x && (RMemory.immediate x || xStarBoards.contains x))
def qpNoQP1 : List Board := (pairsIn (qpRows.eraseIdx 0)).map Prod.fst
def qpNoQP2 : List Board := (pairsIn (qpRows.eraseIdx 1)).map Prod.fst
/-- `nxOk` with T1, T2 as an argument; T1 or T2 removed. -/
def nxWithout (tb : List Board) (x : Board) : Bool :=
  !isN x || ((RSource.targets x).all fun t => !xStarBoards.contains t.swapColors) || tb.contains x
def tNoT1 : List Board := boardsIn Frame4.all [([a,c,h], [d,e,g])] .first
def tNoT2 : List Board := boardsIn Frame4.all [([a,b,h], [d,e,g])] .first
/-- `ebOk` with the EB boards as an argument; EB1 (row 0) removed. -/
def ebWithout (eb : List Board) (x : Board) : Bool :=
  !isE x || ((RSource.targets x).all fun t => !tBoards.contains t.swapColors) || eb.contains x
def ebNoEB1 : List Board := (pairsIn (ebRows.eraseIdx 0)).map fun m => m.1.swapColors
/-- `slowOk` with the table of slow shapes as an argument; one row removed (adf 0, afg 1, deg 2). -/
def slowWith (shapes : List (List Cell10 × List Cell10)) (x : Board) : Bool :=
  Frame4.all.any fun fr =>
    let y := transform fr x
    shapes.any fun r => isWord y.black r.1 && r.2.all fun v => y.gray.has v
def slowOkWith (shapes : List (List Cell10 × List Cell10)) (x : Board) : Bool :=
  !(Rules.liveBoard x && x.turn == .first && RMemory.oneCenter x.black && closeIn .first 9 x &&
      !closeIn .first 7 x) ||
    (slowWith shapes x && !x.gray.has e && !x.gray.has f)
/-- QE1 with the evidence of its first move (h→d, E ei⇒a) flipped to C. -/
def qeFlip : List Cell10 × List Cell10 × List (List Cell10 × Bool) :=
  ([a,b,h], [e,g,i],
   [([a,b,d], false), ([a,c,h], true), ([a,f,h], true), ([b,c,h], false), ([b,d,h], false)])
"""

FALSE = 'proved that the proposition'

CLAIMS = {
    # name: (variants needed, Boolean claim claimed true)
    # 3: Lemma Q8 without Q*, at Q* (`cej/afg;흑`).
    'q8_without_qstar': (True, 'q8With [] (board [c,e,j] [a,f,g] .first)'),
    # 5.2: Lemma W9 without QP1 at QP1, without QP2 at QP2.
    'wq_without_qp1': (True, 'wqWithout qpNoQP1 (board [b,f,g] [c,e,j] .first)'),
    'wq_without_qp2': (True, 'wqWithout qpNoQP2 (board [d,f,g] [c,e,j] .first)'),
    # 6: the N entries into X* without T1 at T1, without T2 at T2.
    'nx_without_t1': (True, 'nxWithout tNoT1 (board [a,b,h] [d,e,g] .first)'),
    'nx_without_t2': (True, 'nxWithout tNoT2 (board [a,c,h] [d,e,g] .first)'),
    # 7.1: the E entries into T1, T2 without EB1, at EB1 read for Black (`dgi/abh;흑`).
    'eb_without_eb1': (True, 'ebWithout ebNoEB1 (board [d,g,i] [a,b,h] .first)'),
    # 2: Lemma (slow C1) without one shape, at a board with b = 9 of that shape.
    'slow_without_adf': (True, 'slowOkWith (slowShapes.eraseIdx 0) (board [a,d,f] [b,c,h] .first)'),
    'slow_without_afg': (True, 'slowOkWith (slowShapes.eraseIdx 1) (board [a,f,g] [b,c,j] .first)'),
    'slow_without_deg': (True, 'slowOkWith (slowShapes.eraseIdx 2) (board [d,e,g] [b,c,h] .first)'),
    # 4: BX1 within 8, BX2 within 6.
    'bx1_within_eight': (False, '(boardsIn Frame4.all [([a,d,e], [b,c,j])] .first).all (winIn .first bxMoves 8)'),
    'bx2_within_six': (False, '(boardsIn Frame4.all [([a,e,h], [c,d,g])] .first).all (winIn .first bxMoves 6)'),
    # 5.1: H_W within 8, `ace/fgj` within 9, `aeh/cfj` within 7.
    'hw_within_eight': (False, 'hwBoards.all (winIn .first hwTable 8)'),
    'ace_fgj_within_nine': (False, '(boardsIn Frame4.all [([a,c,e], [f,g,j])] .first).all (winIn .second sdGray 9)'),
    'aeh_cfj_within_seven': (False, '(boardsIn Frame4.all [([a,e,h], [c,f,j])] .first).all (winIn .second sdGray 7)'),
    # 3: Q* has q ≤ 9.
    'qstar_q_nine': (False, 'qStarBoards.all (quietIn 9)'),
    # 7.1: the bypass wins within 8 (it does within 9 and 11, so "within 10" is no false claim).
    'bypass_within_eight': (False, 'ebBoards.all fun x => winIn .second bypassMoves 8 x.swapColors'),
    # 7.1: QE1 with the evidence of h→d flipped from E to C.
    'qe_evidence_flipped': (True, 'Frame4.all.all (qeOk qeFlip)'),
}

FIXTURES = {
    # The chapter's tables, costs and statements on concrete boards.
    'chapter_tables': (0, PREFIX + """
/-- 1.2: SQ0 (Gray to move) has two moves; after each Black's b is 5 (W1 h→e, third marble a), not 3. -/
def sq0 : Board := board [a,f,h] [c,g,j] .second
example : ((RSource.targets sq0).length == 2 &&
    (RSource.targets sq0).all fun t => closeIn .first 5 t && !closeIn .first 3 t) = true := by decide +kernel
/-- 1.2: SQ1, its up-down copy and BX7 have six moves, each giving the other side W0. -/
example : ([board [a,b,e] [c,f,g] .second, board [e,h,i] [f,g,j] .second, board [b,e,h] [d,i,j] .first].all
    fun x => (RSource.targets x).length == 6 && (RSource.targets x).all RMemory.immediate) = true := by
  decide +kernel
example : transform .H (board [a,b,e] [c,f,g] .second) = board [e,h,i] [f,g,j] .second := by decide +kernel

/-- 2: the ten words of the four-frame table are the frames of `slowShapes`. -/
example : (slowShapes.map fun r => Frame4.all.map fun fr => CellSet.transform fr (CellSet.ofList r.1)) =
    [""" + TEN_LEAN + """] := by decide +kernel
/-- 2: `slowIn` holds on every copy of adf and deg, and on a copy of afg only with Gray on the copy of b, c. -/
example : ([""" + ADF_DEG_LEAN + """].all fun w => slowIn (board w [] .first)) = true := by
  decide +kernel
example : ([""" + AFG_LEAN + """].all fun r =>
    slowIn (board r.1 r.2 .first) && !slowIn (board r.1 [] .first) &&
      r.2.all fun v => !slowIn (board r.1 [v] .first)) = true := by decide +kernel
/-- 2: with Black on adf, a Black turn with b = 9 has Gray on b, c, h (the remark on adf). -/
example : RBaseGates.rowAll (fun x => !(Rules.liveBoard x && x.turn == .first && closeIn .first 9 x &&
    !closeIn .first 7 x) || isWord x.gray """ + cells(ADF_SLOW) + """) (CellSet.ofList [a,d,f]) = true := by
  decide +kernel
/-- 1.2: by the cheapest W1 the q of `bce/aij;회` is """ + str(BCE_Q[2]) + """ (the table's 8 is a bound). -/
example : (quietIn """ + str(BCE_Q[2]) + """ (""" + BCE_LEAN + """) &&
    !quietIn """ + str(BCE_Q[2] - 1) + """ (""" + BCE_LEAN + """)) = true := by decide +kernel

/-- 3: the 29 placements of S chapter 2.4 (BR2 blockade in the d-frame, N0 in the e-frame), Black to move,
are S and Q; they are 100 boards. -/
def q29 : List (List Cell10 × List Cell10) :=
  [""" + rows_lean(Q29) + """]
def q29Boards : List Board := boardsIn Frame4.all q29 .first
example : (q29Boards.all fun x => isS x && quiet x) = true := by decide +kernel
example : q29Boards.eraseDups.length = 100 := by decide +kernel
/-- 3: no board of H_L is Q. After one Black move from each root Gray has neither W0 nor W1. -/
def hlOut : List (Board × Board) :=
  [""" + HL_LEAN + """]
example : ((hlBoards.all fun x => !quiet x) && hlOut.all fun m => hlBoards.contains m.1 &&
    (RSource.targets m.1).contains m.2 && !RMemory.immediate m.2 && !entry .second m.2) = true := by decide +kernel
/-- 3: the three placements with a slow Gray are 8 boards: `cej/afg`, `cej/fgh` are Q*, `bej/afg` has
q ≤ 8; the other 26 have q ≤ 8. -/
def slow3 : List (List Cell10 × List Cell10) :=
  [""" + rows_lean(SLOW3) + """]
example : ((slow3.all q29.contains) && (boardsIn Frame4.all slow3 .first).eraseDups.length == 8) = true := by
  decide +kernel
example : ((boardsIn Frame4.all [([c,e,j], [a,f,g]), ([c,e,j], [f,g,h])] .first).all qStarBoards.contains &&
    (boardsIn Frame4.all [([b,e,j], [a,f,g])] .first).all fun x => !qStarBoards.contains x && quietIn 8 x) = true := by
  decide +kernel
example : ((q29.filter fun r => !slow3.contains r).length == 26 &&
    (boardsIn Frame4.all (q29.filter fun r => !slow3.contains r) .first).all
      fun x => !qStarBoards.contains x && quietIn 8 x) = true := by decide +kernel

/-- 4: Black's moves of BX1–BX6 are actual moves to the chapter's arrivals; the arrivals of BX2, BX3,
BX4, BX6 are small Q; the middle boards of BX1 and BX5 give Gray eight moves. -/
def bxTable : List (Board × Board) :=
  [""" + BX_LEAN + """]
example : (bxTable.all fun m => replyIn bxMoves m.1 == some m.2 && (RSource.targets m.1).contains m.2) = true := by
  decide +kernel
example : ([1, 2, 3, 5].all fun i => match bxTable[i]? with
    | some m => (smallQ.map Prod.fst).contains m.2
    | none => false) = true := by decide +kernel
example : [board [d,e,i] [b,c,j] .second, board [b,d,e] [c,i,j] .second].map (fun x => (RSource.targets x).length) =
    [8, 8] := by decide +kernel

/-- 5.1: the arrivals of SD1–SD6 are of the chapter's classes; SD4–SD6 are not Q*; SD5 and SD6 are the
half turn and the left-right copy of `bej/afg;흑`. -/
example : sdRows.map (fun r => kindOf (board r.1 r.2.2 .first)) = [""" + KINDS_LEAN + """] := by decide +kernel
example : ((sdRows.drop 3).all fun r => !qStarBoards.contains (board r.1 r.2.2 .first)) = true := by decide +kernel
example : transform .R (board [b,e,j] [a,f,g] .first) = board [a,f,i] [d,e,j] .first ∧
    transform .L (board [b,e,j] [a,f,g] .first) = board [b,f,h] [c,d,e] .first := by decide +kernel
/-- 5.1: at `aeh/cfj;흑` Black has nine moves, six of them give Gray W0. H_W plays i→h. -/
example : ((RSource.targets (board [a,e,h] [c,f,j] .first)).length == 9 &&
    ((RSource.targets (board [a,e,h] [c,f,j] .first)).filter RMemory.immediate).length == 6) = true := by
  decide +kernel
example : replyIn hwTable (board [a,e,i] [c,f,j] .first) = some (board [a,e,h] [c,f,j] .second) := by
  decide +kernel

/-- 5.2: QP2 is the left-right copy of X*. 6: NX3, NX4 are the up-down copies of NX1, NX2. -/
example : transform .L (board [d,e,g] [a,f,h] .first) = board [d,f,g] [c,e,j] .first := by decide +kernel
example : transform .H (board [d,e,g] [a,b,h] .second) = board [d,e,g] [a,h,i] .second ∧
    transform .H (board [d,e,g] [a,c,h] .second) = board [d,e,g] [a,h,j] .second := by decide +kernel

/-- 9: the three roots of the lower bound are the chapter's boards; the third is a copy of `ach/gij;흑`. -/
example : LowerHuman.h01.val = board [a,b,h] [d,e,g] .first ∧ LowerHuman.h02.val = board [a,c,h] [d,e,g] .first ∧
    LowerHuman.h03.val = board [c,h,j] [a,b,d] .first := by decide +kernel
example : (boardsIn Frame4.all [([a,c,h], [g,i,j])] .first).contains LowerHuman.h03.val = true := by decide +kernel

/-- The statements, as the chapter states them. -/
example : ∀ s : Rules.Position, Rules.winner s = none → StrongHuman.W s.val = true →
    ∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 11 := W_win_eleven
example : ∀ s : Rules.Position, Rules.winner s = none → StrongHuman.L s.val = true →
    ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 12 := L_win_twelve
example : AllWinsWithin 12 ∧ ∀ n, AllWinsWithin n → 12 ≤ n := maximum_twelve
example : ∀ s : Rules.Position, (s = LowerHuman.h01 ∨ s = LowerHuman.h02 ∨ s = LowerHuman.h03) →
    (∃ σ : Strategy Rules.game .second, WinWithin σ s 12) ∧
      ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ s 11 := root_exact
example : ∀ s : Rules.Position, Rules.liveBoard s.val = true → s.val.turn = .first →
    RMemory.oneCenter s.val.black = true → closeIn .first 9 s.val = true → closeIn .first 7 s.val = false →
    slowIn s.val = true ∧ s.val.gray.has e = false ∧ s.val.gray.has f = false := slow_c1
example : ∀ s : Rules.Position, isS s.val = true → quiet s.val = true → qStarBoards.contains s.val = false →
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 8 := q8
example : ∀ s : Rules.Position, bxSeven.contains s.val = true →
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 7 := bx_seven
""", None),
    # The new tables are the old DB-G's (StructuralChapter). Only this entry imports the old module.
    'old_tables': (0, """import Abalone.UpperHuman
import Abalone.StructuralChapter
open AbstractGame Abalone Abalone.Cell10 Abalone.EBDefense
set_option maxRecDepth 100000

example : UpperHuman.qpRows = StructuralChapter.qpRows := by decide +kernel
example : UpperHuman.nxRows = StructuralChapter.nxRows := by decide +kernel
example : UpperHuman.ebRows = StructuralChapter.ebRows := by decide +kernel
example : UpperHuman.bypassRows = StructuralChapter.bypassRows := by decide +kernel
/-- QE1–QE3 and their numbers of moves are the last three of the old six concessions. -/
example : (UpperHuman.qeRows.map fun r => (board r.1 r.2.1 .first, r.2.2.length)) = StructuralChapter.sixQ.drop 3 := by
  decide +kernel
/-- Q* (colour swapped), X* and T1, T2 are the old named boards. -/
example : (UpperHuman.qStarBoards.contains StructuralChapter.qStar.swapColors &&
    UpperHuman.xStarBoards.contains StructuralChapter.xStar &&
    StructuralChapter.longLosses.all UpperHuman.tBoards.contains) = true := by decide +kernel
""", None),
    # The new maximum 12 is the old one. Only this entry imports the old module.
    'old_maximum': (0, """import Abalone.UpperHuman
import Abalone.MaximumTwelve
open AbstractGame Abalone

example (n : Nat) : UpperHuman.AllWinsWithin n ↔ MaximumTwelve.AllWinsWithin n := Iff.rfl
example : type_of% UpperHuman.maximum_twelve = type_of% MaximumTwelve.maximum_twelve := rfl
example : MaximumTwelve.AllWinsWithin 12 ∧ ∀ n, MaximumTwelve.AllWinsWithin n → 12 ≤ n :=
  UpperHuman.maximum_twelve
""", None),
    'negations': (0, VARIANTS + """
/-- With nothing removed, each variant is the module's check. -/
example : q8With qStarBoards = q8Ok := rfl
example : wqWithout qpBoards = wqOk := rfl
example : nxWithout tBoards = nxOk := rfl
example : ebWithout ebBoards = ebOk := rfl
example : slowOkWith slowShapes = slowOk := rfl
""" + '\n'.join('example : (' + claim + ') = false := by decide +kernel' for _, claim in CLAIMS.values()) + '\n',
                  None),
}

for name, (variants, claim) in CLAIMS.items():
    FIXTURES['false:' + name] = (1, (VARIANTS if variants else PREFIX) +
                                 '\nexample : (' + claim + ') = true := by decide +kernel\n', FALSE)

# Bounds stronger than the theorems give.
FIXTURES['false:w_within_ten'] = (1, PREFIX + """
example : ∀ s : Rules.Position, Rules.winner s = none → StrongHuman.W s.val = true →
    ∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 10 := W_win_eleven
""", 'type mismatch')
FIXTURES['false:l_within_eleven'] = (1, PREFIX + """
example : ∀ s : Rules.Position, Rules.winner s = none → StrongHuman.L s.val = true →
    ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 11 := L_win_twelve
""", 'type mismatch')
