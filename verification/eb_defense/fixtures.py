"""Concrete fixtures for empty centres and one centre (proofs_v2/EB_DEFENSE.ko.md).

Each entry is (expected exit code, complete Lean source, diagnostic substring). The boards and moves of
the positive entries are the chapter's. Negative entries are genuinely false claims: their Python mirror
(.review/eb_defense_20261127/mirror.py and claims.py) evaluates each to false first, except
t11_without_aeg_bch and split_without_nine, and the positive
`negations` entry proves in Lean that each Boolean claim behind a rejection evaluates to `false`. A
`decide +kernel` rejection must be the verdict "proved that the proposition ... is false"; a stronger bound
than a theorem gives must fail to typecheck.
"""

PREFIX = """import Abalone.EBDefense
open AbstractGame Abalone Abalone.Cell10 Abalone.EBDefense
set_option maxRecDepth 100000
"""

# Tables that differ from the chapter's in one place. Rows are numbered from 0 in Lean.
VARIANTS = PREFIX + """
/-- The nine with `aej/bcg` playing ae→ei (the old witness) instead of a→d. -/
def nineOld : List (Board × Board) := blackIn Frame4.all (nineRows.set 8 ([a,e,j], [b,c,g], [e,i,j]))
/-- Gray's table with b→f at `dei/bch` instead of bc→fg. -/
def grayBF : List (Board × Board) := grayIn Frame4.all (nineGrayRows.set 3 ([d,e,i], [b,c,h], [c,f,h]))
/-- Gray's K_E table without EL5's reply i→e, and without H_L's fj→bf. -/
def noEL5 : List (Board × Board) := grayIn Frame4.all (keGray.eraseIdx 4)
def noHL : List (Board × Board) := grayIn Frame4.all (keGray.eraseIdx 6)
/-- Theorem 11's list without BX7 (row 9) and without the nine's `aeg/bch` (row 7). -/
def noBX7 : List Board := boardsIn Frame4.all (t11Rows.eraseIdx 9) .first
def noAegBch : List Board := boardsIn Frame4.all (t11Rows.eraseIdx 7) .first
def nineOk (bm gm : List (Board × Board)) (x : Board) : Bool :=
  blackAnswer bm x && (RSource.targets x).all fun z => Rules.liveBoard z && grayAnswer gm z
"""

FALSE = 'proved that the proposition'

CLAIMS = {
    # name: (variants needed, Boolean claim claimed true)
    'aej_bcg_ae_ei': (False, 'closes (board [e,i,j] [b,c,g] .second)'),
    'nine_table_ae_ei': (True, 'nineBoards.all (nineOk nineOld nineGray)'),
    'old_adh_line': (False, 'closes (board [a,d,e] [b,c,g] .second)'),
    'old_cdj_line': (False, 'closes (board [c,d,f] [a,b,g] .second)'),
    'line_pair_without_exception': (False, 'closes (board [e,f,h] [d,i,j] .second)'),
    'ke_without_el5_reply': (True, 'keBoards.all (winWith .second noEL5 5)'),
    'ke_without_hl_reply': (True, 'keBoards.all (winWith .second noHL 5)'),
    'ke_at_four': (False, 'keBoards.all (winWith .second keMoves 4)'),
    'hl_e_to_d_quiet_gray': (False, '!RMemory.immediate (board [a,c,d] [f,g,j] .second) && '
                                    '!entry .second (board [a,c,d] [f,g,j] .second)'),
    'hl_is_q': (False, 'quiet (board [a,c,e] [f,g,j] .first)'),
    'dei_bch_b_to_f': (True, 'nineBoards.all (nineOk nineMoves grayBF)'),
    'bx1_is_q': (False, 'quiet (board [a,d,e] [b,c,j] .first)'),
    'nine_is_q': (False, 'quiet (board [a,d,e] [b,c,g] .first)'),
    'bx_at_three': (False, 'bxWins.all (winWith .first bxMoves 3)'),
    't11_without_bx7': (True, 'RMemory.immediate (board [a,e,i] [b,c,d] .first) || '
                              'entry .first (board [a,e,i] [b,c,d] .first) || '
                              'noBX7.contains (board [a,e,i] [b,c,d] .first)'),
    't11_without_aeg_bch': (True, 'RMemory.immediate (board [a,e,g] [b,c,h] .first) || '
                                  'entry .first (board [a,e,g] [b,c,h] .first) || '
                                  'noAegBch.contains (board [a,e,g] [b,c,h] .first)'),
    'ef_without_w0': (False, '(RSource.targets (board [a,b,h] [c,i,j] .first)).all '
                             'fun l => !isE l.swapColors || !inKE l.swapColors'),
    'split_without_nine': (False, 'candidates.all fun x => bxWins.contains x || bx7Boards.contains x'),
}

FIXTURES = {
    # The chapter's tables and closings, and the theorems' statements.
    'chapter_tables': (0, PREFIX + """
-- 2.2: the two exceptions enter the gates abe (height 2) and abf (height 1); otherwise ab→ef is W1.
example : eTarget (board [a,b,h] [d,i,j] .first) = board [a,b,e] [d,i,j] .second := by decide +kernel
example : RBaseGates.level (board [a,b,e] [d,i,j] .second) = 2 := by decide +kernel
example : eTarget (board [a,b,j] [g,h,i] .first) = board [a,b,f] [g,h,i] .second := by decide +kernel
example : RBaseGates.level (board [a,b,f] [g,h,i] .second) = 1 := by decide +kernel
example : RBaseGates.centerSafe (eTarget (board [a,b,d] [g,h,i] .first)) = true := by decide +kernel
-- 2.3: the six new placements, all three Gray placements of each line, reach a brace base.
example : eTarget (board [a,d,h] [b,c,g] .first) = board [d,e,h] [b,c,g] .second := by decide +kernel
example : eTarget (board [a,d,h] [b,c,i] .first) = board [d,e,h] [b,c,i] .second := by decide +kernel
example : eTarget (board [a,d,h] [b,c,j] .first) = board [d,e,h] [b,c,j] .second := by decide +kernel
example : eTarget (board [c,d,j] [a,b,g] .first) = board [d,f,j] [a,b,g] .second := by decide +kernel
example : eTarget (board [c,d,j] [a,b,h] .first) = board [d,f,j] [a,b,h] .second := by decide +kernel
example : eTarget (board [c,d,j] [a,b,i] .first) = board [d,f,j] [a,b,i] .second := by decide +kernel
example : [board [d,e,h] [b,c,g] .second, board [d,e,h] [b,c,i] .second, board [d,e,h] [b,c,j] .second,
    board [d,f,j] [a,b,g] .second, board [d,f,j] [a,b,h] .second, board [d,f,j] [a,b,i] .second].all
    (fun t => RBaseGates.level t == 0) = true := by decide +kernel
-- 2.4: EL4 to EL6 are the up-down images of cdh/{abi,abj,abg}; EL3's reply reaches H_L.
example : [board [c,d,h] [a,b,i] .first, board [c,d,h] [a,b,j] .first, board [c,d,h] [a,b,g] .first].all inKE
    = true := by decide +kernel
example : replyIn keMoves (board [a,c,e] [g,i,j] .second) = some (board [a,c,e] [f,g,j] .first) := by
  decide +kernel
example : replyIn keMoves (board [c,d,e] [f,g,j] .second) = some (board [c,d,e] [b,f,g] .first) := by
  decide +kernel
-- 3.2: BX1's first and second moves, BX7 is Q.
example : replyIn bxMoves (board [a,d,e] [b,c,j] .first) = some (board [d,e,i] [b,c,j] .second) := by
  decide +kernel
example : replyIn bxMoves (board [d,e,i] [f,g,j] .first) = some (board [e,h,i] [f,g,j] .second) := by
  decide +kernel
example : quiet (board [b,e,h] [d,i,j] .first) = true := by decide +kernel
-- 3.3: Black's a→d at aej/bcg; Gray's bc→fg at dei/bch reaches the colour swap of K1.
example : replyIn nineMoves (board [a,e,j] [b,c,g] .first) = some (board [d,e,j] [b,c,g] .second) := by
  decide +kernel
example : replyIn nineGray (board [d,e,i] [b,c,h] .second) = some (board [d,e,i] [f,g,h] .first) := by
  decide +kernel
example : RBaseGates.cycle (board [d,e,i] [f,g,h] .first).swapColors = true := by decide +kernel
example : closes (board [d,g,h] [e,f,j] .first).swapColors = true := by decide +kernel
-- The theorems.
example (s : Rules.Position) (h : isE s.val = true) :
    RMemory.immediate s.val = true ∨ inKE s.val = true ∨ eGood s.val = true := e_direct s h
example (s : Rules.Position) (h : isE s.val = true) (out : inKE s.val = false) :
    Nonloss Rules.game .first s := e_nonloss s h out
example (s : Rules.Position) (h : inKE s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 14 := ke_lost s h
example : ∃ σ : Strategy Rules.game .second, WinWithin σ hl 12 := hl_lost
example (p l : Rules.Position) (h : isE p.val = true) (legal : Rules.game.Move p l)
    (wait : centersEmpty l.val = true) (win : FiniteWin Rules.game .first l) :
    RMemory.immediate p.val = true := e_dn p l h legal wait win
example (s : Rules.Position) (h : isB s.val = true) :
    RMemory.immediate s.val = true ∨ entry .first s.val = true ∨ candidates.contains s.val = true := t11 s h
example (s : Rules.Position) (h : bxWins.contains s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 13 := bx_won s h
example (s : Rules.Position) (h : bx7Boards.contains s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 10 := bx7_lost s h
example (s : Rules.Position) (h : nineBoards.contains s.val = true) :
    Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s := b9 s h
example (s : Rules.Position) (h : isB s.val = true) (q : quiet s.val = true) :
    bx7Boards.contains s.val = true := q_b s h q
example (p l : Rules.Position) (h : isB p.val = true) (legal : Rules.game.Move p l)
    (win : FiniteWin Rules.game .first l) :
    RMemory.immediate p.val = true ∨ entry .first p.val = true ∨ bxWins.contains p.val = true :=
  b_dn p l h legal win
example (p : Player) (ms : List (Board × Board)) (n : Nat) (s : Rules.Position)
    (live : Rules.liveBoard s.val = true) (h : winWith p ms n s.val = true) :
    ∃ σ : Strategy Rules.game p, WinWithin σ s (n + 9) := winWith_sound p ms n s live h
""", None),
    # The EE rule is the previous chapter's (RStartOuter.eeRule) except on the six placements.
    'old_rule': (0, """import Abalone.EBDefense
import Abalone.RStartOuter
open AbstractGame Abalone Abalone.Cell10 Abalone.EBDefense
set_option maxRecDepth 100000
example : eeShapes = RStartOuter.eeShapes := rfl
/-- The six placements as the rule reads them: the frames I and L (the H and R images are read in I and
L as the unchanged placements adh/{gij,bij,cij} and cdj/{ghi,ahi,bhi}). -/
def six : List Board := boardsIn [.I, .L]
  [([a,d,h], [b,c,g]), ([a,d,h], [b,c,i]), ([a,d,h], [b,c,j]),
   ([c,d,j], [a,b,g]), ([c,d,j], [a,b,h]), ([c,d,j], [a,b,i])] .first
example : six.all (fun x => isE x && eMove x != RStartOuter.outerMove x) = true := by decide +kernel
example : XFoundation.triples.all (fun bl => XFoundation.triples.all fun gr =>
    let x : Board := ⟨bl, gr, .first⟩
    !isE x || (RBaseGates.frameOf eeShapes x.black).isNone || six.contains x ||
      eMove x == RStartOuter.outerMove x) = true := by decide +kernel
""", None),
    # The chapter's boards are the old proofs' boards.
    'old_names': (0, """import Abalone.EBDefense
import Abalone.StructuralEDirect
open AbstractGame Abalone Abalone.Cell10 Abalone.EBDefense
set_option maxRecDepth 100000
def blackTurns (xs : List Board) : List Board := xs.filter (·.turn == .first)
def same (xs ys : List Board) : Bool := xs.all ys.contains && ys.all xs.contains
-- K_E is the old EL1–EL6, the nine are the old drawsB, the sixteen the old candidatesB.
example : same keBoards (blackTurns (StructuralChapter.orbits StructuralEDirect.kE)) = true := by decide +kernel
example : same nineBoards (blackTurns (StructuralChapter.orbits StructuralDNB.drawsB)) = true := by
  decide +kernel
example : same candidates (blackTurns (StructuralChapter.orbits StructuralDNB.candidatesB)) = true := by
  decide +kernel
example : same bx7Boards (blackTurns (StructuralChapter.orbits [StructuralClasses.bx7])) = true := by
  decide +kernel
example : same bxWins (blackTurns (StructuralChapter.orbits
    (StructuralClasses.shallowStarts ++ StructuralChapter.deepWinsB))) = true := by decide +kernel
-- BX5, BX6, BX7 under their old names are the up-down images of aei/bcj, aej/bch, aei/bcd.
example : transform .H (board [a,e,i] [b,c,j] .first) = board [b,e,h] [c,i,j] .first := by decide +kernel
example : transform .H (board [a,e,j] [b,c,h] .first) = board [c,e,h] [a,i,j] .first := by decide +kernel
example : transform .H (board [a,e,i] [b,c,d] .first) = board [b,e,h] [d,i,j] .first := by decide +kernel
""", None),
    # Each Boolean claim behind a rejection below evaluates to false.
    'negations': (0, VARIANTS + '\n'.join(
        f'example : ({claim}) = false := by decide +kernel  -- {name}' for name, (_, claim) in CLAIMS.items())
        + '\n', None),
}

for name, (variants, claim) in CLAIMS.items():
    FIXTURES['false:' + name] = (1, (VARIANTS if variants else PREFIX) +
                                 f'\nexample : ({claim}) = true := by decide +kernel\n', FALSE)

# Here the kernel itself evaluates the decision to `false` and rejects `Eq.refl true` (the elaborator does
# not report first); `negations` proves the claim is `false`.
FIXTURES['false:nine_table_ae_ei'] = FIXTURES['false:nine_table_ae_ei'][:2] + ('(kernel) application type mismatch',)

# A stronger bound than the theorem gives does not typecheck.
FIXTURES['false:hl_within_eleven'] = (1, PREFIX + """
example : ∃ σ : Strategy Rules.game .second, WinWithin σ hl 11 := hl_lost
""", 'type mismatch')
