"""Concrete fixtures for S and the strong solution (proofs_v2/S_STRONG_SOLUTION.ko.md).

Each entry is (expected exit code, complete Lean source, diagnostic substring). The boards and moves of
the positive entries are the chapter's. Of the fourteen rejections, twelve are genuinely false Boolean
claims and two are bounds stronger than the theorems give. The Python mirror
(.review/s_strong_20261128/claims.py) evaluates each Boolean claim that it can express to false first,
and the positive `negations` entry proves in Lean that every Boolean claim behind a rejection evaluates
to `false`. A `decide +kernel` rejection must be the verdict "proved that the proposition ... is
false"; a stronger bound than a theorem gives must fail to typecheck.
"""

PREFIX = """import Abalone.StrongHuman
open AbstractGame Abalone Abalone.Cell10 Abalone.EBDefense Abalone.SDefense Abalone.StrongHuman
set_option maxRecDepth 100000
"""

# 9.3: after each of Black's seven moves at cgj/adh, Gray's answer (Black after, Gray, Gray after).
# The checker compares these rows with the chapter's table.
START_ROWS = [
    ('j→f', 'cfg', 'adh', 'h→e', 'ade'),
    ('gj→fi', 'cfi', 'adh', 'h→e', 'ade'),
    ('j→i', 'cgi', 'adh', 'h→e', 'ade'),
    ('cg→bf', 'bfj', 'adh', 'h→e', 'ade'),
    ('c→f', 'fgj', 'adh', 'h→e', 'ade'),
    ('c→b', 'bgj', 'adh', 'a→e', 'deh'),
    ('g→f', 'cfj', 'adh', 'd→e', 'aeh'),
]


def cells(w):
    return '[' + ','.join(w) + ']'


START_LEAN = ',\n   '.join('(' + cells(b) + ', ' + cells(g) + ', ' + cells(t) + ')' for _, b, g, _, t in START_ROWS)

# Tables that differ from the chapter's in one place. Rows are numbered from 0 in Lean.
VARIANTS = PREFIX + """
/-- Gray's table SD1–SD6 without SD2 (row 1). SD2 (e→d at aeh/cfj) is its own up-down copy; SD3 is
the up-down copy of SD1 and SD6 that of SD5, so dropping one of those changes no table in four frames. -/
def noSD2 : List (Board × Board) := grayIn Frame4.all (sdRows.eraseIdx 1)
/-- H_L without `aeh/cfj` (row 0). -/
def noAeh : List Board := boardsIn Frame4.all (hlRows.eraseIdx 0) .first
/-- K_E with `aci/bdj` (an E Black turn of Z) added. -/
def wider : List Board := boardsIn Frame4.all [([a,c,i], [b,d,j])] .first
"""

FALSE = 'proved that the proposition'

CLAIMS = {
    # name: (variants needed, Boolean claim claimed true)
    # 2.2: the unchanged SP line be→eh at bej/cfg lands on a closing.
    'old_sp_line': (False, 'closes (board [e,h,j] [c,f,g] .second)'),
    # 4: H_L is a closing of S-DIRECT; S-DIRECT holds with H_L short of aeh/cfj.
    'hl_is_closing': (False, 'sGood (board [a,e,h] [c,f,j] .first)'),
    's_direct_without_aeh': (True, '!isS (board [a,e,h] [c,f,j] .first) || RMemory.immediate (board [a,e,h] [c,f,j] .first) || '
                                   'quiet (board [a,e,h] [c,f,j] .first) || noAeh.contains (board [a,e,h] [c,f,j] .first) || '
                                   'sGood (board [a,e,h] [c,f,j] .first)'),
    # 4: Gray wins H_L without SD2's reply, or within 11 plies (budget 2).
    'hl_without_sd2': (True, 'hlBoards.all (winWith .second noSD2 3)'),
    'hl_at_two': (False, 'hlBoards.all (winWith .second sdGray 2)'),
    # 2.1: a blockade of BR2 is not Q.
    'blockade_not_q': (False, '!quiet (board [a,d,e] [b,c,f] .first)'),
    # 5: DN-S without H_W, at DS1 read for Black (bfj/aeh, b→c).
    'dns_without_hw': (False, 'RMemory.immediate (board [b,f,j] [a,e,h] .first) || entry .first (board [b,f,j] [a,e,h] .first) || '
                              '(RSource.targets (board [b,f,j] [a,e,h] .first)).all fun t => !hlBoards.contains t.swapColors'),
    # 6.1: L_E wider than K_E (aci/bdj added) still satisfies DN at its predecessor aci/bdg (Gray, g→j).
    'wider_le_dn': (True, '!((RSource.targets (board [a,c,i] [b,d,g] .second)).any fun t => Rules.liveBoard t && '
                          '(L t || wider.contains t)) || W (board [a,c,i] [b,d,g] .second)'),
    # 9.2: one block's tally changed by one (aef, Gray to move: W 5, L 30, Z 0).
    'tally_w_plus_one': (False, 'tally (CellSet.ofList [a,e,f]) .second == (6, 30, 0)'),
    'tally_l_plus_one': (False, 'tally (CellSet.ofList [a,e,f]) .second == (5, 31, 0)'),
    'tally_z_plus_one': (False, 'tally (CellSet.ofList [a,e,f]) .second == (5, 30, 1)'),
    # 9.3: the standard start is W.
    'start_is_w': (False, 'W (board [c,g,j] [a,d,h] .first)'),
}

FIXTURES = {
    # The chapter's tables, closings and statements on concrete boards.
    'chapter_tables': (0, PREFIX + """
/-- 3: SQ0–SQ3, Gray to move, are Q; Gray has 2, 6, 6, 6 moves. -/
def sqs : List Board :=
  [board [a,f,h] [c,g,j] .second, board [a,b,e] [c,f,g] .second, board [d,e,i] [f,g,h] .second, sq3]
example : (sqs.all fun x => Rules.liveBoard x && quiet x) = true := by decide +kernel
example : sqs.map (fun x => (RSource.targets x).length) = [2, 6, 6, 6] := by decide +kernel

/-- 3: the Q entries of the chapter's table (start, arrival): each is an actual move into Q. -/
def entries : List (Board × Board) :=
  [(board [a,e,h] [c,g,j] .first, board [a,f,h] [c,g,j] .second),
   (board [a,e,h] [c,f,g] .first, board [a,b,e] [c,f,g] .second),
   (board [a,d,e] [f,g,h] .first, board [d,e,i] [f,g,h] .second),
   (board [d,e,g] [a,f,i] .first, board [d,e,j] [a,f,i] .second),
   (board [b,d,e] [c,f,g] .first, board [a,b,e] [c,f,g] .second)]
example : (entries.all fun m => (RSource.targets m.1).contains m.2 && quiet m.2 && W m.1) = true := by
  decide +kernel

/-- 4: H_L has 9, 9, 6 Black moves; the arrivals of SD1–SD6 (Black to move) are Q. -/
example : (hlRows.map fun r => (RSource.targets (board r.1 r.2 .first)).length) = [9, 9, 6] := by
  decide +kernel
def sdArrivals : List Board :=
  [board [a,d,e] [b,c,f] .first, board [a,d,h] [c,e,j] .first, board [d,e,h] [f,i,j] .first,
   board [c,d,e] [b,f,g] .first, board [a,f,i] [d,e,j] .first, board [b,f,h] [c,d,e] .first]
example : (sdArrivals.all fun x => Rules.liveBoard x && quiet x) = true := by decide +kernel
example : sdRows.map (fun r => board r.1 r.2.2 .first) = sdArrivals := by decide +kernel
/-- 4.3: SD4 is unit 1's H_L row of Gray's K_E table. -/
example : keGray[6]? = sdRows[3]? := by decide

/-- 4.4: H_W plays i→h; the arrival, colour swapped, is H_L (`cfj/aeh`, the mirror of `aeh/cfj`). -/
example : replyIn hwMoves (board [a,e,i] [c,f,j] .first) = some (board [a,e,h] [c,f,j] .second) := by
  decide +kernel
example : hlBoards.contains (board [c,f,j] [a,e,h] .first) = true := by decide +kernel

/-- 2.2: the changed line, bej against cfg plays e→a to `abj/cfg;회`, a closing. -/
example : sMove (board [b,e,j] [c,f,g] .first) = some (board [a,b,j] [c,f,g] .second) := by decide +kernel
example : (sGood (board [b,e,j] [c,f,g] .first) && closes (board [a,b,j] [c,f,g] .second)) = true := by
  decide +kernel

/-- 5: DS1–DS10 arrive on the three H_L, in the chapter's order. -/
example : dnsRows.map (fun r => (r.1, r.2.2)) =
    [([a,e,h], [c,f,j]), ([a,e,h], [c,f,j]), ([a,e,h], [c,f,j]), ([a,e,h], [c,f,j]), ([a,e,h], [c,f,j]),
     ([a,e,h], [c,f,j]), ([a,c,e], [f,g,j]), ([a,c,e], [f,g,j]), ([a,f,h], [d,e,g]), ([a,f,h], [d,e,g])] := by
  decide

/-- 9.3: Black's rule j→f at the standard start lands on a closing (E-DIRECT). -/
def s0 : Board := board [c,g,j] [a,d,h] .first
example : eMove s0 = some (board [c,f,g] [a,d,h] .second) := by decide +kernel
example : eGood s0 = true := by decide +kernel
/-- 9.3: Black has seven moves; after each, Gray's answer of the chapter's table lands on Gray's
closing (read colour swapped). -/
def startRows : List (List Cell10 × List Cell10 × List Cell10) :=
  [""" + START_LEAN + """]
def startGray : List (Board × Board) := grayIn [.I] startRows
example : ((RSource.targets s0).length == 7 && (RSource.targets s0).all (grayAnswer startGray) &&
    (startGray.map Prod.fst).all (RSource.targets s0).contains) = true := by decide +kernel

/-- The statements, as the chapter states them. -/
example : ∀ s : Rules.Position, Rules.winner s = none → W s.val = true →
    ∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 15 := W_win
example : ∀ s : Rules.Position, Rules.winner s = none → L s.val = true →
    ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 14 := L_win
example : ∀ s : Rules.Position, s.val ∈ starts →
    Zp s ∧ Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s := start_draw
""", None),
    # The changed SP line: the new rule and RStartCentral.spRule differ on S exactly at bej/cfg.
    'old_rule': (0, """import Abalone.StrongHuman
import Abalone.RStartCentral
open AbstractGame Abalone Abalone.Cell10 Abalone.EBDefense Abalone.SDefense Abalone.StrongHuman
open Abalone.RBaseGates (frameOf sevenShapes braceRule)
set_option maxRecDepth 100000

/-- `sMove` with the SP rule of the previous chapter. -/
def sMoveOld (x : Board) : Option Board :=
  match frameOf sevenShapes x.black with
  | some fr => playIn fr braceRule x
  | none =>
    match frameOf nineShapes x.black with
    | some fr => playIn fr RStartCentral.spRule x
    | none => none

def bejCfg : List Board := boardsIn Frame4.all [([b,e,j], [c,f,g])] .first
def differ : List Board := allBoards.filter fun x => isS x && sMove x != sMoveOld x

example : (differ.length == 4 && differ.all bejCfg.contains) = true := by decide +kernel
/-- The old line does not close bej/cfg; the new one does. -/
example : (bejCfg.all fun x => !closes ((sMoveOld x).getD x) && sGood x) = true := by decide +kernel
""", None),
    # The new W, L are the old strong solution's and the old structural W, L, on every live position.
    # This follows from the two strong solutions; nothing is computed.
    'old_wl': (0, """import Abalone.StrongHuman
import Abalone.StrongSolution
import Abalone.StructuralClassBridge
open AbstractGame Abalone

theorem nl_any {s : Rules.Position} (n1 : Nonloss Rules.game .first s)
    (n2 : Nonloss Rules.game .second s) : ∀ p, Nonloss Rules.game p s
  | .first => n1
  | .second => n2

theorem new_W (s : Rules.Position) (live : Rules.winner s = none) :
    StrongHuman.W s.val = true ↔ FiniteWin Rules.game s.val.turn s := by
  constructor
  · intro w
    obtain ⟨σ, win⟩ := StrongHuman.W_win s live w
    exact ⟨σ, win.winFrom⟩
  · intro fw
    rcases StrongHuman.strong_solution s live with ⟨w, _⟩ | ⟨_, σ, win⟩ | ⟨_, n1, n2⟩
    · exact w
    · exact (fw.not_nonloss_other ⟨σ, win.1⟩).elim
    · exact (fw.not_nonloss_other (nl_any n1 n2 _)).elim

theorem new_L (s : Rules.Position) (live : Rules.winner s = none) :
    StrongHuman.L s.val = true ↔ FiniteWin Rules.game s.val.turn.other s := by
  constructor
  · intro l
    obtain ⟨σ, win⟩ := StrongHuman.L_win s live l
    exact ⟨σ, win.winFrom⟩
  · intro fw
    rcases StrongHuman.strong_solution s live with ⟨_, σ, win⟩ | ⟨l, _⟩ | ⟨_, n1, n2⟩
    · exact (Nonloss.not_finiteWin_other ⟨σ, win.1⟩ fw).elim
    · exact l
    · exact (fw.not_nonloss_other (nl_any n1 n2 _)).elim

/-- 9.1: Z is the set of live boards where neither side has a finite win. -/
theorem new_Z (s : Rules.Position) (live : Rules.winner s = none) :
    StrongHuman.Zp s ↔
      ¬ FiniteWin Rules.game s.val.turn s ∧ ¬ FiniteWin Rules.game s.val.turn.other s := by
  constructor
  · intro z
    exact ⟨fun fw => z.2.1 ⟨live, (new_W s live).mpr fw⟩, fun fw => z.2.2 ⟨live, (new_L s live).mpr fw⟩⟩
  · intro ⟨nw, nl⟩
    apply StrongHuman.Zp_of live
    · cases h : StrongHuman.W s.val
      · rfl
      · exact (nw ((new_W s live).mp h)).elim
    · cases h : StrongHuman.L s.val
      · rfl
      · exact (nl ((new_L s live).mp h)).elim

theorem old_W (s : Rules.Position) (live : Rules.winner s = none) :
    StructuralWin.W s = true ↔ FiniteWin Rules.game s.val.turn s := by
  constructor
  · intro w
    rcases StrongSolution.strong_solution s live with ⟨_, fw⟩ | ⟨l, _⟩ | ⟨z, _⟩
    · exact fw
    · exact (StrongSolution.exclusive s ⟨w, l⟩).elim
    · exact (z.2.1 w).elim
  · intro fw
    rcases StrongSolution.strong_solution s live with ⟨w, _⟩ | ⟨_, fw'⟩ | ⟨_, n1, n2⟩
    · exact w
    · obtain ⟨σ, win⟩ := fw'
      exact (fw.not_nonloss_other ⟨σ, win.1⟩).elim
    · exact (fw.not_nonloss_other (nl_any n1 n2 _)).elim

theorem old_L (s : Rules.Position) (live : Rules.winner s = none) :
    StructuralWin.L s = true ↔ FiniteWin Rules.game s.val.turn.other s := by
  constructor
  · intro l
    rcases StrongSolution.strong_solution s live with ⟨w, _⟩ | ⟨_, fw⟩ | ⟨z, _⟩
    · exact (StrongSolution.exclusive s ⟨w, l⟩).elim
    · exact fw
    · exact (z.2.2 l).elim
  · intro fw
    rcases StrongSolution.strong_solution s live with ⟨_, fw'⟩ | ⟨l, _⟩ | ⟨_, n1, n2⟩
    · obtain ⟨σ, win⟩ := fw'
      exact (Nonloss.not_finiteWin_other ⟨σ, win.1⟩ fw).elim
    · exact l
    · exact (fw.not_nonloss_other (nl_any n1 n2 _)).elim

/-- 9.1, corollary: the new W and L are the old ones (`StructuralWin.W`, `L`, as in
`StrongSolution.strong_solution`) and the old structural `sWin`, `sLoss`. -/
theorem same (s : Rules.Position) (live : Rules.winner s = none) :
    StrongHuman.W s.val = StructuralWin.W s ∧ StrongHuman.L s.val = StructuralWin.L s ∧
    StructuralWin.W s = StructuralClasses.sWin s ∧ StructuralWin.L s = StructuralClasses.sLoss s := by
  refine ⟨Bool.eq_iff_iff.mpr ((new_W s live).trans (old_W s live).symm),
    Bool.eq_iff_iff.mpr ((new_L s live).trans (old_L s live).symm), ?_, ?_⟩
  · exact Bool.eq_iff_iff.mpr ⟨StructuralClassBridge.W_sWin live, StructuralClasses.sWin_W⟩
  · exact Bool.eq_iff_iff.mpr ⟨StructuralClassBridge.L_sLoss live, StructuralClasses.sLoss_L⟩
""", None),
    # The chapter's boards are the old proof's: H_L is F60, F68, F69, H_W is F70, DS1–DS10 are the old
    # DS01–DS10 in the order of the chapter's section 10.
    'old_names': (0, """import Abalone.StrongHuman
import Abalone.StructuralProse
open AbstractGame Abalone Abalone.Cell10 Abalone.EBDefense Abalone.SDefense
set_option maxRecDepth 100000

def blackTurns (xs : List Board) : List Board := xs.filter (·.turn == .first)
def same (xs ys : List Board) : Bool := xs.all ys.contains && ys.all xs.contains

example : same hlBoards (blackTurns (StructuralChapter.orbits StructuralChapter.deepLosses)) = true := by
  decide +kernel
example : same hwBoards (blackTurns (StructuralChapter.orbit StructuralChapter.deepWinS)) = true := by
  decide +kernel
/-- DS1–DS10 are the old rows DS02, DS05, DS04, DS03, DS06, DS01, DS08, DS07, DS09, DS10. -/
example : dnsRows.map (fun r => (board r.1 r.2.1 .second, board r.1 r.2.2 .first)) =
    [1, 4, 3, 2, 5, 0, 7, 6, 8, 9].filterMap fun i =>
      (StructuralProse.dnsRows[i]?).map fun r => (r.pred, r.arr) := by decide +kernel
/-- The pairs in four frames, read for Black, are the old pairs whose first board is Black's turn. -/
example : (dnsPairs.all fun m => StructuralProse.pairs.contains m) &&
    ((StructuralProse.pairs.filter (·.1.turn == .first)).all dnsPairs.contains) = true := by decide +kernel
""", None),
    'negations': (0, VARIANTS + '\n'.join(
        'example : (' + claim + ') = false := by decide +kernel' for _, claim in CLAIMS.values()) + '\n', None),
}

for name, (variants, claim) in CLAIMS.items():
    FIXTURES['false:' + name] = (1, (VARIANTS if variants else PREFIX) +
                                 '\nexample : (' + claim + ') = true := by decide +kernel\n', FALSE)

# Bounds stronger than the theorems give.
FIXTURES['false:w_within_fourteen'] = (1, PREFIX + """
example : ∀ s : Rules.Position, Rules.winner s = none → W s.val = true →
    ∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 14 := W_win
""", 'type mismatch')
FIXTURES['false:l_within_thirteen'] = (1, PREFIX + """
example : ∀ s : Rules.Position, Rules.winner s = none → L s.val = true →
    ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 13 := L_win
""", 'type mismatch')
