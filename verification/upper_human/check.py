"""Strict build, axiom audit, dependency check, fixtures and kernel replay for the upper bound and the longest win.

Runs the pinned Lake on formal/ without rewriting any input. `Abalone.UpperHuman` is the Lean side of
proofs_v2/DISTANCE_UPPER.ko.md: the costs b and q as Boolean bounds (`closeIn`, `quietIn`), the winner's
table with costs (`winIn`, sound for every table), Lemma (slow C1), Lemma Q8 and the three backward
enumerations (into Q*, X*, T1·T2) checked by the kernel on every live board (120 blocks), the chapter's
tables checked on their boards (13 checks), the bounds of the five classes as theorems, Theorem DB-G
(W within 11, L within 12) and the longest win (`maximum_twelve`, with the lower bound of `LowerHuman`).
Every theorem of the module must use only the standard axioms, stay inside the previous units' modules,
`LowerHuman` and this one, and reach none of R's starts, R's non-loss, the old strong solution, the level
and distance tables, the search, the old lower bound, the old maximum 12 or the old structural decisions.
The old proofs (`MaximumTwelve.maximum_twelve`, `StructuralClasses.dbg_win`, `StructuralClasses.dbg_loss`)
are the controls: the same report must flag them through constants and modules other than their own. Since
2026-11-30 formal/Abalone.lean imports the module (verification/v2_library); the build still names it.
"""
from pathlib import Path
import argparse
import hashlib
import itertools
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'formal'
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(HERE))
from extensions.v3.code.io_utils import guard_output_directory
from fixtures import FIXTURES, TEN_WORDS, AFG_GRAY, Q29, SLOW3, BX_ROWS, SD_KINDS, HL_OUT, ADF_SLOW, BCE_Q

U_MODULE = 'formal/Abalone/UpperHuman.lean'
MODULE_SHA = {U_MODULE: '8b4bf285499866274f2df90b9364dbf364a10cbbf35c54b04c6d03ded3ad9fff'}
CHAPTER = 'proofs_v2/DISTANCE_UPPER.ko.md'
CHAPTER_SHA = '51d3045d11c553b16644272085d5ead247d68f652a01c3f9d308f0c8b371d10a'  # the whole chapter
S_CHAPTER = 'proofs_v2/S_STRONG_SOLUTION.ko.md'
# Files this unit must not change: unit 1 and the previous units as committed, the old modules the controls
# and the fixtures use, the library root.
UPSTREAM = {
    'formal/Abalone/EBDefense.lean': '10d9a67ad7173e95bc0f538ebdf62ad03b9f8f833c6b505aaab268060bfafd9a',
    'proofs_v2/EB_DEFENSE.ko.md': '94419433c0e5aec0bfee16e78f853d4b9492ff4e0707f315f03884ecc5684467',
    'formal/Abalone/RBaseGates.lean': '3e973e795893b1347123777757366bcabc9e080964126d4f79c1b9b9734e887f',
    'proofs_v2/R_BRACE_AND_GATES.ko.md': '3f724862eabf62591bace684801a77b023a02958ead07027e46fd8abb41e5350',
    'proofs_v2/R_START_ENTRIES.ko.md': '563160ea10a0e89d57cacf3980f2309f4f8895fd75bf33ee2fb5397594a04510',
    'formal/Abalone/RStartCentral.lean': '3add2c734550b248b7dddde9cae55ed34077a6f939705fb31cabd4e7613817e3',
    'formal/Abalone/RStartOuter.lean': 'da89497b4d924ff9d8324513bb056de928fb39b2e531ba187666584e786ee19b',
    'formal/Abalone/LowerHuman.lean': '7999bdbd0df9929fbeb04031b5ee806045c8da5a39fb6dec0045141d743e4e89',
    'proofs_v2/DISTANCE_LOWER.ko.md': 'fbfeb06e4685bd0bded818c09475a5472c26e592aad1589b1ee7e2aa8fc85c2c',
    'formal/Abalone/SDefense.lean': '87793abd48395e7d6bf8f43b2ea3aa05ff5841ec1372c515141c08a873d1935d',
    'formal/Abalone/StrongHuman.lean': '6ac39d7d4bbc6729552c3244b03a292c76b64d709779970564d0bfcbabf79cee',
    'proofs_v2/S_STRONG_SOLUTION.ko.md': 'f5df8eba0a1fdf9de38118c71154940d4dabf1b13bb1b25caa3269c15b095fd8',
    'formal/Abalone/StrongSolution.lean': 'a972228826fcc24e81368873e165ba7180b968eccd397b1ad20d427b3d29ab98',
    'formal/Abalone/StructuralClasses.lean': 'b4ca272eca717f554f44cd75298cc156e77f0e7cf064b6f99c81985f3942d1ed',
    'formal/Abalone/StructuralClassBridge.lean': '1fef7a590a2a189875efe9afeac48b092ee48ff9a5a9f6eeb7537fcf592f85f7',
    'formal/Abalone/StructuralSDefense.lean': '0bf1afca34c3fca73b979bbca3532df59380a71722ab8cff1927a0388a969efa',
    'formal/Abalone/StructuralChapter.lean': '6cba4dddce0aa279ad264d7c73054856eaa97fc140d6bd353a4feae19819cdba',
    'formal/Abalone/StructuralProse.lean': '47fe7a842e285703424ac2516fcf6b262782c5f32c3cd41524e6bec880c2f260',
    'formal/Abalone/StructuralEDirect.lean': '7e7ab2714923f3f9294f5a465305766fe5f332c58791c5a54213541504e8a412',
    'formal/Abalone/StructuralDNB.lean': '2dd90810ca07ae3d50707d73154dd2ae47b5d05c72d08762e5058e02d0bbb122',
    'formal/Abalone/MaximumTwelve.lean': '7db6e6ea74abe9e3c9dd67c645b2ef67bf9104a8e104df5e7a8964d4b265139d',
    'formal/Abalone.lean': 'e9ab018d61c201f505aa249225721e80effc1f63f3ba83f6ed87a68fcb967921',
}
# Every file below proofs/ (79 files: the chapters and their indexes), as one digest of paths and contents.
PROOFS_SHA = '35696a35c2cafb3a835392c143f3fcfce72f483dda8809feaae320aad61e1d12'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
# The previous units' 23 modules, LowerHuman (whose own reach is inside them) and this one.
MODULES = {
    'Abalone.RGeometry', 'Abalone.Rules', 'Abalone.RMemory', 'Abalone.RSource', 'Abalone.XBaseGeometry',
    'Abalone.ImmediateCertificate', 'Abalone.ImmediateWin', 'Abalone.CenterCertificate', 'Abalone.CenterWin',
    'Abalone.RBaseGates', 'Abalone.ColorSwap', 'Abalone.RColorNonloss', 'Abalone.RuleEquivalence',
    'Abalone.MoveSpec', 'Abalone.MoveSpecAction', 'Abalone.MoveSpecGeometry', 'Abalone.MoveSpecOperations',
    'Abalone.RawGeometry', 'Abalone.RawPreservation', 'Abalone.RawValidity', 'Abalone.EBDefense',
    'Abalone.SDefense', 'Abalone.StrongHuman', 'Abalone.LowerHuman', 'Abalone.UpperHuman',
}
FORBIDDEN_MODULES = {
    'Abalone.RWholeComplete', 'Abalone.RWholeHandoff', 'Abalone.RBaseNonloss', 'Abalone.RGame',
    'Abalone.RSourceCheck', 'Abalone.RSourceTable', 'Abalone.RStartCentral', 'Abalone.RStartOuter',
    'Abalone.UpperSearch', 'Abalone.SearchSolution', 'Abalone.LevelTable', 'Abalone.LevelCheck',
    'Abalone.DistanceTable', 'Abalone.StrongSolution', 'Abalone.StructuralNamed', 'Abalone.StructuralWin',
    'Abalone.StructuralChapter', 'Abalone.StructuralChapterTable', 'Abalone.StructuralChapterCheck',
    'Abalone.StructuralChapterFamilies', 'Abalone.StructuralClasses', 'Abalone.StructuralArgument',
    'Abalone.StructuralDNB', 'Abalone.StructuralEDirect', 'Abalone.StructuralDNS', 'Abalone.StructuralSDefense',
    'Abalone.StructuralSCurrent', 'Abalone.StructuralRound', 'Abalone.StructuralProse',
    'Abalone.StructuralProseRest', 'Abalone.StructuralClassBridge', 'Abalone.StructuralDistanceMap',
    'Abalone.BoardSymmetry', 'Abalone.LowerDodge', 'Abalone.LowerPrincipal', 'Abalone.MaximumTwelve',
}
IMPORTS = {U_MODULE: ['Abalone.StrongHuman', 'Abalone.LowerHuman']}
WORDS = [''.join(t) for t in itertools.combinations('abcdefghij', 3)]
U_BLOCKS = {'k_' + w: 'RBaseGates.rowAll upAll (CellSet.ofList [' + ','.join(w) + ']) = true' for w in WORDS}
# The table checks, whitespace normalised.
U_CHECKS = {
    'small_q_check': 'smallQ.all (fun r => Rules.liveBoard r.1 && quiet r.1 && quietIn r.2 r.1) = true',
    'qstar_check': 'qStarBoards.all (fun x => isS x && quiet x && quietIn 10 x && !quietIn 9 x) = true',
    'bx_within_check': '(bxWins.all (fun x => Rules.liveBoard x && winIn .first bxMoves 9 x) && '
                       'bx7Boards.all (fun x => Rules.liveBoard x && winIn .second [] 2 x) && '
                       'bxSeven.all (fun x => bxWins.contains x && winIn .first bxMoves 7 x)) = true',
    'sd_q_check': '(sdRows.zip sdQ).all (fun r => Frame4.all.all fun fr => Rules.liveBoard (sdArrival r.1 fr) && '
                  'quiet (sdArrival r.1 fr) && quietIn r.2 (sdArrival r.1 fr)) = true',
    'hl_within_check': '(hlBoards.all (fun x => Rules.liveBoard x && winIn .second sdGray 10 x) && '
                       '(boardsIn Frame4.all [([a,e,h], [c,f,j])] .first).all (fun x => hlBoards.contains x && '
                       'winIn .second sdGray 8 x)) = true',
    'hw_within_check': 'hwBoards.all (fun x => Rules.liveBoard x && winIn .first hwTable 9 x) = true',
    'qp_check': '((pairsIn qpRows).all (fun m => isS m.1 && (RSource.targets m.1).contains m.2 && '
                'qStarBoards.contains m.2.swapColors) && (pairsIn (qpRows.take 1)).all (fun m => '
                'RMemory.immediate m.1) && (pairsIn (qpRows.drop 1)).all (fun m => xStarBoards.contains m.1) && '
                'xStarBoards.all (fun x => isS x && qpBoards.contains x)) = true',
    'nx_check': '((pairsIn nxRows).all (fun m => (RSource.targets m.1).contains m.2 && xStarBoards.contains m.2 && '
                'tBoards.contains m.1.swapColors) && tBoards.all (fun x => isN x && (pairsIn nxRows).any fun m => '
                'm.1.swapColors == x)) = true',
    'eb_check': '((pairsIn ebRows).all (fun m => (RSource.targets m.1).contains m.2 && tBoards.contains m.2) && '
                'ebBoards.all (fun x => isE x && winIn .second bypassMoves 11 x.swapColors)) = true',
    'qe_check': 'qeRows.all (fun r => Frame4.all.all (qeOk r)) = true',
    'bypass_qe': '(bypassRows.map Prod.snd == qeRows.map fun r => board r.1 r.2.1 .first) = true',
    'tables_facts': '(qStarBoards.length == 4 && xStarBoards.length == 4 && tBoards.length == 8 && '
                    'ebBoards.length == 12 && bypassMoves.length == 12 && qpBoards.length == 8 && '
                    '(pairsIn nxRows).length == 16 && hwTable.length == 28 && bxSeven.length == 12 && '
                    '(qeRows.map fun r => r.2.2.length) == [5, 4, 5]) = true',
    'roots_L': '(StrongHuman.L LowerHuman.h01.val && StrongHuman.L LowerHuman.h02.val && '
               'StrongHuman.L LowerHuman.h03.val && tBoards.contains LowerHuman.h01.val && '
               'tBoards.contains LowerHuman.h02.val && inKE LowerHuman.h03.val) = true',
}
U_MAIN = {'owner_to_move_table', 'owner_waiting_table', 'w0_one', 'closeIn_sound', 'winIn_sound',
          'quietIn_sound', 'check_all', 'up_at', 'slow_at', 'q8_at', 'wq_at', 'nx_at', 'eb_at', 'slow_c1', 'q8',
          'bx_nine', 'bx_seven', 'bx7_two', 'hl_ten', 'hl_eight', 'hw_nine', 'eb_eleven', 'nine_le_budgetS',
          'budgetS_le',
          'budgetS_out', 'budgetS_in', 'ten_le_budgetN', 'budgetN_le', 'budgetN_out', 'budgetN_in', 'quiet_A',
          'winA_seven', 'winB_nine', 'lossB_two', 'winS_within', 'lossS_ten', 'winLow_within', 'lossLow_ten',
          'winN_eleven', 'lossN_within', 'lossMid_within', 'winE_eleven', 'winAt_eleven', 'W_win_eleven',
          'ke_twelve', 'lossAt_twelve', 'L_win_twelve', 'winner_unique', 'all_wins_within_twelve', 'root_exact',
          'twelve_needed', 'maximum_twelve'} | set(U_CHECKS) | set(U_BLOCKS)
U_DEFS = {'tableOf', 'closeIn', 'winIn', 'quietIn', 'pairsIn', 'smallQ', 'slowShapes', 'slowIn', 'slowOk',
          'qStarBoards', 'q8Ok', 'bxSeven', 'sdQ', 'sdArrival', 'hwTable', 'xStarBoards', 'qpRows', 'qpBoards',
          'wqOk', 'budgetS', 'tBoards', 'nxRows', 'isN', 'nxOk', 'budgetN', 'ebRows', 'bypassRows',
          'bypassMoves', 'ebBoards', 'qeRows', 'qeOk', 'ebOk', 'upAll', 'AllWinsWithin'}
# The main theorems' statements (binders and conclusion), whitespace normalised.
U_STATEMENTS = {
    'owner_to_move_table': '(p : Player) (s : Rules.Position) (live : Rules.winner s = none) (turn : s.val.turn = p) '
                           '(owns : CenterWin.Owns p s.val = true) : ∃ σ : Strategy Rules.game p, '
                           'WinWithin σ s (tableOf p s.val)',
    'owner_waiting_table': '(p : Player) (s : Rules.Position) (live : Rules.winner s = none) '
                           '(turn : s.val.turn = p.other) (owns : CenterWin.Owns p s.val = true) '
                           '(calm : RMemory.immediate s.val = false) : ∃ σ : Strategy Rules.game p, '
                           'WinWithin σ s (tableOf p s.val + 1)',
    'closeIn_sound': '{p : Player} {k : Nat} {s : Rules.Position} (live : Rules.liveBoard s.val = true) '
                     '(hc : closeIn p k s.val = true) : ∃ σ : Strategy Rules.game p, WinWithin σ s k',
    'winIn_sound': '(p : Player) (ms : List (Board × Board)) : ∀ (k : Nat) (s : Rules.Position), '
                   'Rules.liveBoard s.val = true → winIn p ms k s.val = true → ∃ σ : Strategy Rules.game p, '
                   'WinWithin σ s k',
    'quietIn_sound': '{k : Nat} {s : Rules.Position} (live : Rules.liveBoard s.val = true) '
                     '(h : quietIn k s.val = true) : ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s k',
    'check_all': ': RBaseGates.everyBoard upAll = true',
    'slow_c1': '(s : Rules.Position) (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first) '
               '(one : RMemory.oneCenter s.val.black = true) (nine : closeIn .first 9 s.val = true) '
               '(seven : closeIn .first 7 s.val = false) : slowIn s.val = true ∧ s.val.gray.has e = false ∧ '
               's.val.gray.has f = false',
    'q8': '(s : Rules.Position) (h : isS s.val = true) (q : quiet s.val = true) '
          '(out : qStarBoards.contains s.val = false) : ∃ σ : Strategy Rules.game .second, WinWithin σ s 8',
    'bx_nine': '(s : Rules.Position) (h : bxWins.contains s.val = true) : ∃ σ : Strategy Rules.game .first, '
               'WinWithin σ s 9',
    'bx_seven': '(s : Rules.Position) (h : bxSeven.contains s.val = true) : ∃ σ : Strategy Rules.game .first, '
                'WinWithin σ s 7',
    'bx7_two': '(s : Rules.Position) (h : bx7Boards.contains s.val = true) : ∃ σ : Strategy Rules.game .second, '
               'WinWithin σ s 2',
    'hl_ten': '(s : Rules.Position) (h : hlBoards.contains s.val = true) : ∃ σ : Strategy Rules.game .second, '
              'WinWithin σ s 10',
    'hl_eight': '(s : Rules.Position) (h : (boardsIn Frame4.all [([a,e,h], [c,f,j])] .first).contains s.val = true) '
                ': ∃ σ : Strategy Rules.game .second, WinWithin σ s 8',
    'hw_nine': '(s : Rules.Position) (h : hwBoards.contains s.val = true) : ∃ σ : Strategy Rules.game .first, '
               'WinWithin σ s 9',
    'eb_eleven': '(s : Rules.Position) (h : ebBoards.contains s.val = true) : ∃ σ : Strategy Rules.game .first, '
                 'WinWithin σ s 11',
    'quiet_A': '{s : Rules.Position} (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first) '
               '(hk : kindOf s.val = .A) (q : quiet s.val = true) : lossA s.val = true',
    'winA_seven': '(h : winA s.val = true) : ∃ σ : Strategy Rules.game .first, WinWithin σ s 7',
    'winB_nine': '(h : winB s.val = true) : ∃ σ : Strategy Rules.game .first, WinWithin σ s 9',
    'lossB_two': '(h : lossB s.val = true) : ∃ σ : Strategy Rules.game .second, WinWithin σ s 2',
    'winS_within': '(hk : kindOf s.val = .S) (h : winS s.val = true) : ∃ σ : Strategy Rules.game .first, '
                   'WinWithin σ s (budgetS s.val)',
    'lossS_ten': '(h : lossS s.val = true) : ∃ σ : Strategy Rules.game .second, WinWithin σ s 10',
    'winN_eleven': '(h : winN s.val = true) : ∃ σ : Strategy Rules.game .first, WinWithin σ s 11',
    'lossN_within': '(hk : kindOf s.val = .N) (h : lossN s.val = true) : ∃ σ : Strategy Rules.game .second, '
                    'WinWithin σ s (budgetN s.val)',
    'winE_eleven': '(hk : kindOf s.val = .E) (h : winE s.val = true) : ∃ σ : Strategy Rules.game .first, '
                   'WinWithin σ s 11',
    'winAt_eleven': '(h : winAt s.val = true) : ∃ σ : Strategy Rules.game .first, WinWithin σ s 11',
    'ke_twelve': '(s : Rules.Position) (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first) '
                 '(h : inKE s.val = true) : ∃ σ : Strategy Rules.game .second, WinWithin σ s 12',
    'lossAt_twelve': '(s : Rules.Position) (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first) '
                     '(h : lossAt s.val = true) : ∃ σ : Strategy Rules.game .second, WinWithin σ s 12',
    'W_win_eleven': '(s : Rules.Position) (live : Rules.winner s = none) (w : StrongHuman.W s.val = true) : '
                    '∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 11',
    'L_win_twelve': '(s : Rules.Position) (live : Rules.winner s = none) (l : StrongHuman.L s.val = true) : '
                    '∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 12',
    'all_wins_within_twelve': ': AllWinsWithin 12',
    'root_exact': '(s : Rules.Position) (h : s = LowerHuman.h01 ∨ s = LowerHuman.h02 ∨ s = LowerHuman.h03) : '
                  '(∃ σ : Strategy Rules.game .second, WinWithin σ s 12) ∧ ¬ ∃ σ : Strategy Rules.game .second, '
                  'WinWithin σ s 11',
    'twelve_needed': '{n : Nat} (bound : AllWinsWithin n) : 12 ≤ n',
    'maximum_twelve': ': AllWinsWithin 12 ∧ ∀ n, AllWinsWithin n → 12 ≤ n',
    # The auxiliary theorems.
    'w0_one': '{p : Player} {s : Rules.Position} (live : Rules.liveBoard s.val = true) (turn : s.val.turn = p) (im : RMemory.immediate s.val = true) : ∃ σ : Strategy Rules.game p, WinWithin σ s 1',
    'up_at': '{x : Board} (live : Rules.liveBoard x = true) : upAll x = true',
    'slow_at': '{x : Board} (live : Rules.liveBoard x = true) : slowOk x = true',
    'q8_at': '{x : Board} (live : Rules.liveBoard x = true) : q8Ok x = true',
    'wq_at': '{x : Board} (live : Rules.liveBoard x = true) : wqOk x = true',
    'nx_at': '{x : Board} (live : Rules.liveBoard x = true) : nxOk x = true',
    'eb_at': '{x : Board} (live : Rules.liveBoard x = true) : ebOk x = true',
    'nine_le_budgetS': '(x : Board) : 9 ≤ budgetS x',
    'budgetS_le': '(x : Board) : budgetS x ≤ 11',
    'budgetS_out': '{x : Board} (h : xStarBoards.contains x = false) : budgetS x = 9',
    'budgetS_in': '{x : Board} (h : xStarBoards.contains x = true) : budgetS x = 11',
    'ten_le_budgetN': '(x : Board) : 10 ≤ budgetN x',
    'budgetN_le': '(x : Board) : budgetN x ≤ 12',
    'budgetN_out': '{x : Board} (h : tBoards.contains x = false) : budgetN x = 10',
    'budgetN_in': '{x : Board} (h : tBoards.contains x = true) : budgetN x = 12',
    'winLow_within': '(h : winLow s.val = true) : ∃ σ : Strategy Rules.game .first, WinWithin σ s (budgetS s.val)',
    'lossLow_ten': '(h : lossLow s.val = true) : ∃ σ : Strategy Rules.game .second, WinWithin σ s 10',
    'lossMid_within': '(h : lossMid s.val = true) : ∃ σ : Strategy Rules.game .second, WinWithin σ s (budgetN s.val)',
    'winner_unique': '{s : Rules.Position} {p q : Player} (hp : FiniteWin Rules.game p s) (hq : FiniteWin Rules.game q s) : p = q',
}
# The definitions that carry the chapter's statements and tables, whitespace normalised.
U_DEFINITIONS = [
    'def tableOf (p : Player) (x : Board) : Nat := match p with | .first => CenterWin.table x | .second => '
    'CenterWin.table x.swapColors',
    'def closeIn (p : Player) (k : Nat) (x : Board) : Bool := x.turn == p && ((RMemory.immediate x && '
    'decide (1 ≤ k)) || (CenterWin.Owns p x && decide (tableOf p x ≤ k)) || (RSource.targets x).any fun t => '
    'safeArrival p t && decide (tableOf p t + 2 ≤ k))',
    'def winIn (p : Player) (ms : List (Board × Board)) : Nat → Board → Bool | 0, _ => false | k + 1, x => '
    'if x.turn = p then closeIn p (k + 1) x || match replyIn ms x with | none => false | some t => '
    '(RSource.targets x).contains t && Rules.liveBoard t && winIn p ms k t else (RSource.targets x).all '
    'fun y => Rules.liveBoard y && winIn p ms k y',
    'def quietIn (k : Nat) (x : Board) : Bool := winIn x.turn.other [] k x',
    'def pairsIn (rs : List (Board × Board)) : List (Board × Board) := rs.flatMap fun m => Frame4.all.map '
    'fun fr => (transform fr m.1, transform fr m.2)',
    'def smallQ : List (Board × Nat) := [(board [a,f,h] [c,g,j] .second, 6), (board [a,b,e] [c,f,g] .second, 2), '
    '(board [e,h,i] [f,g,j] .second, 2), (board [a,f,i] [c,d,g] .second, 6), (board [a,f,i] [c,d,j] .second, 6), '
    '(board [b,c,e] [a,i,j] .second, 8), (board [b,e,h] [d,i,j] .first, 2)]',
    'def slowShapes : List (List Cell10 × List Cell10) := [([a,d,f], []), ([a,f,g], [b,c]), ([d,e,g], [])]',
    'def slowIn (x : Board) : Bool := Frame4.all.any fun fr => let y := transform fr x slowShapes.any fun r => '
    'isWord y.black r.1 && r.2.all fun v => y.gray.has v',
    'def slowOk (x : Board) : Bool := !(Rules.liveBoard x && x.turn == .first && RMemory.oneCenter x.black && '
    'closeIn .first 9 x && !closeIn .first 7 x) || (slowIn x && !x.gray.has e && !x.gray.has f)',
    'def qStarBoards : List Board := boardsIn Frame4.all [([c,e,j], [a,f,g])] .first',
    'def q8Ok (x : Board) : Bool := !isS x || !quiet x || qStarBoards.contains x || quietIn 8 x',
    'def bxSeven : List Board := boardsIn Frame4.all [([a,e,h], [c,d,g]), ([a,e,h], [c,d,j]), ([a,e,h], [c,g,j])] '
    '.first',
    'def sdQ : List Nat := [2, 6, 2, 8, 8, 8]',
    'def sdArrival (r : List Cell10 × List Cell10 × List Cell10) (fr : Frame4) : Board := transform fr '
    '(board r.1 r.2.2 .first)',
    'def hwTable : List (Board × Board) := hwMoves ++ sdGray.map fun m => (m.1.swapColors, m.2.swapColors)',
    'def xStarBoards : List Board := boardsIn Frame4.all [([d,e,g], [a,f,h])] .first',
    'def qpRows : List (Board × Board) := [(board [b,f,g] [c,e,j] .first, board [a,f,g] [c,e,j] .second), '
    '(board [d,f,g] [c,e,j] .first, board [a,f,g] [c,e,j] .second)]',
    'def qpBoards : List Board := (pairsIn qpRows).map Prod.fst',
    'def wqOk (x : Board) : Bool := !isS x || ((RSource.targets x).all fun t => !qStarBoards.contains '
    't.swapColors) || (qpBoards.contains x && (RMemory.immediate x || xStarBoards.contains x))',
    'def budgetS (x : Board) : Nat := if xStarBoards.contains x then 11 else 9',
    'def tBoards : List Board := boardsIn Frame4.all [([a,b,h], [d,e,g]), ([a,c,h], [d,e,g])] .first',
    'def nxRows : List (Board × Board) := [(board [d,e,g] [a,b,h] .second, board [d,e,g] [a,f,h] .first), '
    '(board [d,e,g] [a,c,h] .second, board [d,e,g] [a,f,h] .first), (board [d,e,g] [a,h,i] .second, '
    'board [d,e,g] [a,f,h] .first), (board [d,e,g] [a,h,j] .second, board [d,e,g] [a,f,h] .first)]',
    'def isN (x : Board) : Bool := Rules.liveBoard x && x.turn == .first && kindOf x == .N',
    'def nxOk (x : Board) : Bool := !isN x || ((RSource.targets x).all fun t => !xStarBoards.contains '
    't.swapColors) || tBoards.contains x',
    'def budgetN (x : Board) : Nat := if tBoards.contains x then 12 else 10',
    'def ebRows : List (Board × Board) := [(board [a,b,h] [d,g,i] .second, board [a,b,h] [d,e,g] .first), '
    '(board [a,c,h] [b,d,g] .second, board [a,c,h] [d,e,g] .first), (board [a,c,h] [d,g,i] .second, '
    'board [a,c,h] [d,e,g] .first)]',
    'def bypassRows : List (Board × Board) := [(board [a,b,h] [d,g,i] .second, board [a,b,h] [e,g,i] .first), '
    '(board [a,c,h] [b,d,g] .second, board [a,c,h] [b,e,g] .first), (board [a,c,h] [d,g,i] .second, '
    'board [a,c,h] [e,g,i] .first)]',
    'def bypassMoves : List (Board × Board) := pairsIn bypassRows',
    'def ebBoards : List Board := (pairsIn ebRows).map fun m => m.1.swapColors',
    'def qeRows : List (List Cell10 × List Cell10 × List (List Cell10 × Bool)) := [([a,b,h], [e,g,i], '
    '[([a,b,d], true), ([a,c,h], true), ([a,f,h], true), ([b,c,h], false), ([b,d,h], false)]), ([a,c,h], '
    '[b,e,g], [([a,c,d], false), ([a,c,i], false), ([a,f,h], true), ([c,d,h], true)]), ([a,c,h], [e,g,i], '
    '[([a,b,h], true), ([a,c,d], true), ([a,f,h], true), ([b,c,h], false), ([c,d,h], false)])]',
    "def qeOk (r : List Cell10 × List Cell10 × List (List Cell10 × Bool)) (fr : Frame4) : Bool := let x := "
    "transform fr (board r.1 r.2.1 .first) Rules.liveBoard x && !RMemory.immediate x && (RSource.targets x).length "
    "== r.2.2.length && r.2.2.all fun m => let y := transform fr (board m.1 r.2.1 .second) (RSource.targets "
    "x).contains y && Rules.liveBoard y && ((r.2.2.filter fun m' => m'.1 == m.1).length == 1) && (if m.2 then "
    "RMemory.immediate y else !RMemory.immediate y && entry .second y)",
    'def ebOk (x : Board) : Bool := !isE x || ((RSource.targets x).all fun t => !tBoards.contains t.swapColors) || '
    'ebBoards.contains x',
    'def upAll (x : Board) : Bool := slowOk x && q8Ok x && wqOk x && nxOk x && ebOk x',
    'def AllWinsWithin (n : Nat) : Prop := ∀ (s : Rules.Position) (p : Player), Rules.winner s = none → '
    'FiniteWin Rules.game p s → ∃ σ : Strategy Rules.game p, WinWithin σ s n',
]
# 8: the theorems that state the bounds of each class (W, L), in the chapter's order (12.2).
CLASS_THEOREMS = {'A': ('winA_seven', 'StrongHuman.lossA_sound'), 'B': ('winB_nine', 'lossB_two'),
                  'S': ('winS_within', 'lossS_ten'), 'N': ('winN_eleven', 'lossN_within'),
                  'E': ('winE_eleven', 'ke_twelve')}
# The constants of RSource the theorems may reach: the actual moves and what they are built from (set from
# the dependency report; R's starts are not among them).
RSOURCE = {'Abalone.RSource.targets', 'Abalone.RSource.targets._proof_1', 'Abalone.RSource.mem_targets_iff',
           'Abalone.RSource.mem_targets_iff._simp_1_2', 'Abalone.RSource.mem_targets_iff._simp_1_3'}
# The controls and what each must be caught by, besides itself and its own module.
CONTROLS = {
    'Abalone.MaximumTwelve.maximum_twelve': (
        {'Abalone.UpperSearch.twelve', 'Abalone.UpperSearch.masks', 'Abalone.UpperSearch.loss_of_mask',
         'Abalone.LowerDodge.h01_no_eleven', 'Abalone.LowerDodge.dodge'},
        {'Abalone.UpperSearch', 'Abalone.LowerDodge', 'Abalone.StructuralWin'}),
    'Abalone.StructuralClasses.dbg_win': (
        {'Abalone.StructuralClasses.sWin', 'Abalone.StructuralChapter.Won', 'Abalone.StructuralChapter.qLe',
         'Abalone.StructuralChapter.slowShape', 'Abalone.StructuralChapter.qStar', 'Abalone.StrongSolution.posOf'},
        {'Abalone.StructuralChapter', 'Abalone.StructuralWin', 'Abalone.StrongSolution'}),
    'Abalone.StructuralClasses.dbg_loss': (
        {'Abalone.StructuralClasses.sLoss', 'Abalone.StructuralChapter.Won', 'Abalone.StructuralChapter.qLe',
         'Abalone.StructuralChapter.slowShape', 'Abalone.StructuralChapter.qStar', 'Abalone.StrongSolution.posOf'},
        {'Abalone.StructuralChapter', 'Abalone.StructuralWin', 'Abalone.StrongSolution'}),
}
FIXTURE_COUNTS = (4, 19)  # positive entries; rejections (17 false claims, 2 bounds stronger than the theorems)
# The top-level lines of the module that are not a theorem, a definition or `set_option maxRecDepth 100000 in`,
# in order (comments stripped).
U_STRUCTURE = [
    'import Abalone.StrongHuman', 'import Abalone.LowerHuman', 'namespace Abalone.UpperHuman',
    'open AbstractGame Abalone Cell10 Abalone.EBDefense Abalone.SDefense Abalone.StrongHuman',
    'open Abalone.RBaseGates (isWord)', 'section',
    'variable (s : Rules.Position) (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first)',
    'include live turn', 'omit live turn in', 'end', 'end Abalone.UpperHuman']
# The theorems stated inside the section (their statements also take `s`, `live`, `turn`), and the one that
# omits `live` and `turn`.
U_SECTION = ['winA_seven', 'winB_nine', 'lossB_two', 'winS_within', 'lossS_ten', 'winLow_within', 'lossLow_ten',
             'winN_eleven', 'lossN_within', 'lossMid_within', 'winE_eleven', 'winAt_eleven']
U_OMIT = 'lossB_two'
# The theorems that section 12 of the chapter does not name: the readings of `check_all` at one board and the
# arithmetic of the two budgets.
U_SILENT = ['up_at', 'slow_at', 'q8_at', 'wq_at', 'nx_at', 'eb_at', 'nine_le_budgetS', 'budgetS_le', 'budgetS_out',
            'budgetS_in', 'ten_le_budgetN', 'budgetN_le', 'budgetN_out', 'budgetN_in']


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def proofs_digest():
    h = hashlib.sha256()
    files = sorted((p for p in (ROOT / 'proofs').rglob('*') if p.is_file()), key=lambda p: tuple(part.lower() for part in p.relative_to(ROOT).parts))
    for p in files:
        h.update(p.relative_to(ROOT).as_posix().encode() + b'\0' + hashlib.sha256(p.read_bytes()).digest())
    return len(files), h.hexdigest()


def bare_source(file):
    text = (ROOT / file).read_text(encoding='utf-8')
    return re.sub(r'--[^\n]*', '', re.sub(r'/\-.*?\-/', '', text, flags=re.S))


def declared(text):
    theorems = set(re.findall(r'^(?:set_option \S+ \S+ in\n)?theorem (\S+)', text, re.M))
    defs = set(re.findall(r'^(?:noncomputable )?(?:def|abbrev|structure|inductive) (\S+)', text, re.M))
    return theorems, defs


def norm(s):
    return ' '.join(s.split())


def statement(text, name):
    """Binders and conclusion, up to `:=`, `where` or the first line of a proof by pattern matching."""
    m = re.search(r'^theorem ' + re.escape(name) + r'\b(.*?)(?: :=| where|\n +\|)', text, re.M | re.S)
    return norm(m.group(1)) if m else None


def definition(text, head):
    """The definition starting with `head`, up to the next line that is blank or not indented."""
    lines = text[text.index(head):].split('\n')
    body = [lines[0]]
    for line in lines[1:]:
        if not line.startswith(' '):
            break
        body.append(line)
    return norm('\n'.join(body))


# ---- the chapter's tables and the module's rows ------------------------------------------------------

def lean_rows(text, name, arity):
    body = text[text.index('def ' + name + ' :'):]
    body = body[:body.index('\n\n')]
    cells = r'\[(\w(?:,\w)*)\]'
    pattern = r'\(' + ', '.join([cells] * arity) + r'\)'
    return [tuple(''.join(x.split(',')) for x in r) for r in re.findall(pattern, body)]


BOARD = r'board \[(\w),(\w),(\w)\] \[(\w),(\w),(\w)\] \.(first|second)'


def lean_pairs(text, name):
    """The rows `(board .., board ..)` of a list of board pairs, as ((Black, Gray, turn), (Black, Gray, turn))."""
    body = text[text.index('def ' + name + ' :'):]
    body = norm(body[:body.index('\n\n')])
    out = []
    for g in re.findall(r'\(' + BOARD + ', ' + BOARD + r'\)', body):
        out.append(((''.join(g[0:3]), ''.join(g[3:6]), g[6]), (''.join(g[7:10]), ''.join(g[10:13]), g[13])))
    return out


def lean_frame_rows(text, name):
    """The rows of `def name : List Board := boardsIn Frame4.all [...] .first`."""
    m = re.search(r'def ' + name + r' : List Board :=\s*boardsIn Frame4\.all \[(.*?)\] \.first', text, re.S)
    require(m is not None, name + ' is not a list of rows in four frames')
    return [(''.join(g[0:3]), ''.join(g[3:6]))
            for g in re.findall(r'\(\[(\w),(\w),(\w)\], \[(\w),(\w),(\w)\]\)', m.group(1))]


def section(chapter, start, end):
    require(start in chapter, 'The text has no part that begins: ' + start[:60])
    i = chapter.index(start)
    j = chapter.index(end, i + len(start))
    return chapter[i:j]


def moved(bl, src, dst):
    """Black or Gray cells after the label src→dst (no push)."""
    require(set(src) <= set(bl) and len(src) == len(dst), 'Label does not fit: ' + bl + ' ' + src + '→' + dst)
    return ''.join(sorted((set(bl) - set(src)) | set(dst)))


def frame_maps():
    """Frame4 of RGeometry (`frameCell`), checked against the notation of S chapter 0."""
    text = definition(bare_source('formal/Abalone/RGeometry.lean'), 'def frameCell ')
    maps = {f: {c: c for c in 'abcdefghij'} for f in 'ILHR'}
    for f, x, y in re.findall(r'\| \.(L|H|R), \.([a-j]) => \.([a-j])', text):
        maps[f][x] = y
    require(all(len(re.findall(r'\| \.' + f + r', \.[a-j] => \.[a-j]', text)) == 10 for f in 'LHR') and
            '| .I, cell => cell' in text, 'frameCell changed')
    s = (ROOT / S_CHAPTER).read_text(encoding='utf-8')
    m = re.search(r'좌우: ([^.]+)\. 상하: ([^.]+)\. 반바퀴: ([^|]+?) \|', s)
    require(m is not None, 'The frame notation of S chapter 0 is missing')
    for f, spec in zip('LHR', m.groups()):
        named = {c: c for c in 'abcdefghij'}
        for x, y in re.findall(r'(\w)↔(\w)', spec):
            named[x], named[y] = y, x
        require(named == maps[f], 'S chapter 0 and RGeometry.frameCell differ for ' + f)
    return maps


FRAMES = None


def img(f, w):
    return ''.join(sorted(FRAMES[f][c] for c in w))


def images(b, g):
    return {(img(f, b), img(f, g)) for f in 'ILHR'}


def board_of(s):
    m = re.fullmatch(r'`(\w{3})/(\w{3});(흑|회)`', s.strip())
    require(m is not None, 'Not a board: ' + s)
    return m.group(1), m.group(2), 'first' if m.group(3) == '흑' else 'second'


def bound_of(text, name):
    """The ply bound of a theorem: a number, or ('budgetS' | 'budgetN')."""
    st = statement(text, name)
    require(st is not None, 'No statement: ' + name)
    m = re.search(r'WinWithin σ s (\d+)$', st)
    if m:
        return int(m.group(1))
    m = re.search(r'WinWithin σ s \((budgetS|budgetN) s\.val\)$', st)
    require(m is not None, 'No bound in ' + name)
    return m.group(1)


def budget(text, name):
    m = re.search(r'def ' + name + r' \(x : Board\) : Nat := if (\w+)\.contains x then (\d+) else (\d+)', norm(text))
    require(m is not None, name + ' is not a two-valued budget')
    return m.group(1), int(m.group(2)), int(m.group(3))


def chapter_checks(chapter, u_text):
    """The chapter's tables against the module's rows (order and move labels included)."""
    eb_text = bare_source('formal/Abalone/EBDefense.lean')
    s_text = bare_source('formal/Abalone/SDefense.lean')
    sh_text = bare_source('formal/Abalone/StrongHuman.lean')
    lh_text = bare_source('formal/Abalone/LowerHuman.lean')
    s_chapter = (ROOT / S_CHAPTER).read_text(encoding='utf-8')
    kernel = kernel_checks(u_text)

    # 1.2: the small Q and their q.
    sec = section(chapter, '| 국면 | 어디에 | 이기는 쪽의 답과 b | q |', '\n\n')
    rows = [(b, g, 'first' if t == '흑' else 'second', int(q)) for b, g, t, q in re.findall(
        r'^\| [^`|]*`(\w{3})/(\w{3});(흑|회)`[^|]*\|.*\| (\d+) \|$', sec, re.M)]
    small = [(''.join(g[0:3]), ''.join(g[3:6]), g[6], int(g[7])) for g in re.findall(
        r'\(' + BOARD + r', (\d+)\)', norm(u_text[u_text.index('def smallQ'):u_text.index('def slowShapes')]))]
    require(len(rows) == 7 and rows == small, 'The chapter and the module differ in smallQ')
    require(lean_frame_rows(eb_text, 'bx7Boards') == [rows[6][:2]], 'BX7 of the chapter is not EBDefense.bx7Boards')

    # 2: the three slow shapes, Gray on b, c for afg, the other centre empty; the ten words.
    m = re.search(r'X의 세 칸은 대칭으로 `(\w{3})`, `(\w{3})`, `(\w{3})` 가운데 하나다\. `(\w{3})`의 사본이면 '
                  r'상대가 (\w), (\w)를 같은 대칭으로', chapter)
    require(m is not None and '다른 중앙은 비어 있고' in chapter, 'Lemma (slow C1) is missing')
    shapes = list(m.groups()[0:3])
    shape_rows = [(''.join(w.split(',')), ''.join(o.split(','))) for w, o in re.findall(
        r'\(\[(\w,\w,\w)\], \[((?:\w(?:,\w)*)?)\]\)', definition(u_text, 'def slowShapes '))]
    lean_shapes = [w for w, _ in shape_rows]
    require(shapes == lean_shapes, 'The slow shapes of the chapter and slowShapes differ')
    require([(w, o) for w, o in shape_rows if o] == [(m.group(4), m.group(5) + m.group(6))],
            'slowShapes does not ask the other side on b, c for afg only')
    require('slowShapes.any fun r => isWord y.black r.1 && r.2.all fun v => y.gray.has v' in
            definition(u_text, 'def slowIn '), 'slowIn does not read slowShapes')
    require('!x.gray.has e && !x.gray.has f' in definition(u_text, 'def slowOk '), 'slowOk does not ask e, f empty')
    sec = section(chapter, '| 모양 | id, 좌우, 상하, 반바퀴 |', '\n\n')
    ten = re.findall(r'^\| `(\w{3})` \| `(\w{3})`, `(\w{3})`, `(\w{3})`, `(\w{3})` \|$', sec, re.M)
    require([r[0] for r in ten] == shapes and [r[1:] for r in ten] == [tuple(img(f, w) for f in 'ILHR') for w in shapes],
            'The four-frame table of section 2 is not the frames of the three shapes')
    require([r[1:] for r in ten] == TEN_WORDS, 'The four-frame table and the fixture rows differ')
    require([''.join(sorted(img(f, 'bc'))) for f in 'ILHR'] == list(AFG_GRAY), 'The frames of b, c differ')
    m = re.search(r'세 모양의 네 틀 사본은 (열) 가지다', chapter)
    slow_ten = {w for r in ten for w in r[1:]}
    require(m is not None and len(slow_ten) == 10, 'The ten slow words')

    # 3: the 29 placements, the same as S chapter 2.3/2.4; the three bold ones; Q*.
    sec = section(chapter, '| 갈래 | 회색 칸 | 느린 모양 |', '\n\n')
    placements, bold, branch = [], [], {}
    for kind, blacks, grays, slow in re.findall(r'^\| (BR2 봉쇄|N0) ((?:`\w{3}`(?:, )?)+) \| (.+?) \| (.+?) \|$',
                                                sec, re.M):
        bl = re.findall(r'`(\w{3})`', blacks)
        groups = [re.findall(r'`(\w{3})`', x) for x in grays.split(' / ')]
        require(len(groups) == len(bl), 'Placement row does not fit: ' + blacks)
        pairs = [(b, g) for b, gs in zip(bl, groups) for g in gs]
        named = re.findall(r'\*\*`(\w{3})`\*\*', slow)
        require((slow == '없음') == (not named), 'Slow column: ' + slow)
        require(named == [g for _, g in pairs if g in slow_ten], 'The slow column is not the ten words: ' + blacks)
        bold += [(b, g) for b, g in pairs if g in slow_ten]
        placements += pairs
        for b, g in pairs:
            branch.setdefault(kind, {}).setdefault(b, set()).add(g)
    require(placements == Q29, 'The 29 placements and the fixture rows differ')
    require(bold == SLOW3, 'The three slow placements and the fixture rows differ')
    sec = section(s_chapter, '| 흑 | 회색 | SP 장의 근거 | 이 장 | 국면 |', '\n\n')
    old_n0 = {b: set(re.findall(r'\w{3}', g)) for b, g in re.findall(r'^\| (\w{3}) \| ([a-j, ]+) \| N0 \|', sec, re.M)}
    sec = section(s_chapter, '| 갈래 | 흑 | 회색 | 배치 | 국면 | 이 장 |', '\n\n')
    old_br2, counts = {}, {}
    for head, b, g, n, k in re.findall(r'^\| ([^|]*?) *\| (\w{3}) \| ([a-j, ]+) \| (\d+) \| (\d+) \| Q \|$', sec, re.M):
        old_br2[b] = set(re.findall(r'\w{3}', g))
        counts['BR2'] = [x + int(y) for x, y in zip(counts.get('BR2', [0, 0]), (n, k))]
    m2 = re.search(r'^\| 받침 없는 흑, N0 \| ([a-j, ]+) \| 2\.3절 표 \| (\d+) \| (\d+) \| Q \|$', sec, re.M)
    require(m2 is not None and set(re.findall(r'\w{3}', m2.group(1))) == set(old_n0), 'S chapter 2.4 N0 row')
    counts['N0'] = [int(m2.group(2)), int(m2.group(3))]
    require(branch.get('BR2 봉쇄') == old_br2 and branch.get('N0') == old_n0,
            'The 29 placements of section 3 are not those of S chapter 2.3/2.4')
    m = re.search(r'BR2 봉쇄 (\d+)배치\(d-틀\)와 N0 (\d+)배치\(e-틀\), 합 (\d+)배치, (\d+)국면', chapter)
    every = set().union(*(images(b, g) for b, g in placements))
    require(m is not None and [int(x) for x in m.groups()] ==
            [counts['BR2'][0], counts['N0'][0], len(placements), len(every)] ==
            [sum(len(v) for v in old_br2.values()), sum(len(v) for v in old_n0.values()), 29,
             counts['BR2'][1] + counts['N0'][1]], 'The counts of section 3 (11, 18, 29, 100)')
    m = re.search(r'남는 것은 \*\*(세) 배치\((두) 궤도, 흑 차례 (\d+)국면\)\*\*다', chapter)
    orbits = {frozenset(images(b, g)) for b, g in bold}
    require(m is not None and len(bold) == 3 and len(orbits) == 2 and
            int(m.group(3)) == len(set().union(*orbits)), 'The three placements, two orbits, 8 boards')
    m = re.search(r'나머지 (\d+)배치에서는', chapter)
    require(m is not None and int(m.group(1)) == len(placements) - len(bold), 'The other 26 placements')
    m = re.search(r'\*\*Q\\\*\.\*\* `(\w{3})/(\w{3});회`와 그 사본이다', chapter)
    require(m is not None and lean_frame_rows(u_text, 'qStarBoards') == [(m.group(2), m.group(1))],
            'Q* of the chapter (colour swapped) is not qStarBoards')
    m = re.search(r'`(\w{3})/(\w{3});흑`, `(\w{3})/(\w{3});흑`\(각 2국면\): 둘은 서로 상하 사본이고, Q\*의 색교환이다'
                  r'\((\d+)국면\)', chapter)
    q_rows = lean_frame_rows(u_text, 'qStarBoards')
    require(m is not None and (img('H', m.group(1)), img('H', m.group(2))) == (m.group(3), m.group(4)) and
            images(*q_rows[0]) == images(m.group(1), m.group(2)) | images(m.group(3), m.group(4)) and
            len(images(*q_rows[0])) == int(m.group(5)), 'The two Q* placements of section 3')
    require({(b, g) for b, g in bold if (b, g) in images(*q_rows[0])} == {(m.group(1), m.group(2)),
                                                                        (m.group(3), m.group(4))},
            'The bold Q* placements are not Q*')

    # 4: BX1–BX6 against EBDefense.bxRows; the bounds; the second moves of BX1 and BX5.
    bx = lean_rows(eb_text, 'bxRows', 3)
    sec = section(chapter, '| | 흑 차례 | 흑 수 | 도착 | 상한 |', '\n\n')
    rows = re.findall(r'^\| BX(\d) \| `(\w{3})/(\w{3})` \| (\w+)→(\w+) \| `(\w{3})/(\w{3});회`[^|]*\| (\d+) \|$', sec, re.M)
    require([int(r[0]) for r in rows] == list(range(1, 7)), 'The BX table does not have six rows')
    for k, b, g, s1, d1, ab, ag, _ in rows:
        require(moved(b, s1, d1) == ab and ag == g, 'BX row does not fit: BX' + k)
    require([(b, g, ab) for _, b, g, _, _, ab, _, _ in rows] == bx[:6], 'The chapter and EBDefense.bxRows differ')
    require([(b, g, s1 + '→' + d1, ab) for _, b, g, s1, d1, ab, _, _ in rows] == BX_ROWS,
            'The BX table and the fixture rows differ')
    bounds = [int(r[7]) for r in rows]
    check = re.fullmatch(r'\(bxWins\.all \(fun x => Rules\.liveBoard x && winIn \.first bxMoves (\d+) x\) && '
                         r'bx7Boards\.all \(fun x => Rules\.liveBoard x && winIn \.second \[\] (\d+) x\) && '
                         r'bxSeven\.all \(fun x => bxWins\.contains x && winIn \.first bxMoves (\d+) x\)\) = true',
                         kernel['bx_within_check'])
    require(check is not None, 'bx_within_check changed shape')
    nine, two, seven = (int(x) for x in check.groups())
    require(set(bounds) == {seven, nine} and
            [(b, g) for (_, b, g, *_), n in zip(rows, bounds) if n == seven] == lean_frame_rows(u_text, 'bxSeven'),
            'The BX bounds of the chapter are not the Lean checks (9 for all, 7 for bxSeven)')
    require((bound_of(u_text, 'bx_nine'), bound_of(u_text, 'bx_seven'), bound_of(u_text, 'bx7_two')) ==
            (nine, seven, two), 'bx_nine, bx_seven, bx7_two do not state the budgets of bx_within_check')
    m = re.search(r'\*\*보조정리 \(B의 상한\)\.\*\* B의 W는 (\d+) ply, L\(BX7\)은 (\d+) ply', chapter)
    require(m is not None and (int(m.group(1)), int(m.group(2))) == (nine, two) ==
            (bound_of(u_text, 'winB_nine'), bound_of(u_text, 'lossB_two')), 'Lemma (B) bounds')
    m = re.search(r'BX1의 중간 국면 `(\w{3})/(\w{3});회`', chapter)
    n = re.search(r'^\| (\w+)→(\w+) \| (\w+)→(\w+) → `(\w{3})/(\w{3});회` Q\(q (\d+)\) \| (\d+) \|$', chapter, re.M)
    require(m is not None and n is not None and m.group(1) == bx[0][2] and m.group(2) == rows[0][2] and
            (m.group(1), moved(m.group(2), n.group(1), n.group(2)), moved(m.group(1), n.group(3), n.group(4))) ==
            bx[6] and (n.group(5), n.group(6)) == (bx[6][2], bx[6][1]), 'The second move of BX1 differs from bxRows')
    m = re.search(r'BX5의 중간 국면 `(\w{3})/(\w{3});회`도 같다\..*?(\w+)→(\w+) 뒤 (\w+)→(\w+) → `(\w{3})/(\w{3});회`',
                  chapter)
    require(m is not None and m.group(1) == bx[4][2] and m.group(2) == rows[4][2] and
            (m.group(1), moved(m.group(2), m.group(3), m.group(4)), moved(m.group(1), m.group(5), m.group(6))) ==
            bx[7] and (m.group(7), m.group(8)) == (bx[7][2], bx[7][1]), 'The second move of BX5 differs from bxRows')

    # 5.1: SD1–SD6 against SDefense.sdRows, sdQ and hlRows; the bounds; H_W.
    sec = section(chapter, '| ID | 출발 | 회색의 답 | 흑 차례의 Q | 그 Q의 부류와 q | 회색의 상한 |', '\n\n')
    found, start, starts, kinds, qs = [], None, [], [], []
    for k, b0, g0, s1, d1, ab, ag, kind, rest, q, up in re.findall(
            r'^\| SD(\d) \| (?:`(\w{3})/(\w{3})`|〃) \| (\w+)→(\w+) \| `(\w{3})/(\w{3});흑` \| (S|N)\b(.*)q (?:≤ )?(\d+) '
            r'\| (\d+) \|$', sec, re.M):
        if b0:
            start = (b0, g0)
            starts.append(start)
        require(start is not None and moved(start[1], s1, d1) == ag and int(up) == int(q) + 1,
                'SD row does not fit: SD' + k)
        copy = re.search(r'`(\w{3})/(\w{3})`를 (좌우|상하|반바퀴)로', rest)
        if copy:
            f = {'좌우': 'L', '상하': 'H', '반바퀴': 'R'}[copy.group(3)]
            require((img(f, copy.group(1)), img(f, copy.group(2))) == (ab, ag), 'SD copy does not fit: SD' + k)
        found.append((ab, start[1], ag))
        kinds.append(kind)
        qs.append(int(q))
    require(len(found) == 6 and found == lean_rows(s_text, 'sdRows', 3), 'The chapter and SDefense.sdRows differ')
    require(qs == [int(x) for x in re.findall(r'\d+', definition(u_text, 'def sdQ '))], 'The chapter q and sdQ differ')
    require(kinds == SD_KINDS, 'The SD classes and the fixture rows differ')
    require(starts == lean_rows(s_text, 'hlRows', 2), 'The SD starts are not SDefense.hlRows')
    m = re.search(r'\*\*보조정리 \(H_L, H_W의 상한\)\.\*\* H_L은 (\d+) ply, 그 가운데 `(\w{3})/(\w{3});흑`은 (\d+) ply 안에 '
                  r'진다\. H_W는 (\d+) ply', chapter)
    hl = re.fullmatch(r'\(hlBoards\.all \(fun x => Rules\.liveBoard x && winIn \.second sdGray (\d+) x\) && '
                      r'\(boardsIn Frame4\.all \[\(\[(\w),(\w),(\w)\], \[(\w),(\w),(\w)\]\)\] \.first\)\.all \(fun x => '
                      r'hlBoards\.contains x && winIn \.second sdGray (\d+) x\)\) = true', kernel['hl_within_check'])
    hw = re.fullmatch(r'hwBoards\.all \(fun x => Rules\.liveBoard x && winIn \.first hwTable (\d+) x\) = true',
                      kernel['hw_within_check'])
    require(m is not None and hl is not None and hw is not None and
            (int(m.group(1)), m.group(2), m.group(3), int(m.group(4)), int(m.group(5))) ==
            (int(hl.group(1)), ''.join(hl.groups()[1:4]), ''.join(hl.groups()[4:7]), int(hl.group(8)),
             int(hw.group(1))) and (m.group(2), m.group(3)) == starts[0], 'The H_L and H_W bounds differ')
    require((bound_of(u_text, 'hl_ten'), bound_of(u_text, 'hl_eight'), bound_of(u_text, 'hw_nine')) ==
            (int(hl.group(1)), int(hl.group(8)), int(hw.group(1))), 'hl_ten, hl_eight, hw_nine do not state the budgets')
    m = re.search(r'H_W `(\w{3})/(\w{3});흑`에서 흑은 (\w+)→(\w+)를 둔다\. 도착 `(\w{3})/(\w{3});회`는 '
                  r'`(\w{3})/(\w{3});흑`을 색교환하고 좌우로 옮긴 것이다', chapter)
    require(m is not None and (img('L', m.group(7)), img('L', m.group(8))) == (m.group(6), m.group(5)) and
            (m.group(7), m.group(8)) == starts[0], 'The arrival of H_W is not aeh/cfj with the colours swapped, left-right')
    n = re.search(r'def hwMoves : List \(Board × Board\) := blackIn Frame4\.all \[\(\[(\w),(\w),(\w)\], \[(\w),(\w),(\w)\], '
                  r'\[(\w),(\w),(\w)\]\)\]', s_text)
    require(m is not None and n is not None and moved(m.group(1), m.group(3), m.group(4)) == m.group(5) and
            m.group(6) == m.group(2) and (m.group(1), m.group(2), m.group(5)) ==
            (''.join(n.groups()[0:3]), ''.join(n.groups()[3:6]), ''.join(n.groups()[6:9])), 'H_W i→h differs')

    # 5.2: X* and QP1, QP2 against xStarBoards and qpRows; budgetS.
    m = re.search(r'\*\*X\\\*\.\*\* `(\w{3})/(\w{3});흑`과 그 사본이다', chapter)
    xs = lean_frame_rows(u_text, 'xStarBoards')
    require(m is not None and xs == [m.groups()], 'X* of the chapter is not xStarBoards')
    qstar = re.search(r'\*\*Q\\\*\.\*\* `(\w{3})/(\w{3});회`', chapter).groups()
    sec = section(chapter, '| ID | 직전 | Q*까지의 수 | 직전에서 흑의 근거 |', '\n\n')
    rows = re.findall(r'^\| QP(\d) \| `(\w{3})/(\w{3});흑` \| (\w+)→(\w+) \| (.+) \|$', sec, re.M)
    require([(moved(b, s1, d1), g) for _, b, g, s1, d1, _ in rows] == [qstar, qstar], 'QP row does not reach Q*')
    require([((b, g, 'first'), (qstar[0], qstar[1], 'second')) for _, b, g, _, _, _ in rows] ==
            lean_pairs(u_text, 'qpRows'), 'The chapter and qpRows differ')
    require(rows[0][5].startswith('W0 ') and 'X*(`' + '/'.join(xs[0]) + ';흑`)의 좌우 사본' in rows[1][5] and
            (img('L', xs[0][0]), img('L', xs[0][1])) == rows[1][1:3] and
            '(pairsIn (qpRows.take 1)).all (fun m => RMemory.immediate m.1)' in kernel['qp_check'] and
            '(pairsIn (qpRows.drop 1)).all (fun m => xStarBoards.contains m.1)' in kernel['qp_check'],
            'QP1 is W0 and QP2 is the left-right copy of X*')
    m = re.search(r'\*\*보조정리 W9\.\*\* .*?X\* 밖에서는 (\d+) ply, X\*에서는 (\d+) ply', chapter)
    require(m is not None and budget(u_text, 'budgetS') == ('xStarBoards', int(m.group(2)), int(m.group(1))),
            'Lemma W9 and budgetS differ')

    # 6: T1, T2 and NX1–NX4 against tBoards and nxRows; budgetN.
    m = re.search(r'\*\*T1, T2\.\*\* `(\w{3})/(\w{3});흑`, `(\w{3})/(\w{3});흑`과 그 사본이다', chapter)
    ts = lean_frame_rows(u_text, 'tBoards')
    require(m is not None and ts == [m.groups()[0:2], m.groups()[2:4]], 'T1, T2 of the chapter are not tBoards')
    sec = section(chapter, '| ID | N 직전 | X*까지의 수 | 도착 |', '\n\n')
    rows, arr = [], None
    for k, b, g, s1, d1, ab, ag in re.findall(
            r'^\| NX(\d) \| `(\w{3})/(\w{3});회` \| (\w+)→(\w+) \| (?:`(\w{3})/(\w{3});흑`|〃) \|$', sec, re.M):
        if ab:
            arr = (ab, ag)
        require(arr is not None and arr == (b, moved(g, s1, d1)) and arr == xs[0], 'NX row does not fit: NX' + k)
        rows.append(((b, g, 'second'), (arr[0], arr[1], 'first')))
    require(rows == lean_pairs(u_text, 'nxRows'), 'The chapter and nxRows differ')
    m = re.search(r'상하로 NX(\d)과 NX(\d), NX(\d)와 NX(\d)가 같다\. 색교환하면 NX(\d)은 `(\w{3})/(\w{3});흑`\(T1\), '
                  r'NX(\d)는 `(\w{3})/(\w{3});흑`\(T2\)이다', chapter)
    require(m is not None, 'The NX copies are missing')
    g = m.groups()
    nx = [r[0][:2] for r in rows]
    for i, j in ((g[0], g[1]), (g[2], g[3])):
        b, gr = nx[int(i) - 1]
        require((img('H', b), img('H', gr)) == nx[int(j) - 1], 'NX' + i + ' and NX' + j + ' are not up-down copies')
    require([nx[int(g[4]) - 1][::-1], nx[int(g[7]) - 1][::-1]] == [g[5:7], g[8:10]] == ts, 'NX1, NX2 are not T1, T2')
    m = re.search(r'\*\*보조정리 \(N의 상한\)\.\*\* N의 W는 (\d+) ply 안에 끝난다\. N의 L은 T1·T2 밖에서 (\d+), T1·T2에서 '
                  r'(\d+) ply', chapter)
    require(m is not None and int(m.group(1)) == bound_of(u_text, 'winN_eleven') and
            budget(u_text, 'budgetN') == ('tBoards', int(m.group(3)), int(m.group(2))), 'Lemma (N) and budgetN differ')

    # 7.1: EB1–EB3 against ebRows and bypassRows; QE1–QE3 against qeRows.
    sec = section(chapter, '| ID | E 직전 | 긴 N으로의 수 | 긴 N 도착 | 대신 두는 수 | Q 도착 |', '\n\n')
    eb, by, qe_arr = [], [], []
    for k, b, g, s1, d1, tb, tg, s2, d2, qb, qg in re.findall(
            r'^\| EB(\d) \| `(\w{3})/(\w{3});회` \| (\w+)→(\w+) \| `(\w{3})/(\w{3});흑` \| (\w+)→(\w+) \| '
            r'`(\w{3})/(\w{3});흑` \|$', sec, re.M):
        require(tb == b == qb and moved(g, s1, d1) == tg and moved(g, s2, d2) == qg and (tb, tg) in
                set().union(*(images(*t) for t in ts)), 'EB row does not fit: EB' + k)
        eb.append(((b, g, 'second'), (tb, tg, 'first')))
        by.append(((b, g, 'second'), (qb, qg, 'first')))
        qe_arr.append((qb, qg))
    require(len(eb) == 3 and eb == lean_pairs(u_text, 'ebRows'), 'The chapter and ebRows differ')
    require(by == lean_pairs(u_text, 'bypassRows'), 'The chapter and bypassRows differ')
    sec = section(chapter, '| ID | 국면 | 흑의 수 → 회색의 증거 |', '\n\n')
    qe = []
    for k, b, g, moves in re.findall(r'^\| QE(\d) \| `(\w{3})/(\w{3});흑` \| (.+) \|$', sec, re.M):
        ms = [(moved(b, s1, d1), ev == 'E') for s1, d1, ev in re.findall(r'(\w+)→(\w+): ([EC]) ', moves + ' ')]
        require(len(ms) == len(moves.split('. ')), 'QE row has an unread move: QE' + k)
        qe.append((b, g, ms))
    body = norm(u_text[u_text.index('def qeRows'):u_text.index('def qeOk')])
    lean_qe = [(''.join(r[0:3]), ''.join(r[3:6]),
                [(''.join(x[0:3]), x[3] == 'true') for x in re.findall(r'\(\[(\w),(\w),(\w)\], (true|false)\)', r[6])])
               for r in re.findall(r'\(\[(\w),(\w),(\w)\], \[(\w),(\w),(\w)\], \[(.*?)\]\)', body)]
    require(qe == lean_qe, 'The chapter and qeRows differ')
    require([(b, g) for b, g, _ in qe] == qe_arr, 'The QE boards are not the bypass arrivals')
    m = re.search(r'(\d+) \+ (\d+) \+ (\d+) = (\d+)수다', chapter)
    require(m is not None and [int(x) for x in m.groups()] == [len(r[2]) for r in qe] + [sum(len(r[2]) for r in qe)],
            'The QE move counts')
    m = re.search(r'\*\*보조정리 \(E의 W\)\.\*\* E의 W는 (\d+) ply', chapter)
    n = re.search(r'\*\*보조정리 \(E의 L\)\.\*\* E의 L\(K_E\)은 (\d+) ply', chapter)
    require(m is not None and n is not None and (int(m.group(1)), int(n.group(1))) ==
            (bound_of(u_text, 'winE_eleven'), bound_of(u_text, 'ke_twelve')), 'Lemmas (E) bounds')

    # 8: the class table against the statements of the class theorems; Theorem DB-G.
    sec = section(chapter, '| 부류 | W | L |', '\n\n')
    table = {k: (w, l) for k, w, l in re.findall(r'^\| (A|B|S|N|E) \| (.+?) \| (.+?) \|$', sec, re.M)}
    require(list(table) == list('ABSNE'), 'The class table rows')
    sets = {'budgetS': ('X\\*', 'xStarBoards'), 'budgetN': ('T1·T2', 'tBoards')}

    def lean_bound(name):
        text = sh_text if name.startswith('StrongHuman.') else u_text
        return bound_of(text, name.split('.')[-1])
    for k, names in CLASS_THEOREMS.items():
        for cell, name in zip(table[k], names):
            b = lean_bound(name)
            if isinstance(b, int):
                require(cell == str(b), 'Class ' + k + ': the chapter says ' + cell + ', ' + name + ' gives ' + str(b))
            else:
                mark, lean_set = sets[b]
                m = re.fullmatch(r'(\d+) \(' + mark + r' 밖 (\d+)\)', cell)
                require(m is not None and budget(u_text, b) == (lean_set, int(m.group(1)), int(m.group(2))),
                        'Class ' + k + ': the chapter says ' + cell + ', ' + name + ' gives ' + str(budget(u_text, b)))
    m = re.search(r'\*\*정리 DB-G\.\*\* 구조적 W에서 둘 차례인 쪽은 (\d+) ply 안에, 구조적 L에서 상대는 (\d+) ply', chapter)
    top = [max(int(re.match(r'\d+', table[k][i]).group()) for k in table) for i in (0, 1)]
    require(m is not None and [int(m.group(1)), int(m.group(2))] == top ==
            [bound_of(u_text, 'W_win_eleven'), bound_of(u_text, 'L_win_twelve')], 'Theorem DB-G bounds')

    # 9: the three roots against LowerHuman.h01–h03; the third is a copy of a K_E row.
    m = re.search(r'세 뿌리 `(\w{3})/(\w{3});흑`\(T1\), `(\w{3})/(\w{3});흑`\(T2\), `(\w{3})/(\w{3});흑`에서', chapter)
    n = re.search(r'`(\w{3})/(\w{3});흑`은 K_E다\(`(\w{3})/(\w{3});흑`의 사본\)', chapter)
    roots = [(''.join(g[1:4]), ''.join(g[4:7])) for g in sorted(re.findall(
        r'def h0([123]) : Pos := mk \[(\w),(\w),(\w)\] \[(\w),(\w),(\w)\] \.first', lh_text))]
    require(m is not None and n is not None and [m.groups()[0:2], m.groups()[2:4], m.groups()[4:6]] == roots and
            roots[0:2] == ts and n.groups()[0:2] == roots[2] and roots[2] in images(*n.groups()[2:4]) and
            n.groups()[2:4] in lean_rows(eb_text, 'keRows', 2), 'The three roots differ from LowerHuman')

    ke_boards = set().union(*(images(b, g) for b, g in lean_rows(eb_text, 'keRows', 2)))
    m = re.search(r'7\.2절의 증명은 K_E (\d+)국면 모두에 12를 준다', chapter)
    require(m is not None and int(m.group(1)) == 2 * len(ke_boards), 'The number of K_E boards (both colours)')
    m = re.search(r'측정 스크립트의 상한이 12인 L은 (\d+)국면\(T1, T2와 `(\w{3})/(\w{3})`의 사본\)', chapter)
    require(m is not None and int(m.group(1)) == 2 * (len(set().union(*(images(*t) for t in ts))) +
                                                      len(images(m.group(2), m.group(3)))) and
            roots[2] in images(m.group(2), m.group(3)), 'The 24 boards of section 11')
    # 12.1: the imports; 12.2: the kernel table, its q lists and its board counts; 12.3: the row counts;
    # tables_facts.
    m = re.search(r'import는 `([\w.]+)`과 `([\w.]+)` 둘이다', chapter)
    require(m is not None and list(m.groups()) == IMPORTS[U_MODULE], 'The imports named in section 12')
    sec = section(chapter, '| 정리 | 커널의 계산 | 결론 |', '\n\n')
    names = re.findall(r'^\| `(\w+)`(?: … `(\w+)`)? \|', sec, re.M)
    require([n for n, _ in names][:-1] == list(U_CHECKS) and names[-1] == ('k_abc', 'k_hij'),
            'The kernel table of section 12.2 is not the module checks')
    m = re.search(r'^\| `small_q_check` \| .*?q가 ([\d, ]+) 이하', sec, re.M)
    require(m is not None and [int(x) for x in m.group(1).split(', ')] == [r[3] for r in small], 'small_q_check q')
    m = re.search(r'^\| `sd_q_check` \| .*?q가 ([\d, ]+) 이하', sec, re.M)
    require(m is not None and [int(x) for x in m.group(1).split(', ')] == qs, 'sd_q_check q')
    for row, source, name in (('bx_within_check', eb_text, 'bxRows'), ('hl_within_check', s_text, 'hlRows')):
        m = re.search(r'^\| `' + row + r'` \| [^|]*?의 네 틀 사본\((\d+)개, 서로 다른 국면 (\d+)개\)', sec, re.M)
        starts_ = [r[:2] for r in lean_rows(source, name, 3 if name == 'bxRows' else 2)][:6]
        require(m is not None and (int(m.group(1)), int(m.group(2))) ==
                (4 * len(starts_), len(set().union(*(images(b, g) for b, g in starts_)))),
                'The board counts of ' + row + ' in section 12.2')
    lean_counts = {
        'smallQ': [len(small)], 'slowShapes': [len(lean_shapes)], 'qStarBoards': [len(q_rows)],
        'bxSeven': [len(lean_frame_rows(u_text, 'bxSeven'))], 'sdQ': [len(qs)],
        'hwTable': [len(lean_rows(s_text, 'hwMoves', 3)), len(lean_rows(s_text, 'sdRows', 3))],
        'xStarBoards, qpRows': [len(xs), len(lean_pairs(u_text, 'qpRows'))],
        'tBoards, nxRows': [len(ts), len(lean_pairs(u_text, 'nxRows'))],
        'ebRows, bypassRows': [len(lean_pairs(u_text, 'ebRows')), len(lean_pairs(u_text, 'bypassRows'))],
        'qeRows': [len(lean_qe), sum(len(r[2]) for r in lean_qe)]}
    require('hwMoves ++ sdGray.map' in definition(u_text, 'def hwTable '), 'hwTable is not hwMoves and sdGray')
    sec = section(chapter, '| Lean | 행 | 장의 자리 |', '\n\n')
    rows = {', '.join(re.findall(r'`(\w+)`', a)): [int(x) for x in re.findall(r'\d+', b)]
            for a, b in re.findall(r'^\| ((?:`\w+`(?:, )?)+) \| ([^|]+) \|', sec, re.M)}
    require(rows == lean_counts, 'The row counts of section 12.3 differ: ' + str(rows))
    facts = dict(re.findall(r'([\w ()]+?)\.length == (\d+)', kernel['tables_facts'].replace('(pairsIn nxRows)', 'nx')))
    facts = {k.strip('( '): int(v) for k, v in facts.items()}
    require(facts == {'qStarBoards': 4 * len(q_rows), 'xStarBoards': 4 * len(xs), 'tBoards': 4 * len(ts),
                      'ebBoards': 4 * len(eb), 'bypassMoves': 4 * len(by), 'qpBoards': 4 * len(lean_pairs(u_text, 'qpRows')),
                      'nx': 4 * len(rows and lean_pairs(u_text, 'nxRows')), 'hwTable': 4 * sum(lean_counts['hwTable']),
                      'bxSeven': 4 * len(lean_frame_rows(u_text, 'bxSeven'))} and
            kernel['tables_facts'].endswith('(qeRows.map fun r => r.2.2.length) == [' +
                                            ', '.join(str(len(r[2])) for r in lean_qe) + ']) = true'),
            'tables_facts is not four frames of the rows: ' + str(facts))


KOREAN = {'한': 1, '두': 2, '세': 3, '셋': 3, '네': 4, '넷': 4, '다섯': 5, '여섯': 6, '일곱': 7, '여덟': 8, '아홉': 9, '열': 10}
# 0: the cost of both centres by the third marble (3 on an end cell, 5 on b or i, 7 on d or g).
THIRD_COST = {**{c: 3 for c in 'achj'}, **{c: 5 for c in 'bi'}, **{c: 7 for c in 'dg'}}


def free_move(own, other, src, dst):
    """Cells of `own` after the label src→dst when nothing is pushed: every destination is empty."""
    require(set(src) <= set(own) and len(src) == len(dst) and not set(dst) & set(other) and
            not set(dst) & (set(own) - set(src)), 'Label does not fit: ' + own + '/' + other + ' ' + src + '→' + dst)
    return ''.join(sorted((set(own) - set(src)) | set(dst)))


def users_of(text):
    """For each theorem and definition of the module, the other declarations that mention it."""
    head = r'(?:set_option \S+ \S+ in\n+)?(?:omit [^\n]+ in\n+)?(?:theorem|def) '
    decls = {}
    for part in re.split(r'\n(?=' + head + ')', text):
        m = re.match(head + r'(\S+)', part)
        if m:
            decls[m.group(1)] = part
    return {n: {u for u, body in decls.items() if u != n and re.search(r'(?<![\w.])' + re.escape(n) + r'(?!\w)', body)}
            for n in decls}


def push_table(s_chapter):
    """The ejections of S chapter 0, as (the pushing pair, the ejected cell)."""
    sec = section(s_chapter, '| 밀려나는 칸 | 미는 쌍 | | 밀려나는 칸 | 미는 쌍 |', '\n\n')
    table = set()
    for cell, pairs in re.findall(r'\| ([a-j]) \| ((?:[a-j]{2}(?:, )?)+) ', sec):
        table |= {(''.join(sorted(pair)), cell) for pair in pairs.split(', ')}
    require(len(table) == 14 and {c for _, c in table} == set('abcdghij'), 'The ejection table of S chapter 0')
    return table


def consistency_checks(chapter, u_text):
    """The numbers the chapter repeats outside its tables, the labels of its prose tables, and what section 12
    says about the kernel table, against the module. Every number is read from the chapter on one side and from
    the module's statements, definitions or kernel expressions on the other."""
    eb_text = bare_source('formal/Abalone/EBDefense.lean')
    s_text = bare_source('formal/Abalone/SDefense.lean')
    sh_text = bare_source('formal/Abalone/StrongHuman.lean')
    s_chapter = (ROOT / S_CHAPTER).read_text(encoding='utf-8')
    kernel = kernel_checks(u_text)

    push = push_table(s_chapter)

    def pushes(pair, cell):
        return (''.join(sorted(pair)), cell) in push

    def bound(name):
        return bound_of(u_text, name)

    def ints(m):
        return [int(x) for x in m.groups()] if m else None
    bs, bn = budget(u_text, 'budgetS'), budget(u_text, 'budgetN')
    loss_a = bound_of(sh_text, 'lossA_sound')
    m = re.search(r'quietIn (\d+) x && !quietIn (\d+) x', kernel['qstar_check'])
    require(m is not None and int(m.group(1)) == int(m.group(2)) + 1, 'qstar_check changed shape')
    qstar_q = int(m.group(1))
    m = re.search(r'closeIn \.first (\d+) x && !closeIn \.first (\d+) x', definition(u_text, 'def slowOk '))
    require(m is not None and int(m.group(1)) == int(m.group(2)) + 2 == max(THIRD_COST.values()) + 2,
            'slowOk does not read b = 9 as closeIn 9 and not closeIn 7')
    slow_b = int(m.group(1))
    small = {(''.join(g[0:3]), ''.join(g[3:6]), g[6]): int(g[7]) for g in re.findall(
        r'\(' + BOARD + r', (\d+)\)', norm(u_text[u_text.index('def smallQ'):u_text.index('def slowShapes')]))}
    k_bx = [int(x) for x in re.findall(r'winIn \.first bxMoves (\d+) x', kernel['bx_within_check'])]
    k_bx7 = [int(x) for x in re.findall(r'winIn \.second \[\] (\d+) x', kernel['bx_within_check'])]
    k_hl = [int(x) for x in re.findall(r'winIn \.second sdGray (\d+) x', kernel['hl_within_check'])]
    k_hw = [int(x) for x in re.findall(r'winIn \.first hwTable (\d+) x', kernel['hw_within_check'])]
    k_eb = [int(x) for x in re.findall(r'winIn \.second bypassMoves (\d+) x', kernel['eb_check'])]
    require((len(k_bx), len(k_bx7), len(k_hl), len(k_hw), len(k_eb)) == (2, 1, 2, 1, 1), 'A table check changed shape')
    require((bound('bx_nine'), bound('bx_seven'), bound('bx7_two'), bound('hl_ten'), bound('hl_eight'),
             bound('hw_nine'), bound('eb_eleven')) == (k_bx[0], k_bx[1], k_bx7[0], k_hl[0], k_hl[1], k_hw[0], k_eb[0]),
            'A theorem does not state the budget of its table check')

    # 0: the table of results.
    sec = section(chapter, '| 이름 | 내용 | 절 |', '\n\n')
    told = {name: [int(x) for x in re.findall(r'\d+', cell.replace('T1·T2', ''))]
            for name, cell in re.findall(r'^\| ([^|]+?) \| ([^|]+?) \| \d+ \|$', sec, re.M)}
    m = re.fullmatch(r': AllWinsWithin (\d+) ∧ ∀ n, AllWinsWithin n → (\d+) ≤ n', statement(u_text, 'maximum_twelve') or '')
    require(m is not None, 'maximum_twelve changed shape')
    expect = {
        '보조정리 (느린 C1)': [slow_b],
        '보조정리 Q8': [bound('q8'), qstar_q],
        '보조정리 (B의 상한)': [bound('winB_nine'), bound('lossB_two')],
        '보조정리 (S의 상한)': [bound('hl_ten'), bound('hw_nine'), bs[2], bs[1], bound('lossS_ten')],
        '보조정리 (N의 상한)': [bound('winN_eleven'), bn[2], bn[1]],
        '보조정리 (E의 상한)': [bound('winE_eleven'), bound('ke_twelve')],
        '정리 DB-G': [bound('W_win_eleven'), bound('L_win_twelve')],
        '정리 (최대 12)': ints(m),
    }
    require(told == expect, 'The table of section 0 differs from the module: ' + str(told))

    # 1.2: the copy of SQ1, and the remark on bce/aij.
    sec = section(chapter, '| 국면 | 어디에 | 이기는 쪽의 답과 b | q |', '\n\n')
    m = re.search(r'^\| SQ1 `(\w{3})/(\w{3});회` ', sec, re.M)
    n = re.search(r'^\| SQ1의 (좌우|상하|반바퀴) 사본 `(\w{3})/(\w{3});회` ', sec, re.M)
    frame = {'좌우': 'L', '상하': 'H', '반바퀴': 'R'}
    require(m is not None and n is not None and
            (img(frame[n.group(1)], m.group(1)), img(frame[n.group(1)], m.group(2))) == (n.group(2), n.group(3)),
            'The copy of SQ1 in section 1.2 is not the frame it names')
    rows = re.findall(r'^\| [^`|]*`(\w{3})/(\w{3});(흑|회)`[^|]*\|[^|]*\| ([^|]+?) \| (\d+) \|$', sec, re.M)
    require(len(rows) == len(small), 'The rows of section 1.2')
    last = None
    for b, g, t, answer, q in rows:
        winner = b if t == '회' else g
        answer = last if answer == '같음' else answer
        require(answer is not None, 'A row of section 1.2 refers to no row')
        last = answer
        costs = [int(v) for v in re.findall(r'\d+', re.sub(r'W[01]', '', answer))] or [1]
        for u, v, w in re.findall(r'(\w)(\w)⇒(\w)', answer):
            require({u, v} <= set(winner) and pushes(u + v, w), 'Section 1.2: ' + u + v + '⇒' + w + ' at ' + b + '/' + g)
        for s1, d1 in re.findall(r'W1 (\w+)→(\w+)', answer):
            after = moved(winner, s1, d1)
            require(set('ef') <= set(after) and len(after) == 3 and
                    THIRD_COST[(set(after) - set('ef')).pop()] + 2 in costs,
                    'Section 1.2: W1 ' + s1 + '→' + d1 + ' at ' + b + '/' + g)
        require(('W0' in answer or 'W1' in answer) and int(q) == 1 + max(costs), 'Section 1.2: the q of ' + b + '/' + g)
    m = re.search(r'`(\w{3})/(\w{3});회`의 (\d+)만 1\.1절의 q보다 크다\. (\w)→(\w) 뒤 가장 싼 W1은 (\w)→(\w)\(흑 (\w), (\w), (\w), '
                  r'셋째 (\w), (\d+)\)이고, 그것으로 세면 (\d+)이다', chapter)
    require(m is not None, 'The remark on bce/aij is missing')
    g = m.groups()
    gray = free_move(g[1], g[0], g[3], g[4])
    black = free_move(g[0], gray, g[5], g[6])
    require(small.get((g[0], g[1], 'second')) == int(g[2]) and black == ''.join(sorted(g[7:10])) and
            set(black) - set('ef') == {g[10]} and int(g[11]) == THIRD_COST[g[10]] + 2 and
            int(g[12]) == int(g[11]) + 1 < int(g[2]) and (g[0], g[1], int(g[12])) == BCE_Q,
            'The remark on bce/aij does not fit')

    # 2: the remark on adf.
    sec = section(chapter, '- `adf`에는 더 싼 W1 후보가', '보조정리에는 필요조건만 쓴다')
    m = re.match(r'- `(\w{3})`에는 더 싼 W1 후보가 (\S+) 있다', sec)
    found = re.findall(r'(\w+)→(\w+)\(X (\w), (\w), (\w), 셋째 (\w), 비용 (\d+)\)', sec)
    require(m is not None and len(found) == KOREAN.get(m.group(2)) and len(set(found)) == len(found),
            'The candidates of the adf remark')
    for s1, d1, x, y, z, third, cost in found:
        after = moved(m.group(1), s1, d1)
        require(after == ''.join(sorted(x + y + z)) and set(after) - set('ef') == {third} and
                int(cost) == THIRD_COST[third] + 2 < slow_b, 'A candidate of the adf remark does not fit: ' + s1 + '→' + d1)
    n = re.search(r'실제로 b = (\d+)인 것은 상대가 (\w), (\w), (\w)를 가질 때뿐이다', sec)
    require(n is not None and int(n.group(1)) == slow_b and ''.join(n.groups()[1:]) == ADF_SLOW,
            'The cells of the adf remark and the fixture differ')

    # 3: Lemma Q8, and the three boards that show H_L is not Q.
    m = re.search(r'\*\*보조정리 Q8\.\*\* S의 Q는 Q\\?\* 밖에서 q ≤ (\d+)이다\. Q\\?\*는 q = (\d+)이다', chapter)
    require(ints(m) == [bound('q8'), qstar_q], 'Lemma Q8 numbers')
    sec = section(s_chapter, '| ID | 출발 | 흑의 수(전체) | 남는 수 | 회색의 답 | 도착(흑 차례의 Q) | 사본 |', '\n\n')
    left, start, old_sq = [], None, {}
    for k, b0, g0, mv, copy in re.findall(r'^\| SD(\d) \| (?:`(\w{3})/(\w{3});흑`|〃) \| [^|]*\| (\w+→\w+) \|.*\| ([^|]*) \|$',
                                           sec, re.M):
        if b0:
            start = (b0, g0)
        left.append(start + (mv,))
        old_sq[k] = set(re.findall(r'SQ\d', copy))
    require(len(left) == 6 and start is not None, 'The SD table of S chapter 4')
    outs = re.findall(r'^   - `(\w{3})/(\w{3});흑`의 (\w+)→(\w+) 뒤 `(\w{3})/(\w{3});회`: ', chapter, re.M)
    require(len(outs) == 3 and [(b, g) for b, g, *_ in outs] == lean_rows(s_text, 'hlRows', 2), 'The three H_L boards')
    for b, g, s1, d1, ab, ag in outs:
        require(free_move(b, g, s1, d1) == ab and ag == g and (b, g, s1 + '→' + d1) in left,
                'A move out of H_L is not a remaining move of S chapter 4: ' + b + '/' + g)
    require([(b, g, s1 + '→' + d1, ab) for b, g, s1, d1, ab, _ in outs] == HL_OUT, 'The H_L moves and the fixture rows differ')

    # 4: the q of the BX arrivals, the middle board of BX1.
    sec = section(chapter, '| | 흑 차례 | 흑 수 | 도착 | 상한 |', '\n\n')
    rows = re.findall(r'^\| BX(\d) \| [^|]*\| [^|]*\| `(\w{3})/(\w{3});회`([^|]*)\| (\d+) \|$', sec, re.M)
    require(len(rows) == 6, 'The BX table')
    for k, ab, ag, tail, up in rows:
        m = re.search(r'Q, q (\d+)', tail)
        if m:
            require(small.get((ab, ag, 'second')) == int(m.group(1)) and int(up) == int(m.group(1)) + 1,
                    'The q of the arrival of BX' + k)
        else:
            require('(아래)' in tail and k in '15' and int(up) == k_bx[0], 'BX' + k + ' has no q and no middle board')
    m = re.search(r'BX1의 중간 국면 `(\w{3})/(\w{3});회`에서 회색의 (\S+) 수와', chapter)
    sec = section(chapter, '| 회색의 수 | 흑의 답 | 흑의 상한 |', '\n\n')
    rows = re.findall(r'^\| ([^|]+?) \| ([^|]+?) \| (\d+) \|$', sec, re.M)
    require(m is not None and len(rows) == 3, 'The middle board of BX1')
    bl, gr, labels = m.group(1), m.group(2), []
    for moves, answer, up in rows:
        w0 = re.fullmatch(r'W0 (\w)(\w)⇒(\w)', answer)
        w1 = re.match(r'W1 (\w+)→(\w+)\. 도착 흑 (\w), (\w), (\w), 셋째 (\w)', answer)
        q = re.match(r'(\w+)→(\w+) → `(\w{3})/(\w{3});회` Q\(q (\d+)\)', answer)
        found = re.findall(r'(\w+)→(\w+)', moves)
        require(len(found) == len(moves.split(', ')), 'An unread Gray move of the BX1 middle board')
        for s1, d1 in found:
            after = free_move(gr, bl, s1, d1)
            labels.append((s1, d1))
            if w0:
                require({w0.group(1), w0.group(2)} <= set(bl) and w0.group(3) in after and int(up) == 1 and
                        pushes(w0.group(1) + w0.group(2), w0.group(3)),
                        'W0 after ' + s1 + '→' + d1)
            elif w1:
                arr = moved(bl, w1.group(1), w1.group(2))
                require(arr == ''.join(sorted(w1.group(3) + w1.group(4) + w1.group(5))) and
                        set(arr) - set('ef') == {w1.group(6)} and int(up) == THIRD_COST[w1.group(6)] + 2,
                        'W1 after ' + s1 + '→' + d1)
            else:
                require(q is not None and free_move(bl, after, q.group(1), q.group(2)) == q.group(3) and
                        after == q.group(4) and small.get((q.group(3), q.group(4), 'second')) == int(q.group(5)) and
                        int(up) == int(q.group(5)) + 1, 'The Q after ' + s1 + '→' + d1)
    require(len(set(labels)) == len(labels) == KOREAN.get(m.group(3)), 'The number of Gray moves of the BX1 middle board')
    m = re.search(r'그래서 BX1은 1 \+ 1 \+ (\d+) = (\d+)다', chapter)
    require(ints(m) == [max(int(r[2]) for r in rows), 2 + max(int(r[2]) for r in rows)] and int(m.group(2)) == k_bx[0],
            'The sum of BX1')

    # 5.1: the copies and SQ names of the SD rows, the sums.
    sec = section(chapter, '| ID | 출발 | 회색의 답 | 흑 차례의 Q | 그 Q의 부류와 q | 회색의 상한 |', '\n\n')
    rows = re.findall(r'^\| SD(\d) \| [^|]*\| [^|]*\| [^|]*\| ([^|]*)\| (\d+) \|$', sec, re.M)
    require(len(rows) == 6, 'The SD table')
    for k, rest, _ in rows:
        require(len(re.findall(r'`\w{3}/\w{3}`', rest)) == len(re.findall(r'`\w{3}/\w{3}`를 (?:좌우|상하|반바퀴)로', rest)),
                'SD' + k + ' names a board without the frame that carries it')
        require(set(re.findall(r'SQ\d', rest)) <= old_sq[k], 'SD' + k + ' names an SQ that S chapter 4 does not')
    ups = [int(r[2]) for r in rows]
    m = re.search(r'1 \+ max\((\d+), (\d+), (\d+), (\d+)\) = (\d+)이다', chapter)
    require(ints(m) == [1] + ups[:3] + [1 + max([1] + ups[:3])] and int(m.group(5)) == k_hl[1], 'The sum of aeh/cfj')
    m = re.search(r'W0, W1\(≤ (\d+)\), SD4–SD6\((\d+)\)이다\. 그래서 1 \+ (\d+) = (\d+)이다', chapter)
    require(ints(m) == [slow_b, max(ups[3:]), max(ups[3:] + [slow_b]), 1 + max(ups[3:] + [slow_b])] and
            int(m.group(4)) == k_hl[0], 'The sum of ace/fgj and afh/deg')
    m = re.search(r'회색은 (\d+) ply 안에 지므로, 흑은 (\d+) ply 안에 이긴다', chapter)
    require(ints(m) == [k_hl[1], k_hw[0]] and k_hw[0] == k_hl[1] + 1, 'The sum of H_W')

    # 5.2: the W0 of QP1. 5.3: the lemma.
    sec = section(chapter, '| ID | 직전 | Q*까지의 수 | 직전에서 흑의 근거 |', '\n\n')
    m = re.search(r'^\| QP1 \| `(\w{3})/(\w{3});흑` \| \w+→\w+ \| W0 (\w)(\w)⇒(\w)\. (\d+) ply \|$', sec, re.M)
    require(m is not None and {m.group(3), m.group(4)} <= set(m.group(1)) and m.group(5) in m.group(2) and
            pushes(m.group(3) + m.group(4), m.group(5)) and int(m.group(6)) == 1, 'The W0 of QP1')
    m = re.search(r'\*\*보조정리 \(S의 상한\)\.\*\* S의 W는 X\\?\* 밖에서 (\d+), X\\?\*에서 (\d+) ply 안에 끝난다\. S의 L은 (\d+) ply',
                  chapter)
    require(ints(m) == [bs[2], bs[1], bound('lossS_ten')], 'Lemma (S) numbers')

    # 7.1: the evidence of QE1–QE3. 7.2: the sum.
    sec = section(chapter, '| ID | 국면 | 흑의 수 → 회색의 증거 |', '\n\n')
    rows = re.findall(r'^\| QE(\d) \| `(\w{3})/(\w{3});흑` \| (.+) \|$', sec, re.M)
    require(len(rows) == 3, 'The QE table')
    for k, b, g, moves in rows:
        found = re.findall(r'(\w+)→(\w+): ([EC]) (\w+)(⇒|→)(\w+)', moves)
        require(len(found) == len(moves.split('. ')), 'QE' + k + ' has an unread evidence')
        for s1, d1, ev, x, arrow, y in found:
            after = free_move(b, g, s1, d1)
            if ev == 'E':
                require(arrow == '⇒' and len(x) == 2 and set(x) <= set(g) and y in after and pushes(x, y),
                        'QE' + k + ': the ejection after ' + s1 + '→' + d1)
            else:
                require(arrow == '→' and set('ef') <= set(free_move(g, after, x, y)),
                        'QE' + k + ': the capture after ' + s1 + '→' + d1)
    m = re.search(r'그 W는 각각 (\d+), (\d+), (\d+) ply 안에 끝난다\(.*?\)\. 그래서 (\d+) 이하다', chapter)
    wins = [bound('winA_seven'), bound('winN_eleven'), bound('winE_eleven')]
    require(ints(m) == wins + [1 + max(wins)] and int(m.group(4)) == bound('ke_twelve'), 'The sum of K_E')

    # 8: the order of the proof. 9: the 24 boards.
    m = re.search(r'순서는 ((?:[A-Z], )+[A-Z])의 W, E의 L이다', chapter)
    require(m is not None, 'The order of Theorem DB-G is missing')
    order = [CLASS_THEOREMS[k][0] for k in m.group(1).split(', ')] + [CLASS_THEOREMS['E'][1]]
    at = [u_text.index('theorem ' + name + ' ') for name in order]
    require(at == sorted(at) and len(order) == len(CLASS_THEOREMS) + 1, 'The order of Theorem DB-G is not the module order')
    m = re.search(r'사본, (\d+)국면만 12다', chapter)
    n = re.search(r'측정 스크립트의 상한이 12인 L은 (\d+)국면', chapter)
    require(m is not None and n is not None and m.group(1) == n.group(1), 'The 24 boards of sections 9 and 11 differ')

    # 12.1: the budgets. 12.2: the kernel table (budgets, who uses each check), the proof route.
    shape_rows = [(''.join(w.split(',')), ''.join(o.split(','))) for w, o in re.findall(
        r'\(\[(\w,\w,\w)\], \[((?:\w(?:,\w)*)?)\]\)', definition(u_text, 'def slowShapes '))]
    m = re.search(r'`(\w{3})`의 조건\(상대 (\w), (\w)\)', chapter)
    require(m is not None and [(w, o) for w, o in shape_rows if o] == [(m.group(1), m.group(2) + m.group(3))],
            'The condition of afg in section 12.3')
    sec12 = set(re.findall(r'`(?:\w+\.)*(\w+)(?: [^`]*)?`', chapter[chapter.index('## 12. Lean'):]))
    silent = sorted(n for n in set(U_DEFS) | (set(U_STATEMENTS) | set(U_CHECKS)) if n not in sec12)
    require(silent == sorted(U_SILENT), 'Section 12 does not name: ' + ', '.join(n for n in silent if n not in U_SILENT))
    m = re.search(r'`budgetS`\(X\\?\*에서 (\d+), 아니면 (\d+)\)', chapter)
    n = re.search(r'`budgetN`\(T1·T2에서 (\d+), 아니면 (\d+)\)', chapter)
    require(ints(m) == list(bs[1:]) and ints(n) == list(bn[1:]), 'The budgets named in section 12.1')
    sec = section(chapter, '| 정리 | 커널의 계산 | 결론 |', '\n\n')
    table = {a: (b, c) for a, b, c in re.findall(r'^\| `(\w+)`(?: … `\w+`)? \| (.+?) \| ([^|]+?) \|$', sec, re.M)}
    require(list(table) == list(U_CHECKS) + ['k_abc'], 'The kernel table of section 12.2')
    for name, nums in (('bx_within_check', [k_bx[0], k_bx7[0], k_bx[1]]), ('hl_within_check', k_hl),
                       ('hw_within_check', k_hw), ('eb_check', k_eb)):
        require([int(x) for x in re.findall(r'예산 (\d+)', table[name][0])] == nums, 'The budgets of ' + name + ' in section 12.2')
    for name in table:
        require(name in dict.fromkeys(['bx_within_check', 'hl_within_check', 'hw_within_check', 'eb_check']) or
                '예산' not in table[name][0], 'An unread budget in section 12.2: ' + name)
    m = re.search(r'q ≤ (\d+)이고 q ≤ (\d+)는 아님', table['qstar_check'][0])
    require(ints(m) == [qstar_q, qstar_q - 1], 'The q of Q* in section 12.2')
    uses = users_of(u_text)
    theorems = re.findall(r'^theorem (\S+)', u_text, re.M)
    require(set(theorems) | set(U_DEFS) == set(uses), 'users_of did not read every declaration')
    for name, (_, concl) in table.items():
        named = {x for x in re.findall(r'`(\w+)`', concl) if x in theorems}
        used = set().union(*(uses[k] for k in U_BLOCKS)) if name == 'k_abc' else uses[name]
        require(named == used, 'Section 12.2 names ' + str(sorted(named)) + ' for ' + name + ', the module uses it in ' +
                str(sorted(used)))
    idle = [x for x in U_CHECKS if not uses[x]]
    leaves = [x for x in theorems if x not in U_CHECKS and x not in U_BLOCKS and not uses[x] and x != 'maximum_twelve']
    m = re.search(r'나머지 (\S+)\(((?:`\w+`(?:, )?)+)\)은 장의 표를 그 국면에서 확인할 뿐이다\. 정리 ((?:`\w+`(?:, )?)+)도 다른 정리에 '
                  r'쓰이지 않는다', chapter)
    require(m is not None and KOREAN.get(m.group(1)) == len(idle) and re.findall(r'`(\w+)`', m.group(2)) == idle and
            re.findall(r'`(\w+)`', m.group(3)) == leaves, 'The checks and theorems that no theorem uses: ' + str(idle + leaves))
    xs = lean_frame_rows(u_text, 'xStarBoards')
    m = re.search(r'\(X\\?\*는 (\S+) 항목, (\S+) 국면이다\)', chapter)
    require(m is not None and [KOREAN.get(m.group(1)), KOREAN.get(m.group(2))] == [4 * len(xs), len(images(*xs[0]))],
            'The copies and boards of X* in section 12.2')
    m = re.search(r'`hwTable`은 (\d+) \+ (\d+), QE의 수는 ([\d, ]+)$', table['tables_facts'][1])
    n = re.search(r'== \[([\d, ]+)\]\) = true$', kernel['tables_facts'])
    require(m is not None and n is not None and [int(m.group(1)), int(m.group(2))] ==
            [4 * len(lean_rows(s_text, 'hwMoves', 3)), 4 * len(lean_rows(s_text, 'sdRows', 3))] and
            m.group(3) == n.group(1), 'tables_facts in section 12.2')
    require([int(x) for x in re.findall(r'`(?:StrongHuman\.)?lossA_sound`\((\d+)\)', chapter)] == [loss_a, loss_a], 'The 8 of lossA_sound')
    m = re.search(r'L이고 (\d+), B이면 단위 1의 `q_b`로 BX7이고 (\d+), S이면 `q8`로 (\d+)이다', chapter)
    require(ints(m) == [loss_a, k_bx7[0], bound('q8')], 'The three arrivals of winS_within in section 12.2')
    m = re.search(r'`quiet_lost`\((\d+)\)로 (\d+)이다', chapter)
    require(ints(m) == [bound_of(eb_text, 'quiet_lost'), bs[1]] and bs[1] == bound_of(eb_text, 'quiet_lost') + 1,
            'The X* route of winS_within in section 12.2')
    m = re.search(r'T1·T2 밖에서는 모든 도착이 (\d+) 이하', chapter)
    require(ints(m) == [bs[2]] and bn[2] == bs[2] + 1, 'The route of lossN_within in section 12.2')
    m = re.search(r'`W_win_eleven`으로 (\d+)다', chapter)
    require(ints(m) == [bound('ke_twelve')] and bound('ke_twelve') == bound('W_win_eleven') + 1,
            'The route of ke_twelve in section 12.2')


def kernel_checks(text):
    return {n: norm(s) for n, s in re.findall(
        r'^theorem (\S+) : ((?:(?!\n\n).)*?) :=\s*(?:by\s*)?decide \+kernel$', text, re.M | re.S)}


def static_checks():
    global FRAMES
    for name, value in MODULE_SHA.items():
        if value is not None:
            require(sha(ROOT / name) == value, name + ' changed; review it and update MODULE_SHA')
    if CHAPTER_SHA is not None:
        require(sha(ROOT / CHAPTER) == CHAPTER_SHA, 'The chapter changed; review it and update CHAPTER_SHA')
    for name, value in UPSTREAM.items():
        require(sha(ROOT / name) == value, 'A file this unit must not change has changed: ' + name)
    require(proofs_digest() == (79, PROOFS_SHA), 'proofs/ changed')
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b'
                           r'|debug\.skipKernelTC')
    text = bare_source(U_MODULE)
    require(forbidden.search(text) is None, 'Forbidden proof shortcut in ' + U_MODULE)
    for name in ('admitted', 'protectedSource', 'RSource.Source', 'protected_nonloss', 'RWhole', 'RStart',
                 'StrongSolution', 'Structural', 'LowerDodge', 'LowerPrincipal', 'LevelCheck', 'LevelTable',
                 'DistanceTable', 'UpperSearch', 'SearchSolution', 'BoardSymmetry', 'RFoundation', 'MaximumTwelve'):
        require(name not in text, U_MODULE + ' names ' + name)
    require(re.findall(r'^import (\S+)', text, re.M) == IMPORTS[U_MODULE], 'Unexpected imports in ' + U_MODULE)
    # 120 blocks and thirteen table checks.
    ks = kernel_checks(text)
    expected = {**U_BLOCKS, **{n: norm(s) for n, s in U_CHECKS.items()}}
    require(ks == expected, 'UpperHuman kernel checks differ: ' + ', '.join(sorted(set(ks) ^ set(expected)) or
                                                                           [n for n in ks if ks[n] != expected.get(n)]))
    require(text.count('decide +kernel') == len(expected), 'decide +kernel outside the checks in UpperHuman')
    for name, value in U_STATEMENTS.items():
        require(statement(text, name) == norm(value), 'Statement differs in UpperHuman: ' + name)
    theorems, found = declared(text)
    require(theorems == U_MAIN, 'UpperHuman theorem list differs: ' + ', '.join(sorted(theorems ^ U_MAIN)))
    require(found == U_DEFS, 'UpperHuman definition list differs: ' + ', '.join(sorted(found ^ U_DEFS)))
    # Nothing at the top level but the imports, the namespace, one section, theorems and definitions. The
    # section holds the class theorems; one of them omits `live` and `turn`.
    heads = [line for line in text.split('\n') if line and not line[0].isspace()]
    other = [line for line in heads if not line.startswith(('theorem ', 'def ')) and
             line != 'set_option maxRecDepth 100000 in']
    require(other == U_STRUCTURE, 'UpperHuman top-level lines differ: ' + ' | '.join(
        line for line in other if line not in U_STRUCTURE))
    require(sorted(re.findall(r'^set_option maxRecDepth 100000 in\n+theorem (\S+)', text, re.M)) ==
            sorted(list(expected) + ['check_all']) and
            heads.count('set_option maxRecDepth 100000 in') == len(expected) + 1,
            'maxRecDepth is set outside the kernel checks and check_all')
    require(re.findall(r'^theorem (\S+)', text[text.index('\nsection\n'):text.index('\nend\n')], re.M) == U_SECTION,
            'The theorems inside the section differ')
    require(re.findall(r'^omit live turn in\n+theorem (\S+)', text, re.M) == [U_OMIT], 'omit is not on ' + U_OMIT)
    for line in U_DEFINITIONS:
        require(definition(text, line.split(' :')[0] + ' ') == norm(line), 'Definition differs: ' + line[:40])
    # AllWinsWithin is the old MaximumTwelve.AllWinsWithin, word for word.
    require(definition(text, 'def AllWinsWithin ') ==
            definition(bare_source('formal/Abalone/MaximumTwelve.lean'), 'def AllWinsWithin '),
            'AllWinsWithin differs from MaximumTwelve.AllWinsWithin')
    # The chapter's tables are the module's rows (order and move labels included).
    FRAMES = frame_maps()
    chapter = (ROOT / CHAPTER).read_text(encoding='utf-8')
    chapter_checks(chapter, text)
    # The numbers the chapter repeats, the labels of its prose tables, section 12 on the kernel table.
    consistency_checks(chapter, text)
    # Every Lean name of the chapter's section 12 is a declaration of the module or of a module it uses or
    # compares with, or the name of an actual module.
    sec = chapter[chapter.index('## 12. Lean'):]
    named = set(re.findall(r'`([A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*)`', sec))
    modules = {p.relative_to(FORMAL).with_suffix('').as_posix().replace('/', '.')
               for p in FORMAL.rglob('*.lean') if '.lake' not in p.parts}
    modules |= {m.split('.', 1)[1] for m in modules if m.startswith('Abalone.')}
    u_decl = set().union(*declared(text))
    decls = {'': u_decl, 'UpperHuman': u_decl}
    for space in ('EBDefense', 'SDefense', 'StrongHuman', 'LowerHuman', 'RBaseGates', 'RSource', 'RMemory', 'Rules',
                  'CenterWin', 'ColorSwap', 'RColorNonloss', 'ImmediateWin', 'RStartCentral', 'RStartOuter',
                  'StrongSolution', 'StructuralClasses', 'StructuralChapter', 'MaximumTwelve'):
        decls[space] = set().union(*declared(bare_source('formal/Abalone/' + space + '.lean')))
    decls['RWhole'] = set().union(*declared(bare_source('formal/Abalone/RWholeComplete.lean')))
    decls['AbstractGame'] = set().union(*(set().union(*declared(p.read_text(encoding='utf-8')))
                                          for p in (FORMAL / 'AbstractGame').glob('*.lean')))

    def known(n):
        if n in modules or n in decls['']:
            return True
        space, _, last = n.rpartition('.')
        return any(last in v for k, v in decls.items() if k) if not space else last in decls.get(space, set())
    # Not Lean names: the chapter's cell words (`adf`), the arguments of the module's definitions (`ms`) and the
    # file names of measurement scripts (`u9.py`).
    params = {v for line in U_DEFINITIONS for group in re.findall(r'[({]([\w ]+) :', line.split(':=')[0])
              for v in group.split()}
    unknown = sorted(n for n in named if not known(n) and not re.fullmatch(r'[a-j]{3}', n) and n not in params and
                     not re.fullmatch(r'\w+\.py', n))
    require(not unknown, 'The chapter names undefined Lean items: ' + ', '.join(unknown))


def parse_reports(output):
    reports = {}
    for name, hits, modules, axioms, rsource in re.findall(
            r'REPORT (\S+) \| \[(.*?)\] \| \[(.*?)\] \| \[(.*?)\] \| \[(.*?)\]', output, re.S):
        split = lambda body: {v.strip() for v in body.split(',') if v.strip()}
        reports[name] = (split(hits), split(modules), split(axioms), split(rsource))
    return reports


def check_reports(output):
    reports = parse_reports(output)
    controls = {n: reports.pop(n, None) for n in CONTROLS}
    for name, rep in controls.items():
        require(rep is not None, 'No report for the control ' + name)
        own = name.rsplit('.', 1)[0]
        hits, mods = CONTROLS[name]
        require(hits <= rep[0] - {name} and mods <= rep[1] - {own}, 'The control was not flagged: ' + name)
    expected = {'Abalone.UpperHuman.' + n for n in U_MAIN}
    require(expected <= set(reports), 'Theorems without a report: ' + ', '.join(sorted(expected - set(reports))))
    generated = re.compile(r'^(_private\.Abalone\.UpperHuman\.0\.)?Abalone\.UpperHuman\.[\w.]+?'
                           r'(\._(proof|simp)_[\d_]+|\.eq_\d+|\.eq_def|\.match_\d+\.eq_\d+|\.induct|\.sizeOf_spec'
                           r'|\.ofNat_ctorIdx)$')
    odd = sorted(n for n in set(reports) - expected if not generated.match(n))
    require(not odd, 'Reports for unexpected declarations: ' + ', '.join(odd))
    for name, (hits, modules, axioms, rsource) in reports.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(rsource <= RSOURCE, name + ' reaches RSource constants outside the list: ' +
                ', '.join(sorted(rsource - RSOURCE)))
        require(modules <= MODULES, name + ' reaches ' + ', '.join(sorted(modules - MODULES)))
        require(not modules & FORBIDDEN_MODULES, name + ' reaches a forbidden module')
        require(axioms <= ALLOWED, 'Nonstandard axiom in ' + name + ': ' + str(sorted(axioms)))
    return reports, controls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--static-only', action='store_true')
    parser.add_argument('--skip-replay', action='store_true',
                        help='stop before the kernel replay of the module; the record says PASS_WITHOUT_REPLAY')
    args = parser.parse_args()
    out = args.output.resolve()
    require(out.is_relative_to(ROOT / '.review'), 'Output must be below .review')
    guard_output_directory(out, inputs=[ROOT / n for n in
        ('formal', 'proofs', 'proofs_v2', 'docs', 'verification', 'extensions', 'results', 'history')])
    require(not out.exists(), 'Use a new output directory')
    require((sum(e == 0 for e, _, _ in FIXTURES.values()), sum(e == 1 for e, _, _ in FIXTURES.values()))
            == FIXTURE_COUNTS and len(FIXTURES) == sum(FIXTURE_COUNTS), 'Unexpected fixture counts')
    static_checks()
    if args.static_only:
        print('PASS: no forbidden name or shortcut / imports / pinned files unchanged / 120 + 13 kernel checks / '
              'statements / theorem and definition lists / top-level structure / AllWinsWithin is '
              'MaximumTwelve.AllWinsWithin / the chapter tables are the rows (1.2, 2, 3 with S chapter 2.3/2.4, 4, '
              '5.1, 5.2, 6, 7.1, 8, 9, 12) / the repeated numbers, prose labels and section 12.2 / chapter names')
        return
    lake = shutil.which(args.lake)
    require(lake is not None, 'Lake not found; provide --lake with its executable path')
    lake = str(Path(lake).resolve())
    names = ['formal/lakefile.toml', 'formal/lean-toolchain', 'formal/lake-manifest.json', CHAPTER,
             'verification/upper_human/check.py', 'verification/upper_human/fixtures.py',
             'verification/upper_human/deps.lean', 'extensions/v3/code/io_utils.py']
    names += [p.relative_to(ROOT).as_posix() for p in sorted(FORMAL.rglob('*.lean')) if '.lake' not in p.parts]
    before = {n: sha(ROOT / n) for n in names}
    out.mkdir(parents=True)
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), lake_executable=lake,
                  source_sha256=before, commands=[],
                  scope='The upper bound and the longest win (proofs_v2/DISTANCE_UPPER.ko.md). Abalone.UpperHuman: '
                        'the costs b, q as Boolean bounds, the winner\'s table with costs (sound for every table), '
                        'Lemma (slow C1), Lemma Q8 and the entries into Q*, X*, T1·T2 checked by the kernel on '
                        'every live board (120 blocks), the chapter\'s tables on their boards (13 checks), the '
                        'bounds of the five classes, Theorem DB-G (W 11 / L 12 plies) and the longest win 12 '
                        '(maximum_twelve, with LowerHuman). All moves of the other side come from '
                        'Rules.successors; W0, both centres and the safe entries from RSource.targets; the classes, '
                        'W and L from StrongHuman.',
                  stdlib_imports_trusted=True)
    target = out / 'EXECUTIONS.json'
    env = dict(os.environ, PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1', LEAN_NUM_THREADS='1')

    def run(label, extra, expected=0, reason=None, fixture=None):
        cmd = [lake, *extra]
        start = time.time()
        log = out / (label.replace(':', '_') + '.log')
        with open(log, 'w', encoding='utf-8', errors='replace') as fh:
            proc = subprocess.run(cmd, cwd=FORMAL, env=env, stdout=fh, stderr=subprocess.STDOUT, text=True,
                                  stdin=subprocess.DEVNULL,
                                  creationflags=getattr(subprocess, 'BELOW_NORMAL_PRIORITY_CLASS', 0))
        output = log.read_text(encoding='utf-8', errors='replace')
        entry = dict(label=label, command=cmd, cwd=str(FORMAL), exit_code=proc.returncode,
                     expected_exit_code=expected, seconds=round(time.time() - start, 3), output=output)
        if fixture is not None:
            entry.update(fixture_sha256=sha(fixture), expected_diagnostic=reason)
        report['commands'].append(entry)
        ok = (proc.returncode == 0) if expected == 0 else (proc.returncode != 0)
        report['status'] = 'RUNNING' if ok else 'FAIL'
        target.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
        print(label, 'exit', proc.returncode, 'seconds', round(time.time() - start), flush=True)
        require(ok, 'Unexpected exit for ' + label + ': ' + output[-1200:])
        if expected:
            low = output.lower()
            require(reason in low, 'Wrong rejection reason for ' + label)
            require('unknown module' not in low and 'unknown constant' not in low and
                    'unknown identifier' not in low and 'file does not exist' not in low and
                    'maximum recursion' not in low and 'deep recursion' not in low and 'heartbeats' not in low,
                    'Import, name or resource failure is not a false-claim rejection: ' + label)
        return output

    version = run('version', ['env', 'lean', '--version'])
    require('version 4.35.0,' in version, 'Wrong Lean version')
    run('strict-build', ['build', 'Abalone.UpperHuman', 'Abalone.StructuralChapter', 'Abalone.MaximumTwelve',
                         'Abalone.StructuralClasses'])
    reports, controls = check_reports(run('dependencies-and-axioms', ['env', 'lean', '-DautoImplicit=false',
                                                                      str(HERE / 'deps.lean')]))
    for label, (expected, text, reason) in FIXTURES.items():
        fixture = out / (label.replace(':', '_') + '.lean')
        fixture.write_text(text, encoding='utf8', newline='\n')
        run('fixture:' + label, ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
            '--root=' + str(out), str(fixture)], expected, reason, fixture)
    if not args.skip_replay:
        run('kernel-replay-UpperHuman', ['env', 'leanchecker', 'Abalone.UpperHuman'])
    require(before == {n: sha(ROOT / n) for n in names}, 'Checked input changed')
    report.update(status='PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS', exit_code=0, input_bytes_unchanged=True,
                  kernel_replay='NOT_RUN' if args.skip_replay else 'PASS (module Abalone.UpperHuman)',
                  theorems=len(reports), modules=sorted(set().union(*(r[1] for r in reports.values()))),
                  axioms=sorted(set().union(*(r[2] for r in reports.values()))),
                  rsource_constants=sorted(set().union(*(r[3] for r in reports.values()))),
                  controls={n: dict(flagged_names=sorted(r[0]), forbidden_modules=sorted(r[1] & FORBIDDEN_MODULES))
                            for n, r in controls.items()},
                  positive_fixtures=sum(e == 0 for e, _, _ in FIXTURES.values()),
                  false_claims_rejected=sum(e == 1 for e, _, _ in FIXTURES.values()))
    target.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(('PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS') +
          ': static checks / strict build / dependencies and axioms / fixtures' +
          ('' if args.skip_replay else ' / kernel replay of the module'))


if __name__ == '__main__':
    main()
