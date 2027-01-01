"""Strict build, axiom audit, dependency check, fixtures and kernel replay for S and the strong solution.

Runs the pinned Lake on formal/ without rewriting any input. `Abalone.SDefense` is the Lean side of sections
1–5 of proofs_v2/S_STRONG_SOLUTION.ko.md (S-DIRECT with the one changed SP line, SQ3, H_L and H_W, DN-S):
one move per board from the chapter's rules and tables, checks that are sound for every table, and the
kernel's evaluation of them on the chapter's boards and on every live board (120 blocks). `Abalone.StrongHuman`
is sections 6–9: W and L of the five classes defined from those results, Theorem WL, DN, the stay in Z and
Theorem Z, the strong solution, the counts (the kernel checks the transitions on every live board in 120
blocks and tallies W, L, Z in 240 blocks, one per Black triple and turn),
the standard start and the old definition of L_E. Every theorem of the two modules must use only the
standard axioms, stay inside unit 1's modules and these two, and reach none of R's starts, R's non-loss,
the old strong solution, the level tables or the old structural decisions. The old proofs
(`StrongSolution.strong_solution`, `StructuralSDefense.draw_prose`) are the controls: the same report must
flag them through constants and modules other than their own. Since 2026-11-30
formal/Abalone.lean imports the modules (verification/v2_library); the build still names them.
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
from fixtures import FIXTURES, START_ROWS

S_MODULE = 'formal/Abalone/SDefense.lean'
H_MODULE = 'formal/Abalone/StrongHuman.lean'
MODULE_SHA = {S_MODULE: '87793abd48395e7d6bf8f43b2ea3aa05ff5841ec1372c515141c08a873d1935d',
              H_MODULE: '6ac39d7d4bbc6729552c3244b03a292c76b64d709779970564d0bfcbabf79cee'}
CHAPTER = 'proofs_v2/S_STRONG_SOLUTION.ko.md'
CHAPTER_SHA = 'f5df8eba0a1fdf9de38118c71154940d4dabf1b13bb1b25caa3269c15b095fd8'  # the whole chapter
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
    'formal/Abalone/StrongSolution.lean': 'a972228826fcc24e81368873e165ba7180b968eccd397b1ad20d427b3d29ab98',
    'formal/Abalone/StructuralClasses.lean': 'b4ca272eca717f554f44cd75298cc156e77f0e7cf064b6f99c81985f3942d1ed',
    'formal/Abalone/StructuralClassBridge.lean': '1fef7a590a2a189875efe9afeac48b092ee48ff9a5a9f6eeb7537fcf592f85f7',
    'formal/Abalone/StructuralSDefense.lean': '0bf1afca34c3fca73b979bbca3532df59380a71722ab8cff1927a0388a969efa',
    'formal/Abalone/StructuralChapter.lean': '6cba4dddce0aa279ad264d7c73054856eaa97fc140d6bd353a4feae19819cdba',
    'formal/Abalone/StructuralProse.lean': '47fe7a842e285703424ac2516fcf6b262782c5f32c3cd41524e6bec880c2f260',
    'formal/Abalone/StructuralEDirect.lean': '7e7ab2714923f3f9294f5a465305766fe5f332c58791c5a54213541504e8a412',
    'formal/Abalone/StructuralDNB.lean': '2dd90810ca07ae3d50707d73154dd2ae47b5d05c72d08762e5058e02d0bbb122',
    'formal/Abalone.lean': 'e9ab018d61c201f505aa249225721e80effc1f63f3ba83f6ed87a68fcb967921',
}
# Every file below proofs/ (79 files: the chapters and their indexes), as one digest of paths and contents.
PROOFS_SHA = '35696a35c2cafb3a835392c143f3fcfce72f483dda8809feaae320aad61e1d12'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
# Unit 1's modules (the previous unit's ten, the colour swap and what it rests on, EBDefense) and these two.
MODULES = {
    'Abalone.RGeometry', 'Abalone.Rules', 'Abalone.RMemory', 'Abalone.RSource', 'Abalone.XBaseGeometry',
    'Abalone.ImmediateCertificate', 'Abalone.ImmediateWin', 'Abalone.CenterCertificate', 'Abalone.CenterWin',
    'Abalone.RBaseGates', 'Abalone.ColorSwap', 'Abalone.RColorNonloss', 'Abalone.RuleEquivalence',
    'Abalone.MoveSpec', 'Abalone.MoveSpecAction', 'Abalone.MoveSpecGeometry', 'Abalone.MoveSpecOperations',
    'Abalone.RawGeometry', 'Abalone.RawPreservation', 'Abalone.RawValidity', 'Abalone.EBDefense',
    'Abalone.SDefense', 'Abalone.StrongHuman',
}
FORBIDDEN_MODULES = {
    'Abalone.RWholeComplete', 'Abalone.RWholeHandoff', 'Abalone.RBaseNonloss', 'Abalone.RGame',
    'Abalone.RSourceCheck', 'Abalone.RSourceTable', 'Abalone.RStartCentral', 'Abalone.RStartOuter',
    'Abalone.UpperSearch', 'Abalone.SearchSolution', 'Abalone.LevelTable', 'Abalone.LevelCheck',
    'Abalone.DistanceTable', 'Abalone.StrongSolution', 'Abalone.StructuralNamed', 'Abalone.StructuralWin',
    'Abalone.StructuralChapter', 'Abalone.StructuralChapterTable', 'Abalone.StructuralClasses',
    'Abalone.StructuralArgument', 'Abalone.StructuralDNB', 'Abalone.StructuralEDirect', 'Abalone.StructuralDNS',
    'Abalone.StructuralSDefense', 'Abalone.StructuralSCurrent', 'Abalone.StructuralRound',
    'Abalone.StructuralProse', 'Abalone.StructuralProseRest', 'Abalone.StructuralClassBridge',
    'Abalone.BoardSymmetry', 'Abalone.LowerHuman', 'Abalone.LowerDodge', 'Abalone.LowerPrincipal',
}
IMPORTS = {S_MODULE: ['Abalone.EBDefense'], H_MODULE: ['Abalone.SDefense', 'AbstractGame.DrawClosure']}
WORDS = [''.join(t) for t in itertools.combinations('abcdefghij', 3)]
S_BLOCKS = {'k_' + w: 'RBaseGates.rowAll sAll (CellSet.ofList [' + ','.join(w) + ']) = true' for w in WORDS}
S_CHECKS = {
    'hl_check': 'hlBoards.all (fun x => Rules.liveBoard x && winWith .second sdGray 3 x) = true',
    'hw_check': 'hwBoards.all (fun x => Rules.liveBoard x && x.turn == .first && match replyIn hwMoves x with '
                '| none => false | some t => (RSource.targets x).contains t && hlBoards.contains t.swapColors) = true',
    'sq3_check': '(Rules.liveBoard sq3 && quiet sq3) = true',
    'dns_rows_check': 'dnsPairs.all (fun m => isS m.1 && (RSource.targets m.1).contains m.2 && '
                      'hlBoards.contains m.2.swapColors) = true',
    'tables_facts': '(hlBoards.length == 12 && sdGray.length == 24 && hwBoards.length == 4 && '
                    'hwMoves.length == 4 && dnsPairs.length == 40) = true',
}
H_TRANS = {'t_' + w: 'RBaseGates.rowAll transCheck (CellSet.ofList [' + ','.join(w) + ']) = true' for w in WORDS}
H_TALLY = re.compile(r'tally \(CellSet\.ofList \[(\w),(\w),(\w)\]\) \.(first|second) = \((\d+), (\d+), (\d+)\)$')
H_CHECKS = {
    'triples_nodup': 'XFoundation.triples.Nodup',
    'allBoards_length': 'allBoards.length = 8400',
    'start_check': 'starts.all (fun x => Rules.liveBoard x && !W x && !L x) = true',
}
S_MAIN = {'swap_win', 'toBlack_turn', 'toBlack_swap', 'toBlack_first', 'toBlack_second', 'toBlack_live',
          'isS_parts', 'check_all', 's_at', 'dns_at', 's_direct', 'sGood_nonloss', 's_nonloss', 'hl_lost',
          's_lost', 'hw_won', 'sq3_lost', 'dn_s', 'dn_s_rows'} | set(S_CHECKS) | set(S_BLOCKS)
S_DEFS = {'Pos', 'toBlack', 'Kind', 'kindOf', 'isS', 'nineShapes', 'spRule', 'sMove', 'sTarget', 'sGood',
          'hlRows', 'hlBoards', 'sdRows', 'sdGray', 'hwBoards', 'hwMoves', 'sq3', 'sCheck', 'dnsRows',
          'dnsPairs', 'dnsCheck', 'sAll'}
H_MAIN = {'W_swap', 'L_swap', 'check_trans', 'trans_at', 'kind_A', 'kind_B', 'kind_E', 'kind_of_empty',
          'isB_of', 'isS_of', 'isE_of', 'winAt_low', 'lossAt_low', 'swap_parts', 'not_second', 'dead_immediate',
          'move_into', 'lossB_sound', 'winA_sound', 'lossA_sound', 'winB_sound', 'winS_sound', 'lossS_sound',
          'winLow_sound', 'lossLow_sound', 'winN_sound', 'lossN_sound', 'lossMid_sound', 'winE_sound',
          'winAt_sound', 'lossAt_sound', 'swap_first', 'W_win', 'L_win', 'W_finite', 'L_finite', 'W_not_L',
          'winAt_imm', 'W_of_immediate', 'dn_black', 'dn', 'boundary', 'W_false', 'L_false', 'Zp_of',
          'Zp_swap', 'keep_black', 'keep', 'draw', 'strong_solution', 'exclusive', 'allBoards_live',
          'foldl_step', 'tally_eq', 'count_flat', 'sums', 'counts', 'nodup_flatMap_key', 'boardsOf_nodup',
          'mem_boardsTurn', 'boardsTurn_nodup', 'allBoards_nodup', 'allBoards_cover', 'start_draw', 'L_of_E',
          'le_old'} \
    | set(H_CHECKS) | set(H_TRANS) | {'k_' + w + '_' + tu for w in WORDS for tu in ('first', 'second')}
H_DEFS = {'winA', 'lossA', 'winB', 'lossB', 'winS', 'lossS', 'winLow', 'lossLow', 'winN', 'lossN', 'lossMid',
          'winE', 'lossE', 'winAt', 'lossAt', 'W', 'L', 'Wp', 'Lp', 'Zp', 'allowed', 'transCheck', 'boardsTurn', 'boardsOf',
          'step', 'tally', 'allBoards', 'posOf', 'cW', 'cL', 'cZ', 'starts'}
# The main theorems' statements (binders and conclusion), whitespace normalised.
S_STATEMENTS = {
    's_direct': '(s : Pos) (h : isS s.val = true) : RMemory.immediate s.val = true ∨ quiet s.val = true ∨ '
                'hlBoards.contains s.val = true ∨ sGood s.val = true',
    's_nonloss': '(s : Pos) (h : isS s.val = true) (nq : quiet s.val = false) (nh : hlBoards.contains s.val = false) '
                 ': Nonloss Rules.game .first s',
    'hl_lost': '(s : Pos) (h : hlBoards.contains s.val = true) : ∃ σ : Strategy Rules.game .second, WinWithin σ s 12',
    's_lost': '(s : Pos) (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first) '
              '(h : (hlBoards.contains s.val || quiet s.val) = true) : ∃ σ : Strategy Rules.game .second, '
              'WinWithin σ s 12',
    'hw_won': '(s : Pos) (h : hwBoards.contains s.val = true) : ∃ σ : Strategy Rules.game .first, WinWithin σ s 13',
    'sq3_lost': '(s : Pos) (h : s.val = sq3) : ∃ σ : Strategy Rules.game .first, WinWithin σ s 10',
    'dn_s': '(p ℓ : Pos) (h : isS p.val = true) (legal : Rules.game.Move p ℓ) '
            '(hl : hlBoards.contains ℓ.val.swapColors = true) : RMemory.immediate p.val = true ∨ '
            'entry .first p.val = true ∨ hwBoards.contains p.val = true',
    'dn_s_rows': '(p ℓ : Pos) (h : isS p.val = true) (legal : Rules.game.Move p ℓ) '
                 '(hl : hlBoards.contains ℓ.val.swapColors = true) : dnsPairs.contains (p.val, ℓ.val) = true',
}
H_STATEMENTS = {
    'W_win': '(s : Rules.Position) (live : Rules.winner s = none) (w : W s.val = true) : '
             '∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 15',
    'L_win': '(s : Rules.Position) (live : Rules.winner s = none) (l : L s.val = true) : '
             '∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 14',
    'W_not_L': '(s : Rules.Position) (live : Rules.winner s = none) (w : W s.val = true) (l : L s.val = true) : False',
    'W_of_immediate': '(s : Rules.Position) (live : Rules.winner s = none) (h : RMemory.immediate s.val = true) : '
                      'W s.val = true',
    'dn': '(p ℓ : Rules.Position) (legal : Rules.game.Move p ℓ) (lℓ : Rules.winner ℓ = none) (l : L ℓ.val = true) : '
          'W p.val = true',
    'boundary': ': DrawClosure.Boundary Rules.game Wp Lp where',
    'keep': '(s : Rules.Position) (z : Zp s) : ∃ t, Rules.game.Move s t ∧ Zp t',
    'draw': '(s : Rules.Position) (z : Zp s) : Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s',
    'strong_solution': '(s : Rules.Position) (live : Rules.winner s = none) : '
                       '(W s.val = true ∧ ∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 15) ∨ '
                       '(L s.val = true ∧ ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 14) ∨ '
                       '(Zp s ∧ Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s)',
    'exclusive': '(s : Rules.Position) (live : Rules.winner s = none) : ¬ (W s.val = true ∧ L s.val = true)',
    'counts': ': allBoards.length = 8400 ∧ (allBoards.filter W).length = 4880 ∧ (allBoards.filter L).length = 1700 ∧ '
              '(allBoards.filter fun x => !W x && !L x).length = 1820',
    'allBoards_cover': '(s : Rules.Position) (live : Rules.winner s = none) : s.val ∈ allBoards',
    'allBoards_nodup': ': allBoards.Nodup',
    'start_draw': '(s : Rules.Position) (h : s.val ∈ starts) : Zp s ∧ Nonloss Rules.game .first s ∧ '
                  'Nonloss Rules.game .second s',
    'le_old': '(s : Rules.Position) (h : isE s.val = true) : inKE s.val = true ↔ '
              '(W s.val = false ∧ ∀ q, Rules.game.Move s q → Wp q)',
    'trans_at': '{x : Board} (live : Rules.liveBoard x = true) (turn : x.turn = .first) {t : Board} '
                '(mem : t ∈ RSource.targets x) (lt : Rules.liveBoard t = true) : '
                'allowed (kindOf x) (kindOf t.swapColors) = true',
}
# The definitions that carry the chapter's statements, whitespace normalised.
S_DEFINITIONS = [
    'def sCheck (x : Board) : Bool := !isS x || RMemory.immediate x || quiet x || hlBoards.contains x || sGood x',
    'def dnsCheck (x : Board) : Bool := !isS x || ((RMemory.immediate x || entry .first x || hwBoards.contains x || '
    '(RSource.targets x).all fun t => !hlBoards.contains t.swapColors) && (RSource.targets x).all fun t => '
    '!hlBoards.contains t.swapColors || dnsPairs.contains (x, t))',
    'def sAll (x : Board) : Bool := sCheck x && dnsCheck x',
    'def sdGray : List (Board × Board) := grayIn Frame4.all sdRows',
    'def hlBoards : List Board := boardsIn Frame4.all hlRows .first',
    'def dnsPairs : List (Board × Board) := (grayIn Frame4.all dnsRows).map fun m => (m.1.swapColors, m.2.swapColors)',
    'def isS (x : Board) : Bool := Rules.liveBoard x && x.turn == .first && kindOf x == .S',
    'def kindOf (u : Board) : Kind := if RMemory.bothCenters u.black || RMemory.bothCenters u.gray then .A else if '
    'RMemory.oneCenter u.black then (if RMemory.oneCenter u.gray then .S else .B) else if RMemory.oneCenter u.gray '
    'then .N else .E',
    'def hwBoards : List Board := boardsIn Frame4.all [([a,e,i], [c,f,j])] .first',
    'def hwMoves : List (Board × Board) := blackIn Frame4.all [([a,e,i], [c,f,j], [a,e,h])]',
    'def sMove (x : Board) : Option Board := match frameOf sevenShapes x.black with | some fr => playIn fr '
    'braceRule x | none => match frameOf nineShapes x.black with | some fr => playIn fr spRule x | none => none',
]
H_DEFINITIONS = [
    'def lossE (u : Board) : Bool := inKE u',
    'def winA (u : Board) : Bool := RMemory.immediate u || RMemory.bothCenters u.black',
    'def lossA (u : Board) : Bool := RMemory.bothCenters u.gray && !RMemory.immediate u',
    'def winB (u : Board) : Bool := RMemory.immediate u || entry .first u || bxWins.contains u',
    'def lossB (u : Board) : Bool := bx7Boards.contains u',
    'def winS (u : Board) : Bool := RMemory.immediate u || entry .first u || hwBoards.contains u || '
    '(RSource.targets u).any fun t => Rules.liveBoard t && quiet t.swapColors',
    'def lossS (u : Board) : Bool := hlBoards.contains u || quiet u',
    'def winLow (u : Board) : Bool := match kindOf u with | .A => winA u | .B => winB u | .S => winS u | .N => '
    'false | .E => false',
    'def lossLow (u : Board) : Bool := match kindOf u with | .A => lossA u | .B => lossB u | .S => lossS u | .N => '
    'false | .E => false',
    'def winN (u : Board) : Bool := RMemory.immediate u || (RSource.targets u).any fun t => Rules.liveBoard t && '
    'lossLow t.swapColors',
    'def lossN (u : Board) : Bool := !RMemory.immediate u && (RSource.targets u).all fun t => Rules.liveBoard t && '
    'winLow t.swapColors',
    'def lossMid (v : Board) : Bool := match kindOf v with | .A => lossA v | .N => lossN v | .B => false | .S => '
    'false | .E => false',
    'def winE (u : Board) : Bool := RMemory.immediate u || (RSource.targets u).any fun t => Rules.liveBoard t && '
    'lossMid t.swapColors',
    'def winAt (u : Board) : Bool := match kindOf u with | .A => winA u | .B => winB u | .S => winS u | .N => winN '
    'u | .E => winE u',
    'def lossAt (u : Board) : Bool := match kindOf u with | .A => lossA u | .B => lossB u | .S => lossS u | .N => '
    'lossN u | .E => lossE u',
    'def allowed : Kind → Kind → Bool | .S, k => k == .A || k == .B || k == .S | .N, k => k == .B || k == .S | .E, '
    'k => k == .A || k == .E || k == .N | .A, _ => true | .B, _ => true',
    'def transCheck (x : Board) : Bool := !(Rules.liveBoard x && x.turn == .first) || (RSource.targets x).all fun '
    't => !Rules.liveBoard t || allowed (kindOf x) (kindOf t.swapColors)',
    'def boardsTurn (bl : CellSet) (tu : Player) : List Board := XFoundation.triples.flatMap fun gr => [⟨bl, gr, '
    'tu⟩]',
    'def boardsOf (bl : CellSet) : List Board := boardsTurn bl .first ++ boardsTurn bl .second',
    'def step (acc : Nat × Nat × Nat) (x : Board) : Nat × Nat × Nat := if Rules.liveBoard x then (if W x then '
    '(acc.1 + 1, acc.2.1, acc.2.2) else if L x then (acc.1, acc.2.1 + 1, acc.2.2) else (acc.1, acc.2.1, acc.2.2 + '
    '1)) else acc',
    'def tally (bl : CellSet) (tu : Player) : Nat × Nat × Nat := (boardsTurn bl tu).foldl step (0, 0, 0)',
    'def W (x : Board) : Bool := winAt (toBlack x)',
    'def L (x : Board) : Bool := lossAt (toBlack x)',
    'def Wp (s : Rules.Position) : Prop := Rules.winner s = none ∧ W s.val = true',
    'def Lp (s : Rules.Position) : Prop := Rules.winner s = none ∧ L s.val = true',
    'def Zp (s : Rules.Position) : Prop := DrawClosure.Z Rules.game Wp Lp s',
    'def allBoards : List Board := (XFoundation.triples.flatMap boardsOf).filter Rules.liveBoard',
    'def starts : List Board := [board [c,g,j] [a,d,h] .first, board [c,g,j] [a,d,h] .second, '
    'board [a,d,h] [c,g,j] .first, board [a,d,h] [c,g,j] .second]',
]
# The constants of RSource the theorems may reach: the actual moves and what they are built from (set from
# the dependency report; R's starts are not among them).
RSOURCE = {'Abalone.RSource.targets', 'Abalone.RSource.targets._proof_1', 'Abalone.RSource.mem_targets_iff',
           'Abalone.RSource.mem_targets_iff._simp_1_2', 'Abalone.RSource.mem_targets_iff._simp_1_3'}
# The controls and what each must be caught by, besides itself and its own module.
CONTROLS = {
    'Abalone.StrongSolution.strong_solution': (
        {'Abalone.LevelCheck.wlev', 'Abalone.LevelCheck.llev', 'Abalone.StructuralWin.W', 'Abalone.StructuralWin.L'},
        {'Abalone.LevelCheck', 'Abalone.LevelTable', 'Abalone.StructuralWin'}),
    'Abalone.StructuralSDefense.draw_prose': (
        {'Abalone.RColorNonloss.protected_nonloss', 'Abalone.RSource.protectedSource', 'Abalone.RSource.Source',
         'Abalone.RSource.admitted', 'Abalone.RFoundation.nonloss'},
        {'Abalone.RWholeComplete', 'Abalone.StructuralProse', 'Abalone.UpperSearch'}),
}
FIXTURE_COUNTS = (5, 14)  # positive entries; rejections (12 false claims, 2 bounds stronger than the theorems)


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
    m = re.search(r'^theorem ' + re.escape(name) + r'\b(.*?)(?: :=| where)', text, re.M | re.S)
    if m and name == 'boundary':
        return norm(m.group(1) + ' where')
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


def section(chapter, start, end):
    i = chapter.index(start)
    j = chapter.index(end, i + len(start))
    return chapter[i:j]


def moved(bl, src, dst):
    """Black or Gray cells after the label src→dst (no push)."""
    require(set(src) <= set(bl) and len(src) == len(dst), 'Label does not fit: ' + bl + ' ' + src + '→' + dst)
    return ''.join(sorted((set(bl) - set(src)) | set(dst)))


def chapter_tables(chapter):
    t = {}
    # 2.5: the three H_L.
    m = re.search(r'^3\. p는 H_L\(`([a-j]{3})/([a-j]{3});흑`, `([a-j]{3})/([a-j]{3});흑`, `([a-j]{3})/([a-j]{3});흑`의 사본\)',
                  chapter, re.M)
    require(m is not None, 'S-DIRECT case 3 missing')
    t['hlRows'] = [(m.group(1), m.group(2)), (m.group(3), m.group(4)), (m.group(5), m.group(6))]
    # 4: SD1–SD6.
    sd = section(chapter, '| ID | 출발 | 흑의 수(전체) | 남는 수 | 회색의 답 | 도착(흑 차례의 Q) | 사본 |', '\n\n')
    rows, start = [], None
    for k, src, b, g, _, s1, d1, s2, d2, ab, ag in re.findall(
            r'^\| SD(\d) \| (`([a-j]{3})/([a-j]{3});흑`|〃) \| *(\d*) *\| ([a-j]{1,2})→([a-j]{1,2}) \| '
            r'([a-j]{1,2})→([a-j]{1,2}) \| `([a-j]{3})/([a-j]{3});흑` \|', sd, re.M):
        if src != '〃':
            start = (b, g)
        require(start is not None, 'SD row without a start')
        b2, g2 = moved(start[0], s1, d1), moved(start[1], s2, d2)
        require((b2, g2) == (ab, ag), 'SD row does not fit: SD' + k)
        rows.append((b2, start[1], g2))
    require(len(rows) == 6, 'The SD table does not have six rows')
    t['sdRows'] = rows
    # 4.4: H_W and its move.
    m = re.search(r'\*\*H_W\.\*\* `([a-j]{3})/([a-j]{3});흑`', chapter)
    n = re.search(r'흑은 ([a-j])→([a-j])를 둔다\. 도착 `([a-j]{3})/([a-j]{3});회`', chapter)
    require(m is not None and n is not None, 'H_W missing')
    to = moved(m.group(1), n.group(1), n.group(2))
    require((to, m.group(2)) == (n.group(3), n.group(4)), 'H_W move does not fit')
    t['hwMoves'] = [(m.group(1), m.group(2), to)]
    # 3: SQ3.
    m = re.search(r'^\| SQ3 \| `([a-j]{3})/([a-j]{3});회` \|', chapter, re.M)
    require(m is not None, 'SQ3 missing')
    t['sq3'] = (m.group(1), m.group(2))
    # 5: DS1–DS10.
    ds = section(chapter, '| ID | 직전 p | 회색의 수 | 도착 t | p에서 회색의 근거 |', '\n\n')
    rows, arr = [], None
    for k, b, g, s1, d1, a, ab, ag in re.findall(
            r'^\| DS(\d+) \| `([a-j]{3})/([a-j]{3});회` \| ([a-j]{1,2})→([a-j]{1,2}) \| '
            r'(`([a-j]{3})/([a-j]{3});흑`|〃) \|', ds, re.M):
        if a != '〃':
            arr = (ab, ag)
        require(arr is not None and b == arr[0] and moved(g, s1, d1) == arr[1], 'DS row does not fit: DS' + k)
        rows.append((b, g, arr[1]))
    require(len(rows) == 10, 'The DS table does not have ten rows')
    t['dnsRows'] = rows
    return t


def lean_tables(text):
    t = {'hlRows': lean_rows(text, 'hlRows', 2), 'sdRows': lean_rows(text, 'sdRows', 3),
         'dnsRows': lean_rows(text, 'dnsRows', 3)}
    m = re.search(r'def hwMoves : List \(Board × Board\) := blackIn Frame4\.all \[\(\[(\w),(\w),(\w)\], '
                  r'\[(\w),(\w),(\w)\], \[(\w),(\w),(\w)\]\)\]', text)
    require(m is not None, 'hwMoves is not one row in four frames')
    g = m.groups()
    t['hwMoves'] = [(''.join(g[0:3]), ''.join(g[3:6]), ''.join(g[6:9]))]
    m = re.search(r'def sq3 : Board := board \[(\w),(\w),(\w)\] \[(\w),(\w),(\w)\] \.second', text)
    require(m is not None, 'sq3 missing')
    t['sq3'] = (''.join(m.groups()[0:3]), ''.join(m.groups()[3:6]))
    return t


def rule_lines(text, name):
    body = text[text.index('def ' + name + ' (bl gr : CellSet)'):]
    body = body[:body.index('\n\n')]
    return [norm(x) for x in re.split(r'\n  else ', body.split('\n', 2)[2])]


def start_table(chapter):
    """9.3: Gray's seven answers, as (Black's move, Black after, Gray, Gray's move, Gray after)."""
    sec = section(chapter, '| 흑의 수 | 회색의 답 | 도착(흑 차례) | 색교환해서 읽은 회색의 닫힘 |', '\n\n')
    rows = []
    for s1, d1, s2, d2, ab, ag in re.findall(
            r'^\| ([a-j]{1,2})→([a-j]{1,2}) \| ([a-j]{1,2})→([a-j]{1,2}) \| `([a-j]{3})/([a-j]{3});흑` \|', sec, re.M):
        b2, g2 = moved('cgj', s1, d1), moved('adh', s2, d2)
        require((b2, g2) == (ab, ag), 'Start row does not fit: ' + s1 + '→' + d1)
        rows.append((s1 + '→' + d1, b2, 'adh', s2 + '→' + d2, g2))
    return rows


def counts_table(chapter):
    sec = section(chapter, '| 부류 | 국면 | W | L | Z |', '\n\n')
    rows = {k: [int(v.replace(',', '')) for v in vs] for k, *vs in re.findall(
        r'^\| (A|B|S|N|E|합) \| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \|$', sec, re.M)}
    require(sorted(rows) == sorted('ABSNE') + ['합'] or set(rows) == set('ABSNE') | {'합'}, 'Counts table rows')
    for k, (n, w, l, z) in rows.items():
        require(n == w + l + z, 'Counts row does not add up: ' + k)
    require([sum(rows[k][i] for k in 'ABSNE') for i in range(4)] == rows['합'], 'Counts columns do not add up')
    return rows['합']


def static_checks():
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
    texts = {m: bare_source(m) for m in (S_MODULE, H_MODULE)}
    for module, text in texts.items():
        require(forbidden.search(text) is None, 'Forbidden proof shortcut in ' + module)
        for name in ('admitted', 'protectedSource', 'RSource.Source', 'protected_nonloss', 'RWhole', 'RStart',
                     'StrongSolution', 'Structural', 'LowerHuman', 'LowerDodge', 'LowerPrincipal', 'LevelCheck',
                     'LevelTable', 'DistanceTable', 'UpperSearch', 'SearchSolution', 'BoardSymmetry',
                     'RFoundation'):
            require(name not in text, module + ' names ' + name)
        require(re.findall(r'^import (\S+)', text, re.M) == IMPORTS[module], 'Unexpected imports in ' + module)
    s_text, h_text = texts[S_MODULE], texts[H_MODULE]
    kernel = lambda text: {n: norm(s) for n, s in re.findall(
        r'^theorem (\S+) : ((?:(?!\n\n).)*?) :=\s*(?:by\s*)?decide \+kernel$', text, re.M | re.S)}
    # SDefense: 120 blocks and five checks.
    ks = kernel(s_text)
    expected = {**S_BLOCKS, **{n: norm(s) for n, s in S_CHECKS.items()}}
    require(ks == expected, 'SDefense kernel checks differ: ' + ', '.join(sorted(set(ks) ^ set(expected)) or
                                                                         [n for n in ks if ks[n] != expected.get(n)]))
    require(s_text.count('decide +kernel') == len(expected), 'decide +kernel outside the checks in SDefense')
    # StrongHuman: per Black triple, transCheck (120) and the tally of each turn (240); three checks.
    kh = kernel(h_text)
    totals = [0, 0, 0]
    for w in WORDS:
        require(kh.pop('t_' + w, None) == H_TRANS['t_' + w], 'StrongHuman block differs: t_' + w)
        for tu in ('first', 'second'):
            m = H_TALLY.match(kh.pop('k_' + w + '_' + tu, ''))
            require(m is not None and ''.join(m.groups()[0:3]) == w and m.group(4) == tu,
                    'StrongHuman block differs: k_' + w + '_' + tu)
            tally = [int(v) for v in m.groups()[4:7]]
            require(sum(tally) == 35, 'A Black triple has 35 live boards per turn: k_' + w + '_' + tu)
            totals = [x + y for x, y in zip(totals, tally)]
    require(kh == {n: norm(s) for n, s in H_CHECKS.items()}, 'StrongHuman kernel checks differ: ' +
            ', '.join(sorted(set(kh) ^ set(H_CHECKS))))
    require(h_text.count('decide +kernel') == 360 + len(H_CHECKS), 'decide +kernel outside the checks in StrongHuman')
    chapter = (ROOT / CHAPTER).read_text(encoding='utf-8')
    m = re.search(r'^\| 5절 DS1–DS10 \| .*?의 ((?:DS\d\d, )+DS\d\d) \|$', chapter, re.M)
    require(m is not None, 'The DN-S order of DS1–DS10 is missing in section 10')
    order = [int(n) - 1 for n in re.findall(r'DS(\d\d)', m.group(1))]
    require(sorted(order) == list(range(10)) and
            '[' + ', '.join(map(str, order)) + '].filterMap' in FIXTURES['old_names'][1],
            'The old_names fixture does not read DN-S in the order of section 10')
    total = counts_table(chapter)
    require(totals == total[1:] and total[0] == 8400, 'The block tallies do not add up to the chapter counts')
    require('(RBaseGates.blackWords.map fun w => cW (CellSet.ofList w)).sum = ' + str(total[1]) in norm(h_text) and
            '(RBaseGates.blackWords.map fun w => cL (CellSet.ofList w)).sum = ' + str(total[2]) in norm(h_text) and
            '(RBaseGates.blackWords.map fun w => cZ (CellSet.ofList w)).sum = ' + str(total[3]) in norm(h_text),
            'The sums are not the chapter counts')
    for text, statements, label in ((s_text, S_STATEMENTS, 'SDefense'), (h_text, H_STATEMENTS, 'StrongHuman')):
        for name, value in statements.items():
            require(statement(text, name) == norm(value), 'Statement differs in ' + label + ': ' + name)
    for text, main, defs, label in ((s_text, S_MAIN, S_DEFS, 'SDefense'), (h_text, H_MAIN, H_DEFS, 'StrongHuman')):
        theorems, found = declared(text)
        require(theorems == main, label + ' theorem list differs: ' + ', '.join(sorted(theorems ^ main)))
        require(found == defs, label + ' definition list differs: ' + ', '.join(sorted(found ^ defs)))
    for line in S_DEFINITIONS:
        require(definition(s_text, line.split(' :')[0] + ' ') == norm(line), 'Definition differs: ' + line[:40])
    for line in H_DEFINITIONS:
        require(definition(h_text, line.split(' :')[0] + ' ') == norm(line), 'Definition differs: ' + line[:40])
    # 2.2: the SP rule is RStartCentral.spRule with exactly the bej line changed, and the nine shapes are its words.
    old = rule_lines(bare_source('formal/Abalone/RStartCentral.lean'), 'spRule')
    new = rule_lines(s_text, 'spRule')
    require(len(old) == len(new) == 10, 'The SP rule does not have nine shapes')
    changed = [i for i, (x, y) in enumerate(zip(old, new)) if x != y]
    require([(old[i], new[i]) for i in changed] == [(
        'if isWord bl [b,e,j] then some (go [b,e] [e,h])',
        'if isWord bl [b,e,j] then some (if isWord gr [c,f,g] then go [e] [a] else go [b,e] [e,h])')],
        'The SP rule differs from the previous chapter in other lines than bej')
    words = [w.replace(',', '') for w in re.findall(r'if isWord bl \[(\w,\w,\w)\]', ' '.join(new))]
    shapes = re.search(r'def nineShapes : List \(List Cell10\) :=\s*\[(.*?)\]\n', s_text, re.S).group(1)
    require(words == [w.replace(',', '') for w in re.findall(r'\[(\w,\w,\w)\]', shapes)], 'nineShapes are not the rule words')
    require(re.search(r'^\| bej \| be→eh \| \*\*회색이 cfg이면 e→a\.\*\* 아니면 be→eh \|$', chapter, re.M),
            'The chapter does not state the changed line')
    require('| some fr => playIn fr braceRule x' in s_text and '| some fr => playIn fr spRule x' in s_text and
            'match frameOf sevenShapes x.black with' in s_text and 'match frameOf nineShapes x.black with' in s_text,
            'sMove is not BR3 in the d-frame, else SP in the e-frame')
    # The chapter's tables are the module's rows (order and move labels included).
    ct, lt = chapter_tables(chapter), lean_tables(s_text)
    for name in lt:
        require(ct[name] == lt[name], 'The chapter and the module differ in ' + name)
    # 9.3: the fixtures' seven answers are the chapter's table.
    require(start_table(chapter) == START_ROWS, 'The 9.3 table and the fixture rows differ')
    # Every Lean name of the chapter's section 12 is a declaration of the two modules or of a module they use,
    # or the name of an actual module.
    sec = chapter[chapter.index('## 12. Lean'):]
    named = set(re.findall(r'`([A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*)`', sec))
    modules = {p.relative_to(FORMAL).with_suffix('').as_posix().replace('/', '.')
               for p in FORMAL.rglob('*.lean') if '.lake' not in p.parts}
    modules |= {m.split('.', 1)[1] for m in modules if m.startswith('Abalone.')}
    s_decl, h_decl = (set().union(*declared(x)) for x in (s_text, h_text))
    decls = {'': s_decl | h_decl, 'SDefense': s_decl, 'StrongHuman': h_decl}
    for space in ('EBDefense', 'RBaseGates', 'RSource', 'RMemory', 'Rules', 'CenterWin', 'ColorSwap',
                  'RColorNonloss', 'ImmediateWin', 'RStartCentral', 'RStartOuter', 'StrongSolution',
                  'StructuralClasses', 'StructuralChapter', 'StructuralProse', 'StructuralSDefense', 'StructuralWin'):
        decls[space] = set().union(*declared(bare_source('formal/Abalone/' + space + '.lean')))
    decls['RWhole'] = set().union(*declared(bare_source('formal/Abalone/RWholeComplete.lean')))
    decls['AbstractGame'] = set().union(*(set().union(*declared(p.read_text(encoding='utf-8')))
                                          for p in (FORMAL / 'AbstractGame').glob('*.lean')))
    decls['DrawClosure'] = set().union(*declared((FORMAL / 'AbstractGame/DrawClosure.lean').read_text(encoding='utf-8')))

    def known(n):
        if n in modules or n in decls['']:
            return True
        space, _, last = n.rpartition('.')
        return any(last in v for k, v in decls.items() if k) if not space else last in decls.get(space, set())
    unknown = sorted(n for n in named if not known(n))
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
    expected = {'Abalone.SDefense.' + n for n in S_MAIN} | {'Abalone.StrongHuman.' + n for n in H_MAIN}
    require(expected <= set(reports), 'Theorems without a report: ' + ', '.join(sorted(expected - set(reports))))
    generated = re.compile(r'^(_private\.Abalone\.(SDefense|StrongHuman)\.0\.)?Abalone\.(SDefense|StrongHuman)\.[\w.]+?'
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
                        help='stop before the kernel replay of the modules; the record says PASS_WITHOUT_REPLAY')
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
        print('PASS: no forbidden name or shortcut / imports / pinned files unchanged / 125 + 363 kernel checks / '
              'block tallies add up to the chapter counts / statements / theorem and definition lists / the SP '
              'rule differs from RStartCentral.spRule only in the bej line / the chapter tables are the rows / '
              'the 9.3 table / the DS order of section 10 / chapter names')
        return
    lake = shutil.which(args.lake)
    require(lake is not None, 'Lake not found; provide --lake with its executable path')
    lake = str(Path(lake).resolve())
    names = ['formal/lakefile.toml', 'formal/lean-toolchain', 'formal/lake-manifest.json', CHAPTER,
             'verification/s_strong/check.py', 'verification/s_strong/fixtures.py',
             'verification/s_strong/deps.lean', 'extensions/v3/code/io_utils.py']
    names += [p.relative_to(ROOT).as_posix() for p in sorted(FORMAL.rglob('*.lean')) if '.lake' not in p.parts]
    before = {n: sha(ROOT / n) for n in names}
    out.mkdir(parents=True)
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), lake_executable=lake,
                  source_sha256=before, commands=[],
                  scope='S and the strong solution (proofs_v2/S_STRONG_SOLUTION.ko.md). Abalone.SDefense: S-DIRECT '
                        'with the one changed SP line, SQ3, H_L and H_W, DN-S, checked by the kernel on every live '
                        'board (120 blocks). Abalone.StrongHuman: the structural W and L of the five classes, Theorem '
                        'WL (15 / 14 plies), DN, the stay in Z and Theorem Z, the strong solution, the transitions and '
                        'the counts checked by the kernel on every live board (120 and 240 blocks), the standard '
                        'start, the old definition of '
                        'L_E. All moves of the other side come from Rules.successors; W0, W1, the base and the gates '
                        'from RBaseGates; E and B from EBDefense.',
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
    run('strict-build', ['build', 'Abalone.StrongHuman', 'Abalone.StrongSolution', 'Abalone.StructuralSDefense',
                         'Abalone.StructuralClassBridge', 'Abalone.StructuralProse', 'Abalone.RStartCentral'])
    reports, controls = check_reports(run('dependencies-and-axioms', ['env', 'lean', '-DautoImplicit=false',
                                                                      str(HERE / 'deps.lean')]))
    for label, (expected, text, reason) in FIXTURES.items():
        fixture = out / (label.replace(':', '_') + '.lean')
        fixture.write_text(text, encoding='utf8', newline='\n')
        run('fixture:' + label, ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
            '--root=' + str(out), str(fixture)], expected, reason, fixture)
    if not args.skip_replay:
        run('kernel-replay-SDefense', ['env', 'leanchecker', 'Abalone.SDefense'])
        run('kernel-replay-StrongHuman', ['env', 'leanchecker', 'Abalone.StrongHuman'])
    require(before == {n: sha(ROOT / n) for n in names}, 'Checked input changed')
    report.update(status='PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS', exit_code=0, input_bytes_unchanged=True,
                  kernel_replay='NOT_RUN' if args.skip_replay else 'PASS (modules Abalone.SDefense, Abalone.StrongHuman)',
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
          ('' if args.skip_replay else ' / kernel replay of the modules'))


if __name__ == '__main__':
    main()
