"""Strict build, axiom audit, dependency check, fixtures and kernel replay for empty centres and one centre.

Runs the pinned Lake on formal/ without rewriting any input. `Abalone.EBDefense` is the Lean side of
proofs_v2/EB_DEFENSE.ko.md: one move per board from the chapter's tables and rules, checks that are sound
for every table (`winWith_sound`, `nonloss_move`, `nonloss_all`), and the kernel's evaluation of them on
the chapter's boards and on every live board (120 blocks, one per Black triple). Every theorem of the
module must use only the standard axioms, stay inside the previous unit's modules and the colour swap
(`ColorSwap`, `RColorNonloss` without its R theorem), and reach none of R's starts, R's non-loss, the
strong solution, the level tables or the old E and B proofs. The old proofs (`StructuralDNB.dn_b`,
`StructuralEDirect.e_exit`) are the controls: the same report must flag them through constants and
modules other than their own. Since 2026-11-30 formal/Abalone.lean imports the module
(verification/v2_library); the build still names it.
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
from fixtures import FIXTURES

MODULE = 'formal/Abalone/EBDefense.lean'
MODULE_SHA = '10d9a67ad7173e95bc0f538ebdf62ad03b9f8f833c6b505aaab268060bfafd9a'
CHAPTER = 'proofs_v2/EB_DEFENSE.ko.md'
CHAPTER_SHA = '94419433c0e5aec0bfee16e78f853d4b9492ff4e0707f315f03884ecc5684467'  # the whole chapter
# Files this unit must not change: the previous units as committed, the old E and B proofs, the library root.
UPSTREAM = {
    'formal/Abalone/RBaseGates.lean': '3e973e795893b1347123777757366bcabc9e080964126d4f79c1b9b9734e887f',
    'proofs_v2/R_BRACE_AND_GATES.ko.md': '3f724862eabf62591bace684801a77b023a02958ead07027e46fd8abb41e5350',
    'proofs_v2/R_START_ENTRIES.ko.md': '563160ea10a0e89d57cacf3980f2309f4f8895fd75bf33ee2fb5397594a04510',
    'formal/Abalone/RStartCentral.lean': '3add2c734550b248b7dddde9cae55ed34077a6f939705fb31cabd4e7613817e3',
    'formal/Abalone/RStartOuter.lean': 'da89497b4d924ff9d8324513bb056de928fb39b2e531ba187666584e786ee19b',
    'formal/Abalone/LowerHuman.lean': '7999bdbd0df9929fbeb04031b5ee806045c8da5a39fb6dec0045141d743e4e89',
    'proofs_v2/DISTANCE_LOWER.ko.md': 'fbfeb06e4685bd0bded818c09475a5472c26e592aad1589b1ee7e2aa8fc85c2c',
    'formal/Abalone/StructuralEDirect.lean': '7e7ab2714923f3f9294f5a465305766fe5f332c58791c5a54213541504e8a412',
    'formal/Abalone/StructuralDNB.lean': '2dd90810ca07ae3d50707d73154dd2ae47b5d05c72d08762e5058e02d0bbb122',
    'formal/Abalone.lean': 'e9ab018d61c201f505aa249225721e80effc1f63f3ba83f6ed87a68fcb967921',
}
# Every file below proofs/ (79 files: the chapters and their indexes), as one digest of paths and contents.
PROOFS_SHA = '35696a35c2cafb3a835392c143f3fcfce72f483dda8809feaae320aad61e1d12'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
# The previous unit's modules, the colour swap, the rule equivalence and move specification the colour
# swap rests on (reached through ImmediateWin.immediate_winWithin_one), and this module.
MODULES = {
    'Abalone.RGeometry', 'Abalone.Rules', 'Abalone.RMemory', 'Abalone.RSource', 'Abalone.XBaseGeometry',
    'Abalone.ImmediateCertificate', 'Abalone.ImmediateWin', 'Abalone.CenterCertificate', 'Abalone.CenterWin',
    'Abalone.RBaseGates', 'Abalone.ColorSwap', 'Abalone.RColorNonloss', 'Abalone.RuleEquivalence',
    'Abalone.MoveSpec', 'Abalone.MoveSpecAction', 'Abalone.MoveSpecGeometry', 'Abalone.MoveSpecOperations',
    'Abalone.RawGeometry', 'Abalone.RawPreservation', 'Abalone.RawValidity', 'Abalone.EBDefense',
}
FORBIDDEN_MODULES = {
    'Abalone.RWholeComplete', 'Abalone.RWholeHandoff', 'Abalone.RBaseNonloss', 'Abalone.RGame',
    'Abalone.RSourceCheck', 'Abalone.RSourceTable', 'Abalone.RStartCentral', 'Abalone.RStartOuter',
    'Abalone.UpperSearch', 'Abalone.SearchSolution', 'Abalone.LevelTable', 'Abalone.LevelCheck',
    'Abalone.DistanceTable', 'Abalone.StrongSolution', 'Abalone.StructuralNamed', 'Abalone.StructuralWin',
    'Abalone.StructuralChapter', 'Abalone.StructuralChapterTable', 'Abalone.StructuralClasses',
    'Abalone.StructuralArgument', 'Abalone.StructuralDNB', 'Abalone.StructuralEDirect', 'Abalone.BoardSymmetry',
    'Abalone.LowerHuman', 'Abalone.LowerDodge', 'Abalone.LowerPrincipal',
}
IMPORTS = ['Abalone.RBaseGates', 'AbstractGame.WinTail', 'AbstractGame.Composition']
WORDS = [''.join(t) for t in itertools.combinations('abcdefghij', 3)]
BLOCKS = {'k_' + w: 'RBaseGates.rowAll allCheck (CellSet.ofList [' + ','.join(w) + ']) = true' for w in WORDS}
CHECKS = {
    'q_check': 'qBoards.all (fun x => Rules.liveBoard x && quiet x) = true',
    'ke_check': 'keBoards.all (fun x => Rules.liveBoard x && winWith .second keMoves 5 x) = true',
    'hl_check': 'winWith .second keMoves 3 (board [a,c,e] [f,g,j] .first) = true',
    'bx_check': '(bxWins.all (fun x => Rules.liveBoard x && winWith .first bxMoves 4 x) && '
                'bx7Boards.all (fun x => Rules.liveBoard x && x.turn == .first && quiet x)) = true',
    'nine_check': 'nineBoards.all (fun x => Rules.liveBoard x && x.turn == .first && '
                  'blackAnswer nineMoves x && (RSource.targets x).all fun z => Rules.liveBoard z && '
                  'grayAnswer nineGray z) = true',
    'candidates_exact': 'candidates.all (fun x => isB x && !RMemory.immediate x && !entry .first x) = true',
    'candidates_split': 'candidates.all (fun x => bxWins.contains x || bx7Boards.contains x || '
                        'nineBoards.contains x) = true',
    'tables_facts': '(keMoves.length == 28 && bxMoves.length == 32 && nineMoves.length == 36 && '
                    'nineGray.length == 52 && keBoards.length == 24 && candidates.length == 64 && '
                    'qBoards.length == 52) = true',
}
MAIN = {'closes_nonloss', 'gray_closes_nonloss', 'no_winner', 'target_move', 'move_target', 'turn_after',
        'nonloss_move', 'nonloss_all', 'w0_nonloss_any', 'blackAnswer_nonloss', 'grayAnswer_nonloss',
        'exit_win', 'winWith_sound', 'quiet_lost', 'check_all', 'all_at', 'e_at', 'ef_at', 't11_at', 'qb_at',
        'q_lost', 'isE_parts', 'e_direct', 'eGood_nonloss', 'e_nonloss', 'ke_lost', 'hl_lost',
        'centersEmpty_swap', 'e_dn', 'isB_parts', 't11', 'bx_won', 'bx7_lost', 'b9', 'q_b', 'b_dn'} \
    | set(CHECKS) | set(BLOCKS)
DEFS = {'Pos', 'board', 'boardsIn', 'blackIn', 'grayIn', 'replyIn', 'closes', 'blackAnswer', 'grayAnswer',
        'safeArrival', 'entry', 'winWith', 'quiet', 'qRows', 'qBoards', 'centersEmpty', 'isE', 'lineShapes',
        'lineRule', 'eeShapes', 'eeRule', 'eShapes', 'eRule', 'playIn', 'eMove', 'eTarget', 'eGood', 'keRows',
        'keBoards', 'inKE', 'keGray', 'keMoves', 'eCheck', 'efCheck', 'isB', 't11Rows', 'candidates',
        't11Check', 'bxRows', 'bxMoves', 'bxWins', 'bx7Boards', 'nineRows', 'nineMoves', 'nineBoards',
        'nineGrayRows', 'nineGray', 'qbCheck', 'allCheck', 'hl'}
# The main theorems' statements (binders and conclusion), whitespace normalised.
STATEMENTS = {
    'e_direct': '(s : Pos) (h : isE s.val = true) : RMemory.immediate s.val = true ∨ inKE s.val = true ∨ '
                'eGood s.val = true',
    'e_nonloss': '(s : Pos) (h : isE s.val = true) (out : inKE s.val = false) : Nonloss Rules.game .first s',
    'ke_lost': '(s : Pos) (h : inKE s.val = true) : ∃ σ : Strategy Rules.game .second, WinWithin σ s 14',
    'hl_lost': ': ∃ σ : Strategy Rules.game .second, WinWithin σ hl 12',
    'e_dn': '(p ℓ : Pos) (h : isE p.val = true) (legal : Rules.game.Move p ℓ) (wait : centersEmpty ℓ.val = true) '
            '(win : FiniteWin Rules.game .first ℓ) : RMemory.immediate p.val = true',
    't11': '(s : Pos) (h : isB s.val = true) : RMemory.immediate s.val = true ∨ entry .first s.val = true ∨ '
           'candidates.contains s.val = true',
    'bx_won': '(s : Pos) (h : bxWins.contains s.val = true) : ∃ σ : Strategy Rules.game .first, WinWithin σ s 13',
    'bx7_lost': '(s : Pos) (h : bx7Boards.contains s.val = true) : ∃ σ : Strategy Rules.game .second, '
                'WinWithin σ s 10',
    'b9': '(s : Pos) (h : nineBoards.contains s.val = true) : Nonloss Rules.game .first s ∧ '
          'Nonloss Rules.game .second s',
    'q_b': '(s : Pos) (h : isB s.val = true) (q : quiet s.val = true) : bx7Boards.contains s.val = true',
    'b_dn': '(p ℓ : Pos) (h : isB p.val = true) (legal : Rules.game.Move p ℓ) (win : FiniteWin Rules.game .first ℓ) '
            ': RMemory.immediate p.val = true ∨ entry .first p.val = true ∨ bxWins.contains p.val = true',
    'quiet_lost': '{s : Pos} (live : Rules.liveBoard s.val = true) (h : quiet s.val = true) : '
                  '∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 10',
    'winWith_sound': '(p : Player) (ms : List (Board × Board)) : ∀ (n : Nat) (s : Pos), '
                     'Rules.liveBoard s.val = true → winWith p ms n s.val = true → '
                     '∃ σ : Strategy Rules.game p, WinWithin σ s (n + 9)',
}
# The constants of RSource the theorems may reach: the actual moves and what they are built from (set from
# the dependency report; R's starts are not among them).
RSOURCE = {'Abalone.RSource.targets', 'Abalone.RSource.targets._proof_1', 'Abalone.RSource.mem_targets_iff',
           'Abalone.RSource.mem_targets_iff._simp_1_2', 'Abalone.RSource.mem_targets_iff._simp_1_3'}
CONTROLS = {'Abalone.StructuralDNB.dn_b', 'Abalone.StructuralEDirect.e_exit'}
# What the controls must be caught by, besides themselves and their own modules.
CONTROL_HITS = {'Abalone.RColorNonloss.protected_nonloss', 'Abalone.RSource.protectedSource',
                'Abalone.RSource.Source', 'Abalone.RSource.admitted', 'Abalone.RWhole.nonloss',
                'Abalone.StructuralWin.W', 'Abalone.StructuralWin.L'}
CONTROL_MODULES = {'Abalone.RBaseNonloss', 'Abalone.RGame', 'Abalone.RWholeComplete', 'Abalone.RWholeHandoff',
                   'Abalone.StrongSolution', 'Abalone.StructuralArgument', 'Abalone.StructuralChapter',
                   'Abalone.StructuralClasses', 'Abalone.StructuralWin'}
FIXTURE_COUNTS = (4, 19)  # positive entries, false claims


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
    defs = set(re.findall(r'^(?:noncomputable )?(?:def|abbrev|structure) (\S+)', text, re.M))
    return theorems, defs


def norm(s):
    return ' '.join(s.split())


def statement(text, name):
    m = re.search(r'^theorem ' + re.escape(name) + r'\b(.*?)(?: :=|\n  \|)', text, re.M | re.S)
    return norm(m.group(1)) if m else None


# ---- the chapter's tables and the module's rows ------------------------------------------------------

def lean_list(text, name, arity):
    body = text[text.index('def ' + name + ' :'):]
    body = body[:body.index('\n\n')]
    cells = r'\[(\w(?:,\w)*)\]'
    pattern = r'\(' + ', '.join([cells] * arity) + (r', \.(first|second)' if name == 'qRows' else '') + r'\)'
    return [tuple(''.join(x.split(',')) if i < arity else x for i, x in enumerate(r))
            for r in re.findall(pattern, body)]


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
    # 1: the thirteen Q.
    q = section(chapter, '| Q | 쓰는 곳 | 수 |', '\n\n')
    t['q'] = [(b, g, {'흑': 'first', '회': 'second'}[s]) for b, g, s in
              re.findall(r'`([a-j]{3})/([a-j]{3});(흑|회)`', q)]
    # 2.4: the six of K_E, the centre escape and Gray's reply; H_L's a→d and fj→bf.
    ke = section(chapter, '| | 흑/회색 | v를 남기는 수', '\n\n')
    rows = re.findall(r'^\| EL(\d) \| ([a-j]{3})/([a-j]{3}) \| [^|]+ \| [^|]+ \| ([a-j]{1,2})→([a-j]{1,2}) → '
                      r'([a-j]{1,2})→([a-j]{1,2}) → `([a-j]{3})/([a-j]{3});흑` (Q|H_L) \|$', ke, re.M)
    require([int(r[0]) for r in rows] == [1, 2, 3, 4, 5, 6], 'The K_E table does not have EL1–EL6')
    t['keRows'] = [(b, g) for _, b, g, *_ in rows]
    gray = []
    for _, b, g, s1, d1, s2, d2, ab, ag, _ in rows:
        b2 = moved(b, s1, d1)
        require(b2 == ab and moved(g, s2, d2) == ag, 'K_E row does not fit: ' + b + '/' + g)
        gray.append((b2, g, ag))
    hl = section(chapter, '**H_L `ace/fgj;흑`**', '`cde/bfg;흑` (H_L 뒤)')
    m = re.search(r'^\| a→d \| fj→bf → `([a-j]{3})/([a-j]{3});흑` Q \|$', hl, re.M)
    require(m is not None, 'H_L row missing')
    b2 = moved('ace', 'a', 'd')
    require((b2, moved('fgj', 'fj', 'bf')) == (m.group(1), m.group(2)), 'H_L row does not fit')
    gray.append((b2, 'fgj', m.group(2)))
    t['keGray'] = gray
    # 3.1: the sixteen candidates.
    c = section(chapter, '**열여섯 꼴.**', 'BX5–BX7은 옛 이름')
    c = re.sub(r'\(상하 사본 `[a-j/]+`\)', '', c)
    t['t11Rows'] = [(b, g) for line in c.splitlines() if line.startswith('| a, ')
                    for b, g in re.findall(r'`([a-j]{3})/([a-j]{3})`', line.split('|')[2])]
    # 3.2: Black's table.
    bx = section(chapter, '| | 흑 차례 | 흑 수 | 도착 | 회색의 남는 응수 → 흑 |', '\n\n')
    first, second = [], []
    for k, b, g, s1, d1, ab, ag, rest in re.findall(
            r'^\| BX(\d) \| ([a-j]{3})/([a-j]{3}) \| ([a-j]{1,2})→([a-j]{1,2}) \| `([a-j]{3})/([a-j]{3});회`[^|]*\| '
            r'([^|\n]*)\|$', bx, re.M):
        require(moved(b, s1, d1) == ab and ag == g, 'BX row does not fit: BX' + k)
        first.append((b, g, ab))
        m = re.match(r'\s*([a-j]{1,2})→([a-j]{1,2}) → ([a-j]{1,2})→([a-j]{1,2}) → `([a-j]{3})/([a-j]{3});회` Q', rest)
        if m:
            g2 = moved(g, m.group(1), m.group(2))
            require(moved(ab, m.group(3), m.group(4)) == m.group(5) and g2 == m.group(6),
                    'BX second move does not fit: BX' + k)
            second.append((ab, g2, m.group(5)))
    require(re.search(r'^\| BX7 \| beh/dij \| \(흑 차례 자체가 Q\) \| \| \|$', bx, re.M), 'BX7 row missing')
    t['bxRows'] = first + second
    # 3.3: Black's nine and Gray's thirteen.
    nine = section(chapter, '| 후보 | 흑 수 | 도착 | 닫힘 | 확인 |', '\n\n')
    rows = re.findall(r'^\| ([a-j]{3})/([a-j]{3}) \| ([a-j]{1,2})→([a-j]{1,2}) \| `([a-j]{3})/([a-j]{3});회` \|',
                      nine, re.M)
    for b, g, s1, d1, ab, ag in rows:
        require(moved(b, s1, d1) == ab and ag == g, 'Nine row does not fit: ' + b + '/' + g)
    t['nineRows'] = [(b, g, ab) for b, g, _, _, ab, _ in rows]
    gr = section(chapter, '| 도착(회색 차례) | 회색 수 | 흑 차례 | 색교환하고 틀을 맞춘 이름 |', '\n\n')
    rows = re.findall(r'^\| `([a-j]{3})/([a-j]{3})` \| ([a-j]{1,2})→([a-j]{1,2}) \| `([a-j]{3})/([a-j]{3});흑` \|',
                      gr, re.M)
    for b, g, s1, d1, ab, ag in rows:
        require(ab == b and moved(g, s1, d1) == ag, 'Gray row does not fit: ' + b + '/' + g)
    t['nineGrayRows'] = [(b, g, ag) for b, g, _, _, _, ag in rows]
    return t


def lean_tables(text):
    t = {name: lean_list(text, name, arity) for name, arity in
         [('keRows', 2), ('keGray', 3), ('t11Rows', 2), ('bxRows', 3), ('nineRows', 3), ('nineGrayRows', 3)]}
    t['q'] = lean_list(text, 'qRows', 2)
    return t


def ee_lines(text, name):
    body = text[text.index('def ' + name + ' (bl gr : CellSet)'):]
    body = body[:body.index('\n\n')]
    return [norm(x) for x in re.split(r'\n  else ', body.split('\n', 2)[2])]


def static_checks():
    if MODULE_SHA is not None:
        require(sha(ROOT / MODULE) == MODULE_SHA, 'EBDefense changed; review it and update MODULE_SHA')
    if CHAPTER_SHA is not None:
        require(sha(ROOT / CHAPTER) == CHAPTER_SHA, 'The chapter changed; review it and update CHAPTER_SHA')
    for name, value in UPSTREAM.items():
        require(sha(ROOT / name) == value, 'A file this unit must not change has changed: ' + name)
    require(proofs_digest() == (79, PROOFS_SHA), 'proofs/ changed')
    text = bare_source(MODULE)
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b'
                           r'|debug\.skipKernelTC')
    require(forbidden.search(text) is None, 'Forbidden proof shortcut')
    for name in ('admitted', 'protectedSource', 'RSource.Source', 'protected_nonloss', 'RWhole', 'RStart',
                 'StrongSolution', 'Structural', 'LowerHuman', 'LowerDodge', 'LowerPrincipal', 'LevelCheck',
                 'LevelTable', 'DistanceTable', 'UpperSearch', 'SearchSolution', 'BoardSymmetry'):
        require(name not in text, 'The module names ' + name)
    require(re.findall(r'^import (\S+)', text, re.M) == IMPORTS, 'Unexpected imports')
    kernel = {n: norm(s) for n, s in re.findall(
        r'^theorem (\S+) : ((?:(?!\n\n).)*?) :=\s*(?:by\s*)?decide \+kernel$', text, re.M | re.S)}
    expected = {**BLOCKS, **{n: norm(s) for n, s in CHECKS.items()}}
    require(kernel == expected, 'The kernel checks differ: ' + ', '.join(sorted(set(kernel) ^ set(expected)) or
                                                                         [n for n in kernel if kernel[n] != expected.get(n)]))
    require(text.count('decide +kernel') == len(expected), 'decide +kernel outside the checks')
    for name, value in STATEMENTS.items():
        require(statement(text, name) == norm(value), 'Statement differs: ' + name)
    theorems, defs = declared(text)
    require(theorems == MAIN, 'Theorem list differs: ' + ', '.join(sorted(theorems ^ MAIN)))
    require(defs == DEFS, 'Definition list differs: ' + ', '.join(sorted(defs ^ DEFS)))
    require('def allCheck (x : Board) : Bool := eCheck x && efCheck x && t11Check x && qbCheck x' in text and
            'def keMoves : List (Board × Board) := grayIn Frame4.all keGray' in text and
            'def bxMoves : List (Board × Board) := blackIn Frame4.all bxRows' in text and
            'def nineMoves : List (Board × Board) := blackIn Frame4.all nineRows' in text and
            'def nineGray : List (Board × Board) := grayIn Frame4.all nineGrayRows' in text and
            'def candidates : List Board := boardsIn Frame4.all t11Rows .first' in text and
            'def keBoards : List Board := boardsIn Frame4.all keRows .first' in text, 'The chapter tables are not used')
    # 2.2: the two exceptions of the row-pair rule.
    require("if isWord bl [a,b,h] && isWord gr [d,i,j] then go [h] [e]" in text and
            "else if isWord bl [a,b,j] && isWord gr [g,h,i] then go [j] [f]" in text and
            "else go [a,b] [e,f]" in text, 'The row-pair rule is not the chapter rule')
    # 2.3: the EE rule is the previous chapter's (RStartOuter.eeRule) with exactly the cdj and adh lines changed.
    old = ee_lines(bare_source('formal/Abalone/RStartOuter.lean'), 'eeRule')
    new = ee_lines(text, 'eeRule')
    require(len(old) == len(new) == 12, 'The EE rule does not have eleven shapes')
    changed = [i for i, (x, y) in enumerate(zip(old, new)) if x != y]
    require([new[i] for i in changed] == [
        'if isWord bl [c,d,j] then some (if gr.has a && gr.has b then go [c] [f] else go [j] [f])',
        'if isWord bl [a,d,h] then some (if W [b,g,j] || (gr.has b && gr.has c) then go [a] [e] else go [h] [e])'],
        'The EE rule differs from the previous chapter in other lines than cdj and adh')
    # The chapter's tables are the module's rows (order and move labels included).
    chapter = (ROOT / CHAPTER).read_text(encoding='utf-8')
    ct, lt = chapter_tables(chapter), lean_tables(text)
    for name in lt:
        require(ct[name] == lt[name], 'The chapter and the module differ in ' + name)
    require([len(lt[n]) for n in ('keRows', 'keGray', 't11Rows', 'bxRows', 'nineRows', 'nineGrayRows', 'q')]
            == [6, 7, 16, 8, 9, 13, 13], 'Unexpected table sizes')
    # Every Lean name of the chapter's section 7 is a declaration of the module or of a module it uses, or
    # the name of an actual module.
    sec = chapter[chapter.index('## 7. Lean'):]
    named = set(re.findall(r'`([A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*)`', sec))
    modules = {p.relative_to(FORMAL).with_suffix('').as_posix().replace('/', '.')
               for p in FORMAL.rglob('*.lean') if '.lake' not in p.parts}
    modules |= {m.split('.', 1)[1] for m in modules if m.startswith('Abalone.')}
    decls = {'': defs | theorems}
    for space in ('RBaseGates', 'RSource', 'RMemory', 'Rules', 'CenterWin', 'ColorSwap', 'RColorNonloss',
                  'ImmediateWin', 'RStartOuter', 'RStartCentral', 'StructuralEDirect', 'StructuralDNB'):
        decls[space] = set().union(*declared(bare_source('formal/Abalone/' + space + '.lean')))
    decls['RWhole'] = set().union(*declared(bare_source('formal/Abalone/RWholeComplete.lean')))

    decls['AbstractGame'] = set().union(*(set().union(*declared(p.read_text(encoding='utf-8')))
                                          for p in (FORMAL / 'AbstractGame').glob('*.lean')))
    decls['Board'] = set().union(*declared(bare_source('formal/Abalone/RGeometry.lean')))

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
        require(CONTROL_HITS <= rep[0] and CONTROL_MODULES <= rep[1] - {own}, 'The control was not flagged: ' + name)
    expected = {'Abalone.EBDefense.' + n for n in MAIN}
    require(expected <= set(reports), 'Theorems without a report: ' + ', '.join(sorted(expected - set(reports))))
    generated = re.compile(r'^(_private\.Abalone\.EBDefense\.0\.)?Abalone\.EBDefense\.[\w.]+?'
                           r'(\._(proof|simp)_[\d_]+|\.eq_\d+|\.eq_def|\.match_\d+\.eq_\d+|\.induct)$')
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
        print('PASS: no forbidden name or shortcut / imports / pinned files unchanged / 128 kernel checks / '
              'statements / theorem and definition lists / row-pair and EE rules / the chapter tables are the rows '
              '/ chapter names')
        return
    lake = shutil.which(args.lake)
    require(lake is not None, 'Lake not found; provide --lake with its executable path')
    lake = str(Path(lake).resolve())
    names = ['formal/lakefile.toml', 'formal/lean-toolchain', 'formal/lake-manifest.json', CHAPTER,
             'verification/eb_defense/check.py', 'verification/eb_defense/fixtures.py',
             'verification/eb_defense/deps.lean', 'extensions/v3/code/io_utils.py']
    names += [p.relative_to(ROOT).as_posix() for p in sorted(FORMAL.rglob('*.lean')) if '.lake' not in p.parts]
    before = {n: sha(ROOT / n) for n in names}
    out.mkdir(parents=True)
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), lake_executable=lake,
                  source_sha256=before, commands=[],
                  scope='Empty centres and one centre (proofs_v2/EB_DEFENSE.ko.md) in Abalone.EBDefense: Lemma Q, '
                        'E-DIRECT, K_E and H_L, Lemma EF and E-DN, Theorem 11, BX1–BX7, B9, Q_B and B-DN. The checks '
                        'are sound for every table; the kernel evaluates them with the chapter tables in four frames '
                        'on the chapter boards and on every live board (120 blocks), with all moves of the other side '
                        'taken from Rules.successors and W0, W1, the base and the gates from RBaseGates.',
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
    run('strict-build', ['build', 'Abalone.EBDefense', 'Abalone.StructuralEDirect', 'Abalone.RStartOuter'])
    reports, controls = check_reports(run('dependencies-and-axioms', ['env', 'lean', '-DautoImplicit=false',
                                                                      str(HERE / 'deps.lean')]))
    for label, (expected, text, reason) in FIXTURES.items():
        fixture = out / (label.replace(':', '_') + '.lean')
        fixture.write_text(text, encoding='utf8', newline='\n')
        run('fixture:' + label, ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
            '--root=' + str(out), str(fixture)], expected, reason, fixture)
    if not args.skip_replay:
        run('kernel-replay-EBDefense', ['env', 'leanchecker', 'Abalone.EBDefense'])
    require(before == {n: sha(ROOT / n) for n in names}, 'Checked input changed')
    report.update(status='PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS', exit_code=0, input_bytes_unchanged=True,
                  kernel_replay='NOT_RUN' if args.skip_replay else 'PASS (module Abalone.EBDefense)',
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
