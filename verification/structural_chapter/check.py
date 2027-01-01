"""Unit check of the DB-G chapter's Lean statements.

Static part, always: the chapter is the pinned text, the generated table and family
files are byte identical to the generator's output, the start and arrival of each row in Lean
are the chapter's, the two hand-written modules are the pinned text (hash), and the imports are
exactly the allowed list, without the distance certificate or the machine-found claims. Tampered inputs must be refused. --static-only
stops there. Otherwise: version, strict build, axiom audit, fixtures and replay of both libraries.
"""
from pathlib import Path
import argparse
import hashlib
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
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from extensions.v3.code.io_utils import guard_output_directory
from fixtures import FIXTURES
import generate

UNIT_FILES = ['formal/Abalone/StructuralChapterTable.lean', 'formal/Abalone/StructuralChapterCheck.lean',
              'formal/Abalone/StructuralChapterFamilies.lean', 'formal/Abalone/StructuralChapter.lean']
REQUIRED = {
    'Abalone.StructuralChapter.fam_abc',
    'Abalone.StructuralChapter.fam_abd',
    'Abalone.StructuralChapter.fam_abe',
    'Abalone.StructuralChapter.fam_abf',
    'Abalone.StructuralChapter.fam_abg',
    'Abalone.StructuralChapter.fam_abh',
    'Abalone.StructuralChapter.fam_abi',
    'Abalone.StructuralChapter.fam_abj',
    'Abalone.StructuralChapter.fam_acd',
    'Abalone.StructuralChapter.fam_ace',
    'Abalone.StructuralChapter.fam_acf',
    'Abalone.StructuralChapter.fam_acg',
    'Abalone.StructuralChapter.fam_ach',
    'Abalone.StructuralChapter.fam_aci',
    'Abalone.StructuralChapter.fam_acj',
    'Abalone.StructuralChapter.fam_ade',
    'Abalone.StructuralChapter.fam_adf',
    'Abalone.StructuralChapter.fam_adg',
    'Abalone.StructuralChapter.fam_adh',
    'Abalone.StructuralChapter.fam_adi',
    'Abalone.StructuralChapter.fam_adj',
    'Abalone.StructuralChapter.fam_aef',
    'Abalone.StructuralChapter.fam_aeg',
    'Abalone.StructuralChapter.fam_aeh',
    'Abalone.StructuralChapter.fam_aei',
    'Abalone.StructuralChapter.fam_aej',
    'Abalone.StructuralChapter.fam_afg',
    'Abalone.StructuralChapter.fam_afh',
    'Abalone.StructuralChapter.fam_afi',
    'Abalone.StructuralChapter.fam_afj',
    'Abalone.StructuralChapter.fam_agh',
    'Abalone.StructuralChapter.fam_agi',
    'Abalone.StructuralChapter.fam_agj',
    'Abalone.StructuralChapter.fam_ahi',
    'Abalone.StructuralChapter.fam_ahj',
    'Abalone.StructuralChapter.fam_aij',
    'Abalone.StructuralChapter.fam_bcd',
    'Abalone.StructuralChapter.fam_bce',
    'Abalone.StructuralChapter.fam_bcf',
    'Abalone.StructuralChapter.fam_bcg',
    'Abalone.StructuralChapter.fam_bch',
    'Abalone.StructuralChapter.fam_bci',
    'Abalone.StructuralChapter.fam_bcj',
    'Abalone.StructuralChapter.fam_bde',
    'Abalone.StructuralChapter.fam_bdf',
    'Abalone.StructuralChapter.fam_bdg',
    'Abalone.StructuralChapter.fam_bdh',
    'Abalone.StructuralChapter.fam_bdi',
    'Abalone.StructuralChapter.fam_bdj',
    'Abalone.StructuralChapter.fam_bef',
    'Abalone.StructuralChapter.fam_beg',
    'Abalone.StructuralChapter.fam_beh',
    'Abalone.StructuralChapter.fam_bei',
    'Abalone.StructuralChapter.fam_bej',
    'Abalone.StructuralChapter.fam_bfg',
    'Abalone.StructuralChapter.fam_bfh',
    'Abalone.StructuralChapter.fam_bfi',
    'Abalone.StructuralChapter.fam_bfj',
    'Abalone.StructuralChapter.fam_bgh',
    'Abalone.StructuralChapter.fam_bgi',
    'Abalone.StructuralChapter.fam_bgj',
    'Abalone.StructuralChapter.fam_bhi',
    'Abalone.StructuralChapter.fam_bhj',
    'Abalone.StructuralChapter.fam_bij',
    'Abalone.StructuralChapter.fam_cde',
    'Abalone.StructuralChapter.fam_cdf',
    'Abalone.StructuralChapter.fam_cdg',
    'Abalone.StructuralChapter.fam_cdh',
    'Abalone.StructuralChapter.fam_cdi',
    'Abalone.StructuralChapter.fam_cdj',
    'Abalone.StructuralChapter.fam_cef',
    'Abalone.StructuralChapter.fam_ceg',
    'Abalone.StructuralChapter.fam_ceh',
    'Abalone.StructuralChapter.fam_cei',
    'Abalone.StructuralChapter.fam_cej',
    'Abalone.StructuralChapter.fam_cfg',
    'Abalone.StructuralChapter.fam_cfh',
    'Abalone.StructuralChapter.fam_cfi',
    'Abalone.StructuralChapter.fam_cfj',
    'Abalone.StructuralChapter.fam_cgh',
    'Abalone.StructuralChapter.fam_cgi',
    'Abalone.StructuralChapter.fam_cgj',
    'Abalone.StructuralChapter.fam_chi',
    'Abalone.StructuralChapter.fam_chj',
    'Abalone.StructuralChapter.fam_cij',
    'Abalone.StructuralChapter.fam_def',
    'Abalone.StructuralChapter.fam_deg',
    'Abalone.StructuralChapter.fam_deh',
    'Abalone.StructuralChapter.fam_dei',
    'Abalone.StructuralChapter.fam_dej',
    'Abalone.StructuralChapter.fam_dfg',
    'Abalone.StructuralChapter.fam_dfh',
    'Abalone.StructuralChapter.fam_dfi',
    'Abalone.StructuralChapter.fam_dfj',
    'Abalone.StructuralChapter.fam_dgh',
    'Abalone.StructuralChapter.fam_dgi',
    'Abalone.StructuralChapter.fam_dgj',
    'Abalone.StructuralChapter.fam_dhi',
    'Abalone.StructuralChapter.fam_dhj',
    'Abalone.StructuralChapter.fam_dij',
    'Abalone.StructuralChapter.fam_efg',
    'Abalone.StructuralChapter.fam_efh',
    'Abalone.StructuralChapter.fam_efi',
    'Abalone.StructuralChapter.fam_efj',
    'Abalone.StructuralChapter.fam_egh',
    'Abalone.StructuralChapter.fam_egi',
    'Abalone.StructuralChapter.fam_egj',
    'Abalone.StructuralChapter.fam_ehi',
    'Abalone.StructuralChapter.fam_ehj',
    'Abalone.StructuralChapter.fam_eij',
    'Abalone.StructuralChapter.fam_fgh',
    'Abalone.StructuralChapter.fam_fgi',
    'Abalone.StructuralChapter.fam_fgj',
    'Abalone.StructuralChapter.fam_fhi',
    'Abalone.StructuralChapter.fam_fhj',
    'Abalone.StructuralChapter.fam_fij',
    'Abalone.StructuralChapter.fam_ghi',
    'Abalone.StructuralChapter.fam_ghj',
    'Abalone.StructuralChapter.fam_gij',
    'Abalone.StructuralChapter.fam_hij',
    'Abalone.StructuralChapter.fam_all',
    'Abalone.StructuralChapter.rep_family',
    'Abalone.StructuralChapter.won_up',
    'Abalone.StructuralChapter.table_black',
    'Abalone.StructuralChapter.own_won',
    'Abalone.StructuralChapter.wait_won',
    'Abalone.StructuralChapter.kappa_safe',
    'Abalone.StructuralChapter.turn_of_move',
    'Abalone.StructuralChapter.rep_live',
    'Abalone.StructuralChapter.word_img',
    'Abalone.StructuralChapter.word_pos',
    'Abalone.StructuralChapter.word_swap',
    'Abalone.StructuralChapter.wp_pos',
    'Abalone.StructuralChapter.wp_swap',
    'Abalone.StructuralChapter.step_pos',
    'Abalone.StructuralChapter.step_swap',
    'Abalone.StructuralChapter.step_canonical',
    'Abalone.StructuralChapter.step_all',
    'Abalone.StructuralChapter.scan_ok',
    'Abalone.StructuralChapter.scan_at',
    'Abalone.StructuralChapter.scan_kappa',
    'Abalone.StructuralChapter.scan_c0',
    'Abalone.StructuralChapter.scan_safe',
    'Abalone.StructuralChapter.scan_win',
    'Abalone.StructuralChapter.scan_loss',
    'Abalone.StructuralChapter.scan_noTwo',
    'Abalone.StructuralChapter.scan_c0_kappa',
    'Abalone.StructuralChapter.scan_deep',
    'Abalone.StructuralChapter.fields_zero',
    'Abalone.StructuralChapter.wp_live',
    'Abalone.StructuralChapter.wp_ended',
    'Abalone.StructuralChapter.live_of_fB',
    'Abalone.StructuralChapter.live_of_fQ',
    'Abalone.StructuralChapter.live_of_safe',
    'Abalone.StructuralChapter.live_of_win',
    'Abalone.StructuralChapter.live_of_loss',
    'Abalone.StructuralChapter.safe_wp',
    'Abalone.StructuralChapter.step_parts',
    'Abalone.StructuralChapter.baseLe_iff',
    'Abalone.StructuralChapter.base_nonzero',
    'Abalone.StructuralChapter.concession_iff',
    'Abalone.StructuralChapter.qLe_iff',
    'Abalone.StructuralChapter.entryLe_iff',
    'Abalone.StructuralChapter.kappa_of_safe',
    'Abalone.StructuralChapter.base_won',
    'Abalone.StructuralChapter.q_won',
    'Abalone.StructuralChapter.entry_won',
    'Abalone.StructuralChapter.budget_won',
    'Abalone.StructuralChapter.codeW_iff',
    'Abalone.StructuralChapter.codeL_iff',
    'Abalone.StructuralChapter.win_budget',
    'Abalone.StructuralChapter.loss_budget',
    'Abalone.StructuralChapter.tagged_named',
    'Abalone.StructuralChapter.claims_ok',
    'Abalone.StructuralChapter.claim_at',
    'Abalone.StructuralChapter.win_flag',
    'Abalone.StructuralChapter.loss_flag',
    'Abalone.StructuralChapter.mem_of_tag',
    'Abalone.StructuralChapter.tag_of_mem',
    'Abalone.StructuralChapter.base_odd',
    'Abalone.StructuralChapter.q_le_ten',
    'Abalone.StructuralChapter.entry_le_eleven',
    'Abalone.StructuralChapter.q_ab',
    'Abalone.StructuralChapter.kinds_cover',
    'Abalone.StructuralChapter.slow_c1',
    'Abalone.StructuralChapter.q8',
    'Abalone.StructuralChapter.w9',
    'Abalone.StructuralChapter.w9_won',
    'Abalone.StructuralChapter.win_within',
    'Abalone.StructuralChapter.loss_within',
    'Abalone.StructuralChapter.a_win',
    'Abalone.StructuralChapter.a_loss',
    'Abalone.StructuralChapter.b_loss',
    'Abalone.StructuralChapter.ordinary_win',
    'Abalone.StructuralChapter.ordinary_route',
    'Abalone.StructuralChapter.b_loss_orbit',
    'Abalone.StructuralChapter.s_win',
    'Abalone.StructuralChapter.s_loss',
    'Abalone.StructuralChapter.n_win',
    'Abalone.StructuralChapter.n_loss',
    'Abalone.StructuralChapter.e_win',
    'Abalone.StructuralChapter.e_loss',
    'Abalone.StructuralChapter.dbg_W',
    'Abalone.StructuralChapter.dbg_L',
    'Abalone.StructuralChapter.member_flags',
    'Abalone.StructuralChapter.deep_loss_within',
    'Abalone.StructuralChapter.deep_win_within',
    'Abalone.StructuralChapter.x_star_within',
    'Abalone.StructuralChapter.long_loss_within',
    'Abalone.StructuralChapter.q_star_within',
    'Abalone.StructuralChapter.qp2_is_xstar',
    'Abalone.StructuralChapter.qp1_within',
    'Abalone.StructuralChapter.nx_are_long',
    'Abalone.StructuralChapter.deep_win_enters',
    'Abalone.StructuralChapter.live_of_named',
    'Abalone.StructuralChapter.named_live',
    'Abalone.StructuralChapter.enter_of',
    'Abalone.StructuralChapter.deep_split',
    'Abalone.StructuralChapter.n_deep_orbit',
    'Abalone.StructuralChapter.n_loss_avoids_deep',
    'Abalone.StructuralChapter.n_x_orbit',
    'Abalone.StructuralChapter.e_long_orbit',
    'Abalone.StructuralChapter.s_q_orbit',
    'Abalone.StructuralChapter.rows_member',
    'Abalone.StructuralChapter.qp_ok',
    'Abalone.StructuralChapter.np_ok',
    'Abalone.StructuralChapter.nx_ok',
    'Abalone.StructuralChapter.eb_ok',
    'Abalone.StructuralChapter.qstar_pre',
    'Abalone.StructuralChapter.n_deep_pre',
    'Abalone.StructuralChapter.n_xstar_pre',
    'Abalone.StructuralChapter.e_long_pre',
    'Abalone.StructuralChapter.entry_row',
    'Abalone.StructuralChapter.shallow_ok',
    'Abalone.StructuralChapter.bypass_ok',
    'Abalone.StructuralChapter.six_ok',
    'Abalone.StructuralChapter.six_total',
    'Abalone.StructuralChapter.six_concessions',
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
ROOT_MODULE = 'Abalone.StructuralChapter'
ALLOWED_CLOSURE = [
    'Abalone.BoardImages',
    'Abalone.BoardSymmetry',
    'Abalone.CenterCertificate',
    'Abalone.CenterWin',
    'Abalone.ColorSwap',
    'Abalone.ImmediateCertificate',
    'Abalone.ImmediateWin',
    'Abalone.LevelCheck',
    'Abalone.LevelCorr',
    'Abalone.LevelRep',
    'Abalone.LevelRepFamilies',
    'Abalone.LevelSymmetry',
    'Abalone.LevelTable',
    'Abalone.MoveSpec',
    'Abalone.MoveSpecAction',
    'Abalone.MoveSpecGeometry',
    'Abalone.MoveSpecOperations',
    'Abalone.RBaseAdmission',
    'Abalone.RBaseCertificate',
    'Abalone.RBaseGeometry',
    'Abalone.RBaseNonloss',
    'Abalone.RColorNonloss',
    'Abalone.RControllerCover',
    'Abalone.REntryCertificate',
    'Abalone.REntryGeometry',
    'Abalone.RGame',
    'Abalone.RGateCertificate',
    'Abalone.RGateComplete',
    'Abalone.RGateGeometry',
    'Abalone.RGateHandoff',
    'Abalone.RGeometry',
    'Abalone.RMemory',
    'Abalone.RSource',
    'Abalone.RWholeComplete',
    'Abalone.RWholeHandoff',
    'Abalone.RawGeometry',
    'Abalone.RawPreservation',
    'Abalone.RawValidity',
    'Abalone.RuleEquivalence',
    'Abalone.Rules',
    'Abalone.StrongSolution',
    'Abalone.StructuralChapter',
    'Abalone.StructuralChapterCheck',
    'Abalone.StructuralChapterFamilies',
    'Abalone.StructuralChapterTable',
    'Abalone.StructuralNamed',
    'Abalone.StructuralWin',
    'Abalone.XBaseGeometry',
    'AbstractGame.ColorRelabel',
    'AbstractGame.Composition',
    'AbstractGame.Core',
    'AbstractGame.DrawClosure',
    'AbstractGame.HandoffOrder',
    'AbstractGame.HandoffOrderTransfer',
    'AbstractGame.Invariant',
    'AbstractGame.MemoryExtension',
    'AbstractGame.MemoryLift',
    'AbstractGame.MemoryTransfer',
    'AbstractGame.OneMoveWin',
    'AbstractGame.Rank',
    'AbstractGame.StrategyConfrontation',
    'AbstractGame.Symmetry',
]
CHAPTER = ROOT / 'proofs/STRUCTURAL_DISTANCE_BOUND.md'
CHAPTER_SHA = 'ccfcf0c11a23294f0c5b02ff9183ba5f1e6b07cd3aef9f1cb4aab2981328261c'
MODULE = ROOT / 'formal/Abalone/StructuralChapter.lean'
MODULE_SHA = {'formal/Abalone/StructuralChapter.lean': '6cba4dddce0aa279ad264d7c73054856eaa97fc140d6bd353a4feae19819cdba',
              'formal/Abalone/StructuralChapterCheck.lean': '39d1e74c66cee32ab1d053edcc466ef1342c716bfb68f73dc6a7a10bb526d76f'}
CHECK = ROOT / 'formal/Abalone/StructuralChapterCheck.lean'
NAMED = {'qStar': 'afg/cej;G', 'xStar': 'deg/afh;B', 'deepWinS': 'aei/cfj;B'}
ROW_TABLES = {'qpRows': ('DB-G-QSTAR-PRE', 1, 3), 'npRows': ('DB-G-N-DEEP-PRE', 1, 3), 'nxRows': ('DB-G-N-XSTAR-PRE', 1, 3),
              'ebRows': ('DB-G-E-BYPASS', 1, 3), 'bypassRows': ('DB-G-E-BYPASS', 1, 5), 'shallowRows': ('DB-G-B-SHALLOW', 1, 3)}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def chapter_rows(text, tag):
    body = re.search('<!-- ' + tag + ' -->(.*?)<!-- ' + tag + '-END -->', text, re.S).group(1)
    rows = [[v.strip() for v in line.strip().strip('|').split('|')] for line in body.splitlines() if line.startswith('|')]
    return rows[2:]


def board_word(match):
    black, gray, turn = match
    letters = lambda s: ''.join(re.findall('[a-j]', s))
    return letters(black) + '/' + letters(gray) + ';' + ('B' if turn == 'first' else 'G')


def lean_list(source, name):
    body = re.search(r'^def ' + name + r' : List [^\n]*?:=\s*(.*?)(?=\n\S|\Z)', source, re.M | re.S).group(1)
    for key, word in NAMED.items():
        black, rest = word.split('/')
        gray, turn = rest.split(';')
        body = re.sub(r'\b' + key + r'\b', 'board [%s] [%s] .%s' % (black, gray, 'first' if turn == 'B' else 'second'), body)
    return [board_word(m) for m in re.findall(r'board \[([a-j,]*)\] \[([a-j,]*)\] \.(first|second)', body)]


def static_checks(chapter, module, check_text, table_text, families_text):
    require(hashlib.sha256(chapter.encode('utf-8')).hexdigest() == CHAPTER_SHA, 'Chapter text changed')
    require(table_text == generate.table_source(), 'Table differs from the generator')
    require(families_text == generate.families_source(), 'Families differ from the generator')
    counts = {}
    for name, (tag, start, end) in ROW_TABLES.items():
        want = {(r[start], r[end]) for r in chapter_rows(chapter, tag)}
        flat = lean_list(module, name)
        have = set(zip(flat[::2], flat[1::2]))
        require(want == have and len(flat) == 2 * len(want), 'Rows differ from the chapter: ' + name)
        counts[name] = len(want)
    six = {r[1]: len(r[2].split('; ')) for r in chapter_rows(chapter, 'DB-G-Q-RESPONSES')}
    body = re.search(r'^def sixQ : List [^\n]*:=\n(.*?)(?=\n\S)', module, re.M | re.S).group(1)
    have = {board_word(m[:3]): int(m[3]) for m in re.findall(r'board \[([a-j,]*)\] \[([a-j,]*)\] \.(first|second), (\d+)\)', body)}
    require(six == have and sum(six.values()) == 36, 'The six concessions differ from the chapter')
    counts['sixQ'] = len(six)
    for name, words in (('deepWinsB', generate.d.DEEP_B), ('deepLosses', generate.wl.HL_WORDS), ('longLosses', generate.d.LONG_N)):
        require(lean_list(module, name) == list(words), 'Named boards differ: ' + name)
    for name, text in (('formal/Abalone/StructuralChapter.lean', module), ('formal/Abalone/StructuralChapterCheck.lean', check_text)):
        require(hashlib.sha256(text.encode('utf-8')).hexdigest() == MODULE_SHA[name], 'Statements changed: ' + name)
    return counts


def import_closure(module):
    seen, stack = set(), [module]
    while stack:
        name = stack.pop()
        path = FORMAL / (name.replace('.', '/') + '.lean')
        if name in seen or not path.exists():
            continue
        seen.add(name)
        stack += re.findall(r'^import (\S+)', path.read_text(encoding='utf-8'), re.M)
    return seen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--static-only', action='store_true')
    args = parser.parse_args()
    out = (args.output or ROOT / '.review/unused').resolve()
    require(out.is_relative_to(ROOT / '.review'), 'Output must be below .review')
    require(args.static_only or args.output is not None, 'Provide --output')
    guard_output_directory(out, inputs=[ROOT / n for n in
        ('formal', 'proofs', 'docs', 'verification', 'extensions', 'results', 'history')])
    require(not out.exists(), 'Use a new output directory')
    lake = shutil.which(args.lake)
    require(args.static_only or lake is not None, 'Lake not found; provide --lake with its executable path')
    lake = str(Path(lake).resolve()) if lake else ''
    names = ['formal/lakefile.toml', 'formal/lean-toolchain', 'formal/lake-manifest.json',
             'verification/structural_chapter/check.py', 'verification/structural_chapter/fixtures.py',
             'extensions/v3/code/io_utils.py', 'verification/structural_chapter/generate.py',
             'verification/structural_distance/geometry.py', 'proofs/STRUCTURAL_DISTANCE_BOUND.md']
    names += [p.relative_to(ROOT).as_posix() for p in sorted(FORMAL.rglob('*.lean')) if '.lake' not in p.parts]
    require(set(UNIT_FILES) <= set(names), 'Unit source missing')
    before = {n: sha(ROOT / n) for n in names}
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC')
    for name in UNIT_FILES:
        text = (ROOT / name).read_text(encoding='utf-8')
        text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
        text = re.sub(r'--[^\n]*', '', text)
        require(forbidden.search(text) is None, 'Forbidden proof shortcut in ' + name)
    closure = import_closure(ROOT_MODULE)
    require(sorted(closure) == ALLOWED_CLOSURE, 'Import closure changed: ' + ', '.join(sorted(set(closure) ^ set(ALLOWED_CLOSURE))))
    chapter = CHAPTER.read_text(encoding='utf-8')
    module = MODULE.read_text(encoding='utf-8')
    check_text = CHECK.read_text(encoding='utf-8')
    table_text = generate.TABLE.read_text(encoding='utf-8')
    families_text = generate.FAMILIES.read_text(encoding='utf-8')
    rows = static_checks(chapter, module, check_text, table_text, families_text)
    refused = []
    swap_row = '(board [d,e,g] [a,h,j] .second, xStar)'
    require(swap_row in module, 'Tamper target missing')
    for label, bad in (('table', (chapter, module, check_text, table_text.replace('0x', '0x1', 1), families_text)),
                       ('row', (chapter, module.replace(swap_row, '(board [d,e,g] [a,h,i] .second, xStar)'), check_text, table_text, families_text)),
                       ('statement', (chapter, module.replace('qLe 10 s = true ∧', 'qLe 8 s = true ∧'), check_text, table_text, families_text)),
                       ('definition', (chapter, module, check_text.replace('fB w != 0 && decide', 'decide'), table_text, families_text)),
                       ('chapter', (chapter + ' ', module, check_text, table_text, families_text))):
        require(bad[0] + bad[1] + bad[2] + bad[3] != chapter + module + check_text + table_text, 'Tamper had no effect: ' + label)
        try:
            static_checks(*bad)
        except ValueError:
            refused.append(label)
        else:
            raise ValueError('Tampered input accepted: ' + label)
    if args.static_only:
        print('PASS: chapter rows / generated files / pinned statements / import closure /', len(refused), 'tampered inputs refused')
        return
    require(any(e == 0 for e, _, _ in FIXTURES.values()) and any(e == 1 for e, _, _ in FIXTURES.values()),
            'Both valid and intentionally false fixtures are required')
    out.mkdir(parents=True)
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), lake_executable=lake,
                  source_sha256=before, commands=[],
                  scope='The DB-G chapter: b, q and the Q-entry cost as win budgets, slow C1, Q8, W9, class budgets, pre-image tables, six concessions, theorem DB-G by the chapter route. Statements proved by a kernel-checked table and exhaustive scans, not by following the prose reverse-move arguments. Who wins comes from the level table',
                  stdlib_imports_trusted=True, import_closure=sorted(closure), rows=rows, tampered_refused=refused, replay_fresh=False)
    target = out / 'EXECUTIONS.json'
    env = dict(os.environ, PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1')

    def run(label, extra, expected=0, reason=None, fixture=None):
        cmd = [lake, *extra]
        start = time.time()
        proc = subprocess.run(cmd, cwd=FORMAL, env=env, capture_output=True, text=True,
                              encoding='utf-8', errors='replace', stdin=subprocess.DEVNULL)
        entry = dict(label=label, command=cmd, cwd=str(FORMAL), exit_code=proc.returncode,
                     expected_exit_code=expected, seconds=round(time.time() - start, 3),
                     stdout=proc.stdout, stderr=proc.stderr)
        if fixture is not None:
            entry.update(fixture_sha256=sha(fixture), expected_diagnostic=reason)
        report['commands'].append(entry)
        ok = (proc.returncode == 0) if expected == 0 else (proc.returncode != 0)
        report['status'] = 'RUNNING' if ok else 'FAIL'
        target.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
        print(label, 'exit', proc.returncode, flush=True)
        require(ok, 'Unexpected exit for ' + label + ': ' + proc.stdout[-800:] + proc.stderr[-400:])
        if expected:
            low = proc.stdout.lower()
            require(reason in low, 'Wrong rejection reason for ' + label)
            require('unknown module' not in low and 'unknown constant' not in low and
                    'unknown identifier' not in low and 'file does not exist' not in low,
                    'Import/name failure is not a false-claim rejection: ' + label)
        return proc.stdout

    version = run('version', ['env', 'lean', '--version'])
    require('version 4.35.0,' in version, 'Wrong Lean version')
    run('strict-build', ['build'])
    audit = run('axioms', ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true', 'Audit.lean'])
    found = re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit)
    dependencies = {}
    for name, _, body in found:
        deps = [v.strip() for v in body.split(',') if v.strip()]
        require(set(deps) <= ALLOWED, 'Nonstandard axiom in ' + name + ': ' + str(deps))
        dependencies[name] = deps
    require(REQUIRED <= dependencies.keys(), 'Unit theorem missing from the axiom audit: ' +
            ', '.join(sorted(REQUIRED - dependencies.keys())))
    for label, (expected, text, reason) in FIXTURES.items():
        fixture = out / (label + '.lean')
        fixture.write_text(text, encoding='utf8', newline='\n')
        run('fixture:' + label, ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
            '--root=' + str(out), str(fixture)], expected, reason, fixture)
    run('kernel-replay-AbstractGame', ['env', 'leanchecker', 'AbstractGame'])
    run('kernel-replay-Abalone', ['env', 'leanchecker', 'Abalone'])
    require(before == {n: sha(ROOT / n) for n in names}, 'Checked input changed')
    report.update(status='PASS', exit_code=0, input_bytes_unchanged=True,
                  unit_axiom_dependencies={n: dependencies[n] for n in sorted(REQUIRED)},
                  audited_declarations=len(dependencies), only_standard_axioms=True,
                  positive_fixtures=sum(e == 0 for e, _, _ in FIXTURES.values()),
                  false_claims_rejected=sum(e == 1 for e, _, _ in FIXTURES.values()))
    target.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print('PASS: chapter rows / generated files / import closure / strict build / axiom audit / chapter fixtures / both library replays')


if __name__ == '__main__':
    main()
