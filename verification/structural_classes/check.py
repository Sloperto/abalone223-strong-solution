"""Strict build, axiom audit, table independence, fixtures and kernel replay for the class budgets.

Runs the pinned Lake on formal/ without rewriting any input. Every theorem of StructuralClasses
must stay away from the chapter table and the scans. So must every theorem of StructuralDNB,
StructuralEDirect, StructuralDNS and StructuralSCurrent, which may also reach R's non-loss, and every
theorem of StructuralClassBridge, completeness and the budgets included. The bridge names no
theorem of the chapter. The scanning proof of DB-G is the control: the same report must flag it.
StructuralProse, the prose's own tables for E-DIRECT, DN-S and S-CURRENT, stays away from the
table too; of its theorems only e_not_L_rule reaches R's non-loss. StructuralProseRest, the rest of
the prose (S-CURRENT's single exits and threats III/IV, DN-S's reverse moves), stays away from
the table as well; it may use the search (UpperSearch, SearchSolution) for the status of boards
and R's non-loss for the boards with two or more remaining moves. StructuralSDefense, S-CURRENT's
conclusion (section 5's case split, the two refuges, the side to move's non-loss and the
chapter's route of section 6), stays away from the table and the strong solution; it may use the
search for section 6's W and L and R's non-loss and its foundation. StructuralRound, the structural
trichotomy (every live position is sWin, sLoss, or neither side loses by R within one round), stays
away from the table, the level table, the search and the strong solution; it reads R's membership
from the bit table that RSourceCheck.admitted_eq (RSourceMatch.lean) matches with R's definition on every live board.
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

CLASSES = 'formal/Abalone/StructuralClasses.lean'
BRIDGE = 'formal/Abalone/StructuralClassBridge.lean'
DNB = 'formal/Abalone/StructuralDNB.lean'
EDIRECT = 'formal/Abalone/StructuralEDirect.lean'
DNS = 'formal/Abalone/StructuralDNS.lean'
SCUR = 'formal/Abalone/StructuralSCurrent.lean'
PROSE = 'formal/Abalone/StructuralProse.lean'
PROSE_SHA = '47fe7a842e285703424ac2516fcf6b262782c5f32c3cd41524e6bec880c2f260'
REST = 'formal/Abalone/StructuralProseRest.lean'
REST_SHA = '5fb9b05924ea562f99e42672654313ef822d16871d87b6f9f2419c00e8515fdd'
DEF = 'formal/Abalone/StructuralSDefense.lean'
DEF_SHA = '0bf1afca34c3fca73b979bbca3532df59380a71722ab8cff1927a0388a969efa'
ROUND = 'formal/Abalone/StructuralRound.lean'
ROUND_SHA = '7a8609b14723af5fae86a9d0d5eb94fb6611cfcdaefa0074129889638c9c5843'
SCUR_SHA = '7fea4504e73bef86aae6e8bb2801cdaedfee0d3ea75de568b3faf866a1993baa'
DNS_SHA = '6d6f13152a2d236c491c3aef43a11163f27466eae7095593617901da6dd99503'
EDIRECT_SHA = '7e7ab2714923f3f9294f5a465305766fe5f332c58791c5a54213541504e8a412'
DNB_SHA = '2dd90810ca07ae3d50707d73154dd2ae47b5d05c72d08762e5058e02d0bbb122'
CLASSES_SHA = 'b4ca272eca717f554f44cd75298cc156e77f0e7cf064b6f99c81985f3942d1ed'
BRIDGE_SHA = '1fef7a590a2a189875efe9afeac48b092ee48ff9a5a9f6eeb7537fcf592f85f7'
CHAPTERS = {'proofs/STRUCTURAL_DISTANCE_BOUND.md': 'ccfcf0c11a23294f0c5b02ff9183ba5f1e6b07cd3aef9f1cb4aab2981328261c',
            'proofs/STRUCTURAL_WL_AND_DN.md': '56c5352422b41c0f40cd8f9e718c027579c3999fbe19c08f97ec3200edfe3db0'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
MODULES = {
    'Abalone.BoardImages', 'Abalone.CenterCertificate', 'Abalone.CenterWin', 'Abalone.ColorSwap',
    'Abalone.ImmediateCertificate', 'Abalone.ImmediateWin', 'Abalone.MoveSpec', 'Abalone.MoveSpecAction',
    'Abalone.MoveSpecGeometry', 'Abalone.MoveSpecOperations', 'Abalone.RColorNonloss', 'Abalone.RGeometry',
    'Abalone.RMemory', 'Abalone.RawGeometry', 'Abalone.RawPreservation', 'Abalone.RawValidity',
    'Abalone.RuleEquivalence', 'Abalone.Rules', 'Abalone.StrongSolution', 'Abalone.StructuralArgument',
    'Abalone.StructuralChapter', 'Abalone.StructuralChapterCheck', 'Abalone.StructuralClasses',
    'Abalone.StructuralWin', 'Abalone.XBaseGeometry',
}
BUDGETS = {'a_win', 'a_loss', 'b_loss', 'ordinary_win', 'ordinary_route', 's_win', 's_loss', 'n_win', 'n_loss',
           'e_win', 'e_loss', 'dbg_W', 'dbg_L'}
R_MODULES = {
    'Abalone.RBaseAdmission', 'Abalone.RBaseCertificate', 'Abalone.RBaseGeometry', 'Abalone.RBaseNonloss',
    'Abalone.RControllerCover', 'Abalone.REntryCertificate', 'Abalone.REntryGeometry', 'Abalone.RGame',
    'Abalone.RGateCertificate', 'Abalone.RGateComplete', 'Abalone.RGateGeometry', 'Abalone.RGateHandoff',
    'Abalone.RSource', 'Abalone.RWholeComplete', 'Abalone.RWholeHandoff',
}
DNB_MODULES = MODULES | R_MODULES | {'Abalone.StructuralDNB'}
EDIRECT_MODULES = DNB_MODULES | {'Abalone.StructuralEDirect'}
DNS_MODULES = EDIRECT_MODULES | {'Abalone.StructuralDNS'}
SCUR_MODULES = DNS_MODULES | {'Abalone.StructuralSCurrent'}
BRIDGE_MODULES = SCUR_MODULES | {'Abalone.StructuralClassBridge'}
PROSE_MODULES = SCUR_MODULES | {'Abalone.StructuralProse'}
# The search modules the rest may use for the status of boards (measured 2026-11-15).
REST_MODULES = PROSE_MODULES | {'Abalone.StructuralProseRest', 'Abalone.UpperSearch', 'Abalone.SearchSolution'}
REST_R = {'threat_cases'}
DEF_MODULES = REST_MODULES | {'Abalone.StructuralSDefense'}
DEF_R = {'black_nonloss', 'current_nonloss', 'keep_prose', 'draw_prose'}
DEF_MAIN = {'nonloss_of_move', 'cases_all', 'check_at', 'prose_cases', 'two_five_R', 'three_four_R', 'x_on_s',
            'refuge_rows', 'refuge_images', 'black_nonloss', 'current_nonloss', 'zero_bits', 'keep_prose', 'draw_prose'}
# The theorems (and their auxiliary constants) of section 6, the only ones that may reach the search.
DEF_SEARCH = {'zCheck', 'zero_bits', 'w_win', 'lost_bit', 'keep_prose', 'draw_prose'}
# R's membership through the bit table matched with R on every live board (stage 4, item 10).
ROUND_MODULES = PROSE_MODULES | {'Abalone.StructuralRound', 'Abalone.RSourceTable', 'Abalone.RSourceCheck',
                                 'Abalone.RSourceFamilies', 'Abalone.RSourceMatch', 'Abalone.LevelCheck'}
ROUND_R = {'safe0_nonloss', 'round1_nonloss', 'ok_nonloss', 'held_nonloss', 'z_draw', 'trichotomy'}
ROUND_MAIN = {'onLive_eq', 'everyBoard_at', 'nonloss_of_move', 'replies_nonloss', 'normalize_live', 'src_source',
              'safe0_nonloss', 'round1_nonloss', 'ok_nonloss', 'held_nonloss', 'z_all', 'z_at', 'z_draw', 'trichotomy'}
MAIN = {'sWin_W', 'sLoss_L', 'dbg_win', 'dbg_loss', 'a_win', 'a_loss', 'b_loss', 'low_win', 's_loss', 'n_win', 'n_loss',
        'n_loss_all', 'e_win', 'e_loss', 'ordinary_win', 'ordinary_route', 'n_deep_orbit', 'n_loss_avoids_deep',
        'n_x_orbit', 'e_long_orbit', 'n_arrival', 'e_arrival', 'kinds_cover'}
DNB_MAIN = {'candidate_scan', 'b_candidates', 'escapes', 'guard_not_L', 'not_W', 'draw_not_W', 'b_of_W',
            'draws_held', 'draw_not_L', 'b_of_L', 'dn_b', 'wle_cases', 'lle_cases'}
EDIRECT_MAIN = {'outer_cover', 'all_rows', 'at_board', 'e_not_L', 'e_L_in_K', 'e_internal', 'e_exit'}
DNS_MAIN = {'split_cover', 'all_rows', 'at_board', 'keep_not_L', 'not_W_kept', 's_of_W', 'dn_s'}
SCUR_MAIN = {'all_rows', 'at_board', 's_not_L', 's_of_L'}
PROSE_PARTS = (('ef_general', 'efGeneral'), ('complete_all', 'complete'), ('quiet_all', 'quiet'),
               ('double_all', 'doubleCheck'), ('push_all', 'pushCheck'))
PROSE_MAIN = {'blocks_eq', 'everyBoard_of_parts', 'rule_rows', 'rule_held_of', 'rule_at_board', 'e_not_L_rule',
              'targets_center', 'seventeen', 'rows_ok', 'pairs_legal', 'doubles_ok', 'inventory_ok'} | {n for n, _ in PROSE_PARTS}
COMPLETE = {'W_sWin', 'L_sLoss', 'sWin_iff', 'sLoss_iff'}
REST_MAIN = {'onLive_eq', 'everyBoard_at', 'ss_ok', 'ss_cells', 'ss_imgs', 'ss_masks', 'live_imgs', 'ss_status',
             'threat_all', 'threat_cases', 'reverse_rows', 'pred_scan', 'deep_facts', 'reverse_complete'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def theorem_names():
    names = set()
    for file, space in ((CLASSES, 'StructuralClasses'), (DNB, 'StructuralDNB'), (EDIRECT, 'StructuralEDirect'),
                        (DNS, 'StructuralDNS'), (SCUR, 'StructuralSCurrent'), (BRIDGE, 'StructuralClassBridge'),
                        (PROSE, 'StructuralProse'), (REST, 'StructuralProseRest'), (DEF, 'StructuralSDefense'),
                        (ROUND, 'StructuralRound')):
        text = (ROOT / file).read_text(encoding='utf-8')
        names |= {f'Abalone.{space}.{n}' for n in re.findall(r'^theorem (\S+)', text, re.M)}
    return names


def bare_source(file):
    text = (ROOT / file).read_text(encoding='utf-8')
    return re.sub(r'--[^\n]*', '', re.sub(r'/\-.*?\-/', '', text, flags=re.S))


def static_checks():
    for name, want in CHAPTERS.items():
        require(sha(ROOT / name) == want, 'The chapter changed: ' + name)
    require(sha(ROOT / CLASSES) == CLASSES_SHA, 'StructuralClasses changed; review it and update CLASSES_SHA')
    require(sha(ROOT / BRIDGE) == BRIDGE_SHA, 'StructuralClassBridge changed; review it and update BRIDGE_SHA')
    require(sha(ROOT / DNB) == DNB_SHA, 'StructuralDNB changed; review it and update DNB_SHA')
    require(sha(ROOT / EDIRECT) == EDIRECT_SHA, 'StructuralEDirect changed; review it and update EDIRECT_SHA')
    require(sha(ROOT / DNS) == DNS_SHA, 'StructuralDNS changed; review it and update DNS_SHA')
    require(sha(ROOT / SCUR) == SCUR_SHA, 'StructuralSCurrent changed; review it and update SCUR_SHA')
    require(sha(ROOT / PROSE) == PROSE_SHA, 'StructuralProse changed; review it and update PROSE_SHA')
    require(sha(ROOT / REST) == REST_SHA, 'StructuralProseRest changed; review it and update REST_SHA')
    require(sha(ROOT / DEF) == DEF_SHA, 'StructuralSDefense changed; review it and update DEF_SHA')
    require(sha(ROOT / ROUND) == ROUND_SHA, 'StructuralRound changed; review it and update ROUND_SHA')
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC')
    classes, bridge, dnb, edirect, dns, scur, prose, rest, dfn, rnd = (bare_source(f) for f in
                                                       (CLASSES, BRIDGE, DNB, EDIRECT, DNS, SCUR, PROSE, REST, DEF, ROUND))
    require(all(forbidden.search(t) is None for t in (classes, bridge, dnb, edirect, dns, scur, prose, rest, dfn, rnd)),
            'Forbidden proof shortcut')
    for text in (classes, dnb, edirect, dns, scur, bridge, prose, rest, dfn, rnd):
        require(re.search(r'\bword\b|\bfTag\b|\bfQ\b|\bisWin\b|\bisLoss\b|\ballBoards|claim_at|claims_ok|loss_flag|win_flag|concession_iff', text) is None,
                'StructuralClasses, StructuralDNB, StructuralEDirect, StructuralDNS, StructuralSCurrent, the bridge '
                'StructuralProse or StructuralProseRest names a table step')
    # StructuralProseRest: the threat check over all boards is ten kernel blocks; the tables are kernel facts.
    require(all(re.search(r'^theorem threat_' + str(k) + ' : partB ' + str(k) + r' threatCheck = true := by decide \+kernel$',
                          rest, re.M) for k in range(10)) and
            re.search(r'^theorem threat_all : everyBoard threatCheck = true := everyBoard_of_parts _', rest, re.M),
            'StructuralProseRest: threat_all is not the ten blocks of threatCheck')
    require(all(re.search(r'^theorem ' + n + r' :((?!:=)[^\n])*(\n    ((?!:=)[^\n])*)*:= by\s+decide \+kernel\n(?!  )', rest, re.M)
                for n in ('ss_ok', 'ss_cells', 'ss_imgs', 'ss_masks', 'live_imgs', 'reverse_rows', 'pred_scan', 'deep_facts')),
            'StructuralProseRest: a table fact is not a kernel computation')
    # StructuralSDefense: section 5 over all S boards is ten kernel blocks; the facts are kernel computations.
    require(all(re.search(r'^theorem s_' + str(k) + r' : partB ' + str(k) + r' sCheck = true := by decide \+kernel$',
                          dfn, re.M) for k in range(10)) and
            re.search(r'^theorem cases_all : everyBoard sCheck = true := everyBoard_of_parts _', dfn, re.M) and
            all(re.search(r'^theorem ' + n + r' :((?!:=)[^\n])*(\n    ((?!:=)[^\n])*)*:= by\s+decide \+kernel\n(?!  )', dfn, re.M)
                for n in ('x_on_s', 'refuge_rows', 'refuge_images', 'zero_bits')),
            'StructuralSDefense: a scan or fact is not a kernel computation')
    # StructuralRound: every live board is one kernel block per black triple, joined over the 120 triples.
    blocks = re.findall(r'^theorem z_(\w{3}) : rowAll zCheck \(CellSet\.ofList \[(\w),(\w),(\w)\]\) = true := by decide \+kernel$',
                        rnd, re.M)
    joined = rnd[rnd.index('theorem z_all'):rnd.index('theorem z_at')]
    require(len(blocks) == 120 and all(name == ''.join(cells) for name, *cells in blocks) and
            len({name for name, *_ in blocks}) == 120 and
            re.search(r'^theorem z_all : everyBoard zCheck = true := by$', rnd, re.M) and
            'BoardImages.tripleWords_eq' in joined and all(('z_' + name) in joined for name, *_ in blocks),
            'StructuralRound: z_all is not the 120 triple blocks of zCheck')
    # StructuralProse: one rule theorem for each of the 56 outer triples, all named by rule_rows.
    rules = re.findall(r'^theorem rule_(\w{3}) : ruleRow \(CellSet\.ofList \[(\w),(\w),(\w)\]\) = true := by decide \+kernel$',
                       prose, re.M)
    outer = re.findall(r'CellSet\.ofList \[(\w),(\w),(\w)\]', edirect[edirect.index('def outerTriples'):edirect.index('theorem row_')])
    require(len(rules) == 56 and all(name == ''.join(cells) for name, *cells in rules) and
            sorted(''.join(cells) for _, *cells in rules) == sorted(''.join(t) for t in outer) and len(set(outer)) == 56,
            'StructuralProse does not have one rule theorem for each of the 56 outer triples')
    require(re.search(r'theorem rule_rows : outerTriples\.all ruleRow = true', prose) is not None and
            all(('rule_' + name) in prose[prose.index('theorem rule_rows'):prose.index('theorem rule_held_of')]
                for name, *_ in rules), 'StructuralProse: rule_rows does not name every rule theorem')
    # Each property over all boards: ten blocks, each by the kernel, joined by everyBoard_of_parts.
    for name, pred in PROSE_PARTS:
        require(all(re.search(r'^theorem ' + name + '_' + str(k) + ' : partB ' + str(k) + ' ' + pred +
                              r' = true := by decide \+kernel$', prose, re.M) for k in range(10)) and
                re.search(r'^theorem ' + name + ' : everyBoard ' + pred + r' = true := everyBoard_of_parts _', prose, re.M),
                'StructuralProse: ' + name + ' is not the ten blocks of ' + pred)
    for text, source, listing, row, module in ((edirect, edirect, 'outerTriples', 'eRow', 'StructuralEDirect'),
                                               (dns, dns, 'splitTriples', 'sRow', 'StructuralDNS'),
                                               (scur, dns, 'splitTriples', 'lRow', 'StructuralSCurrent')):
        rows = re.findall(r'^theorem row_(\w{3}) : ' + row +
                          r' \(CellSet\.ofList \[(\w),(\w),(\w)\]\) = true := by decide \+kernel$', text, re.M)
        listed = re.findall(r'CellSet\.ofList \[(\w),(\w),(\w)\]', source[source.index('def ' + listing):source.index('theorem row_')])
        require(len(rows) == 56 and all(name == ''.join(cells) for name, *cells in rows) and
                sorted(''.join(cells) for _, *cells in rows) == sorted(''.join(t) for t in listed) and len(set(listed)) == 56,
                module + ' does not have one row theorem for each of its 56 triples')
        require(re.search(r'theorem all_rows : ' + listing + r'\.all ' + row + ' = true', text) is not None and
                all(('row_' + name) in text[text.index('theorem all_rows'):text.index('theorem at_board')] for name, *_ in rows),
                module + ': all_rows does not name every row theorem')
    names = theorem_names()
    missing = ({'Abalone.StructuralClasses.' + n for n in MAIN} |
               {'Abalone.StructuralDNB.' + n for n in DNB_MAIN} |
               {'Abalone.StructuralEDirect.' + n for n in EDIRECT_MAIN} |
               {'Abalone.StructuralDNS.' + n for n in DNS_MAIN} |
               {'Abalone.StructuralSCurrent.' + n for n in SCUR_MAIN} |
               {'Abalone.StructuralProse.' + n for n in PROSE_MAIN} |
               {'Abalone.StructuralProseRest.' + n for n in REST_MAIN} |
               {'Abalone.StructuralSDefense.' + n for n in DEF_MAIN} |
               {'Abalone.StructuralRound.' + n for n in ROUND_MAIN} |
               {'Abalone.StructuralClassBridge.' + n for n in BUDGETS | COMPLETE}) - names
    require(not missing, 'Main theorem missing: ' + ', '.join(sorted(missing)))
    require(any(e == 0 for e, _, _ in FIXTURES.values()) and any(e == 1 for e, _, _ in FIXTURES.values()),
            'Both valid and intentionally false fixtures are required')


def parse_reports(output, tag):
    reports = {}
    for name, hits, modules in re.findall(tag + r' (\S+) \| \[(.*?)\] \| \[(.*?)\]', output, re.S):
        reports[name] = ({h.strip() for h in hits.split(',') if h.strip()},
                         {m.strip() for m in modules.split(',') if m.strip()})
    return reports


def check_reports(output):
    reports = parse_reports(output, 'REPORT')
    control = reports.pop('Abalone.StructuralChapter.dbg_W', None)
    require(control is not None and 'Abalone.StructuralChapter.word' in control[0] and
            'Abalone.StructuralChapterTable' in control[1], 'The control was not flagged')
    text = (ROOT / CLASSES).read_text(encoding='utf-8')
    expected = {'Abalone.StructuralClasses.' + n for n in re.findall(r'^theorem (\S+)', text, re.M)}
    require(expected <= set(reports), 'No report for ' + ', '.join(sorted(expected - set(reports))))
    for name, (hits, modules) in reports.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(modules <= MODULES, name + ' reaches ' + ', '.join(sorted(modules - MODULES)))
    dnb = parse_reports(output, 'DNB')
    text = (ROOT / DNB).read_text(encoding='utf-8')
    expected = {'Abalone.StructuralDNB.' + n for n in re.findall(r'^theorem (\S+)', text, re.M)}
    require(expected <= set(dnb), 'No report for ' + ', '.join(sorted(expected - set(dnb))))
    for name, (hits, modules) in dnb.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(modules <= DNB_MODULES, name + ' reaches ' + ', '.join(sorted(modules - DNB_MODULES)))
    for name in ('draw_not_W', 'draw_not_L', 'b_of_W', 'b_of_L', 'dn_b'):
        require('Abalone.RWholeComplete' in dnb['Abalone.StructuralDNB.' + name][1],
                name + " was expected to use R's non-loss")
    edirect = parse_reports(output, 'EDIRECT')
    text = (ROOT / EDIRECT).read_text(encoding='utf-8')
    expected = {'Abalone.StructuralEDirect.' + n for n in re.findall(r'^theorem (\S+)', text, re.M)}
    require(expected <= set(edirect), 'No report for ' + ', '.join(sorted(expected - set(edirect))))
    for name, (hits, modules) in edirect.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(modules <= EDIRECT_MODULES, name + ' reaches ' + ', '.join(sorted(modules - EDIRECT_MODULES)))
    for name in ('e_not_L', 'e_L_in_K', 'e_internal', 'e_exit'):
        require('Abalone.RWholeComplete' in edirect['Abalone.StructuralEDirect.' + name][1],
                name + " was expected to use R's non-loss")
    reports.update(edirect)
    dns = parse_reports(output, 'DNS')
    text = (ROOT / DNS).read_text(encoding='utf-8')
    expected = {'Abalone.StructuralDNS.' + n for n in re.findall(r'^theorem (\S+)', text, re.M)}
    require(expected <= set(dns), 'No report for ' + ', '.join(sorted(expected - set(dns))))
    for name, (hits, modules) in dns.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(modules <= DNS_MODULES, name + ' reaches ' + ', '.join(sorted(modules - DNS_MODULES)))
    for name in ('keep_not_L', 'not_W_kept', 's_of_W', 'dn_s'):
        require('Abalone.RWholeComplete' in dns['Abalone.StructuralDNS.' + name][1],
                name + " was expected to use R's non-loss")
    reports.update(dns)
    reports.update(dnb)
    scur = parse_reports(output, 'SCUR')
    text = (ROOT / SCUR).read_text(encoding='utf-8')
    expected = {'Abalone.StructuralSCurrent.' + n for n in re.findall(r'^theorem (\S+)', text, re.M)}
    require(expected <= set(scur), 'No report for ' + ', '.join(sorted(expected - set(scur))))
    for name, (hits, modules) in scur.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(modules <= SCUR_MODULES, name + ' reaches ' + ', '.join(sorted(modules - SCUR_MODULES)))
    for name in ('s_not_L', 's_of_L'):
        require('Abalone.RWholeComplete' in scur['Abalone.StructuralSCurrent.' + name][1],
                name + " was expected to use R's non-loss")
    reports.update(scur)
    prose = parse_reports(output, 'PROSE')
    text = (ROOT / PROSE).read_text(encoding='utf-8')
    expected = {'Abalone.StructuralProse.' + n for n in re.findall(r'^theorem (\S+)', text, re.M)}
    require(expected <= set(prose), 'No report for ' + ', '.join(sorted(expected - set(prose))))
    for name, (hits, modules) in prose.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(modules <= PROSE_MODULES, name + ' reaches ' + ', '.join(sorted(modules - PROSE_MODULES)))
    require({n for n, (_, m) in prose.items() if 'Abalone.RWholeComplete' in m} == {'Abalone.StructuralProse.e_not_L_rule'},
            "Only e_not_L_rule was expected to use R's non-loss in StructuralProse")
    reports.update(prose)
    rest = parse_reports(output, 'REST')
    text = (ROOT / REST).read_text(encoding='utf-8')
    expected = {'Abalone.StructuralProseRest.' + n for n in re.findall(r'^theorem (\S+)', text, re.M)}
    require(expected <= set(rest), 'No report for ' + ', '.join(sorted(expected - set(rest))))
    for name, (hits, modules) in rest.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(modules <= REST_MODULES, name + ' reaches ' + ', '.join(sorted(modules - REST_MODULES)))
    named = dict(re.findall(r'RESTNAMED (\S+) \| \[(.*?)\]', output))
    require(set(named) == set(rest) and all(not v.strip() for v in named.values()),
            'StructuralProseRest reaches the strong solution or the level lists: ' + str({k: v for k, v in named.items() if v.strip()}))
    require(all(not (m & {'Abalone.MaximumTwelve', 'Abalone.LowerDodge', 'Abalone.DistanceLowerMap'}) for _, m in rest.values()),
            'StructuralProseRest reaches the maximum-twelve theorem or the lower half')
    require({n for n, (_, m) in rest.items() if 'Abalone.RWholeComplete' in m} ==
            {'Abalone.StructuralProseRest.' + n for n in REST_R},
            "Only threat_cases was expected to use R's non-loss in StructuralProseRest")
    reports.update(rest)
    dfn = parse_reports(output, 'DEFENSE')
    text = (ROOT / DEF).read_text(encoding='utf-8')
    expected = {'Abalone.StructuralSDefense.' + n for n in re.findall(r'^theorem (\S+)', text, re.M)}
    require(expected <= set(dfn), 'No report for ' + ', '.join(sorted(expected - set(dfn))))
    for name, (hits, modules) in dfn.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(modules <= DEF_MODULES, name + ' reaches ' + ', '.join(sorted(modules - DEF_MODULES)))
    named = dict(re.findall(r'DEFNAMED (\S+) \| \[(.*?)\]', output))
    require(set(named) == set(dfn) and all(not v.strip() for v in named.values()),
            'StructuralSDefense reaches the strong solution or the level lists: ' + str({k: v for k, v in named.items() if v.strip()}))
    require(all(not (m & {'Abalone.MaximumTwelve', 'Abalone.LowerDodge', 'Abalone.DistanceLowerMap'}) for _, m in dfn.values()),
            'StructuralSDefense reaches the maximum-twelve theorem or the lower half')
    require({n for n, (_, m) in dfn.items() if 'Abalone.RWholeComplete' in m} ==
            {'Abalone.StructuralSDefense.' + n for n in DEF_R},
            "Unexpected use of R's non-loss in StructuralSDefense: " +
            str(sorted(n for n, (_, m) in dfn.items() if 'Abalone.RWholeComplete' in m)))
    searched = {n for n, (_, m) in dfn.items() if 'Abalone.UpperSearch' in m or 'Abalone.SearchSolution' in m}
    require(all(n.split('.')[2] in DEF_SEARCH for n in searched),
            'StructuralSDefense: the search must enter only through section 6: ' +
            str(sorted(n for n in searched if n.split('.')[2] not in DEF_SEARCH)))
    reports.update(dfn)
    rnd = parse_reports(output, 'ROUND')
    text = (ROOT / ROUND).read_text(encoding='utf-8')
    expected = {'Abalone.StructuralRound.' + n for n in re.findall(r'^theorem (\S+)', text, re.M)}
    require(expected <= set(rnd), 'No report for ' + ', '.join(sorted(expected - set(rnd))))
    for name, (hits, modules) in rnd.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(modules <= ROUND_MODULES, name + ' reaches ' + ', '.join(sorted(modules - ROUND_MODULES)))
    named = dict(re.findall(r'ROUNDNAMED (\S+) \| \[(.*?)\]', output))
    require(set(named) == set(rnd) and all(not v.strip() for v in named.values()),
            'StructuralRound reaches the strong solution or the level lists: ' + str({k: v for k, v in named.items() if v.strip()}))
    require({n for n, (_, m) in rnd.items() if 'Abalone.RWholeComplete' in m} ==
            {'Abalone.StructuralRound.' + n for n in ROUND_R},
            "Unexpected use of R's non-loss in StructuralRound: " +
            str(sorted(n for n, (_, m) in rnd.items() if 'Abalone.RWholeComplete' in m)))
    require('Abalone.RSourceMatch' in rnd['Abalone.StructuralRound.src_source'][1],
            "src_source was expected to use RSourceCheck.admitted_eq (RSourceMatch.lean)")
    reports.update(rnd)
    bridge = parse_reports(output, 'BRIDGE')
    text = (ROOT / BRIDGE).read_text(encoding='utf-8')
    expected = {'Abalone.StructuralClassBridge.' + n for n in re.findall(r'^theorem (\S+)', text, re.M)}
    require(expected <= set(bridge) and {'Abalone.StructuralClassBridge.' + n for n in BUDGETS | COMPLETE} <= set(bridge),
            'No report for ' + ', '.join(sorted(expected - set(bridge))))
    for name, (hits, modules) in bridge.items():
        require(not hits, name + ' reaches the table: ' + ', '.join(sorted(hits)))
        require(modules <= BRIDGE_MODULES, name + ' reaches ' + ', '.join(sorted(modules - BRIDGE_MODULES)))
    for name in ('W_sWin', 'L_sLoss', 'dbg_W', 'dbg_L'):
        require('Abalone.RWholeComplete' in bridge['Abalone.StructuralClassBridge.' + name][1],
                name + " was expected to use R's non-loss")
    reports.update(bridge)
    uses = re.search(r'CHAPTER_USES \[(.*?)\]', output, re.S)
    require(uses is not None, 'No report of the chapter theorems the bridge names')
    named = {n.strip().rsplit('.', 1)[-1] for n in uses.group(1).split(',') if n.strip()}
    require(not named, 'The bridge names ' + ', '.join(sorted(named)))
    return reports, sorted(n for n in bridge if n.rsplit('.', 1)[-1] in BUDGETS), sorted(named)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--static-only', action='store_true')
    parser.add_argument('--skip-replay', action='store_true',
                        help='stop before the kernel replay; the record says PASS_WITHOUT_REPLAY, not PASS')
    args = parser.parse_args()
    out = args.output.resolve()
    require(out.is_relative_to(ROOT / '.review'), 'Output must be below .review')
    guard_output_directory(out, inputs=[ROOT / n for n in
        ('formal', 'proofs', 'docs', 'verification', 'extensions', 'results', 'history')])
    require(not out.exists(), 'Use a new output directory')
    static_checks()
    if args.static_only:
        print('PASS: chapter and module hashes / no forbidden name or table step in the sources / main theorems present')
        return
    lake = shutil.which(args.lake)
    require(lake is not None, 'Lake not found; provide --lake with its executable path')
    lake = str(Path(lake).resolve())
    names = ['formal/lakefile.toml', 'formal/lean-toolchain', 'formal/lake-manifest.json', *CHAPTERS,
             'verification/structural_classes/check.py', 'verification/structural_classes/fixtures.py',
             'verification/structural_classes/table_free.lean', 'extensions/v3/code/io_utils.py']
    names += [p.relative_to(ROOT).as_posix() for p in sorted(FORMAL.rglob('*.lean')) if '.lake' not in p.parts]
    before = {n: sha(ROOT / n) for n in names}
    out.mkdir(parents=True)
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), lake_executable=lake,
                  source_sha256=before, commands=[],
                  scope="The chapter's structural W/L stated from the rules; its class budgets, theorem DB-G and the inclusion in W and L without the chapter table or a scan; the converse for B by DN-B (Theorem 11's candidates computed from the rules, R's non-loss on the nine for either side), for E wins by E-DIRECT (an entry move with R's non-loss and lemma EF computed on every E board), for S wins by DN-S (every S board computed: a structural S win, or every move keeps the opponent out of L by C0, a safe entry, R's non-loss or one more ply), for S losses by S-CURRENT (every S board computed: a copy of a deep loss, a concession, or the side to move is kept out of L in the same way). No scan of the chapter table remains. Budgets use the existing center and immediate theorems. DN-S and S-CURRENT are proved on every S board; separately, StructuralProse checks on every board the prose's own case analyses (E-DIRECT's rules ED1-ED8 in every frame, its 17 orbits and lemma EF in general; DN-S's ten rows as exactly the S moves into deep losses, and the quiet S moves; S-CURRENT's six double threats, the normal form of the push onto both centers and the thirty inventory cells). StructuralProseRest (2026-11-15) states the rest: S-CURRENT's seven single exits with their printed reasons and as the seven n = 1 cells up to a frame, the threats III/IV of its section 5 on every board (no remaining move: lost within 12 by the search; one: an image of the seven exits; more: R), the search status of the 56 images, and DN-S's reverse moves into the three deep losses (excluded off the board, onto Black, onto Gray, without a Gray center; the rest are exactly the rows, and every S predecessor is one of them). StructuralSDefense (2026-11-19) states S-CURRENT's conclusion: section 5's case split on every S board with R's threat categories (I and n = 0 are concessions, II/V with n >= 1 are R's sources outside X, the S boards of X are deep losses, III/IV with n = 1 are images of the seven exits), the two refuges reaching R's foundation, the side to move's non-loss on every S position that is neither a concession nor a deep loss, and the chapter's route of section 6 with the search's W and L (no residual position of kind A, B's residual positions are R's sources, the library's S0 keeps B and S, the definitions and DN keep N and E; both sides avoid losing; with the search's W and L this conclusion was already known, and the chapter's own residual set is not reached). Section 7 has nothing to formalize. StructuralRound (2026-11-21) states the structural trichotomy without the search: on every live board (120 kernel blocks) the board is a structural win, a structural loss, or held (the side to move ejects, stands on its R source or reaches one within one round of R, and so does the opponent after every move); R's membership is read from the bit table matched with R by RSourceCheck.admitted_eq (RSourceMatch.lean)",
                  stdlib_imports_trusted=True, replay_fresh=False)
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
    required = theorem_names()
    require(required <= dependencies.keys(), 'Unit theorem missing from the axiom audit: ' +
            ', '.join(sorted(required - dependencies.keys())))
    reports, budgets, named = check_reports(run('table-free', ['env', 'lean', '-DautoImplicit=false',
        str(ROOT / 'verification/structural_classes/table_free.lean')]))
    for label, (expected, text, reason) in FIXTURES.items():
        fixture = out / (label + '.lean')
        fixture.write_text(text, encoding='utf8', newline='\n')
        run('fixture:' + label, ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
            '--root=' + str(out), str(fixture)], expected, reason, fixture)
    if not args.skip_replay:
        run('kernel-replay-AbstractGame', ['env', 'leanchecker', 'AbstractGame'])
        run('kernel-replay-Abalone', ['env', 'leanchecker', 'Abalone'])
    require(before == {n: sha(ROOT / n) for n in names}, 'Checked input changed')
    report.update(status='PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS', exit_code=0, input_bytes_unchanged=True,
                  kernel_replay='NOT_RUN' if args.skip_replay else 'PASS',
                  unit_axiom_dependencies={n: dependencies[n] for n in sorted(required)},
                  audited_declarations=len(dependencies), only_standard_axioms=True,
                  table_free_theorems=len(reports), table_free_modules=sorted(set().union(*(m for _, m in reports.values()))),
                  table_free_budgets=budgets, chapter_theorems_named_by_the_bridge=named,
                  positive_fixtures=sum(e == 0 for e, _, _ in FIXTURES.values()),
                  false_claims_rejected=sum(e == 1 for e, _, _ in FIXTURES.values()))
    target.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    if args.skip_replay:
        print('PASS_WITHOUT_REPLAY: chapter and module hashes / strict build / axiom audit / table independence / fixtures; '
              'kernel replay NOT_RUN')
    else:
        print('PASS: chapter and module hashes / strict build / axiom audit / table independence / fixtures / both library replays')


if __name__ == '__main__':
    main()
