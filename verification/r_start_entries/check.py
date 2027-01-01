"""Strict build, axiom audit, dependency check, fixtures and kernel replay for R's central starts.

Runs the pinned Lake on formal/ without rewriting any input. `Abalone.RStartCentral` is the Lean side
of sections 1-4 of proofs_v2/R_START_ENTRIES.ko.md: one definition per item of the chapter, one Black
move per start (the rule's move; the kernel only confirms that it is an actual move and where it
lands), and the kernel check on every live board in 120 blocks, one per Black triple. Every theorem of
the module must use only the standard axioms and stay away from R's existing non-loss proofs
(RWhole..., RColorNonloss, the old RBase..., REntry... and RGate... modules), R's source tables, the
search, the chapter, level and distance tables and the strong solution. The existing whole-R non-loss
theorem is the control: the same report must flag it.
Since 2026-11-30 formal/Abalone.lean imports the module (verification/v2_library); the build still names it.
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
import itertools

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'formal'
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(HERE))
from extensions.v3.code.io_utils import guard_output_directory
from fixtures import FIXTURES

MODULE = 'formal/Abalone/RStartCentral.lean'
MODULE_SHA = '3add2c734550b248b7dddde9cae55ed34077a6f939705fb31cabd4e7613817e3'  # pinned 2026-11-26 after review
CHAPTER = 'proofs_v2/R_START_ENTRIES.ko.md'
# Sections 1-4 of the chapter, the part this unit proves. Pinned 2026-11-26 after review: at commit b4dece8
# the whole chapter had SHA-256 43f7d97b...; unit B (RStartOuter, verification/r_start_outer) added section 5
# and changed sections 0, 6-8; sections 1-4 stayed byte for byte the same (80b1a2e2...). Re-pinned 2026-11-27:
# section 1.1 gained the fourth reason (NV) for "not an R start"; nothing else in sections 1-4 changed.
CHAPTER_PART = ('## 1. R 출발과 구간', '## 5. 바깥 출발')
CHAPTER_SHA = '32743e7ad24d342c3947657544c041b4fdfcd45c9a2d779d06f5994e98abc9f3'
# The previous unit is used as it was committed.
UPSTREAM = {
    'formal/Abalone/RBaseGates.lean': '3e973e795893b1347123777757366bcabc9e080964126d4f79c1b9b9734e887f',
    'proofs_v2/R_BRACE_AND_GATES.ko.md': '3f724862eabf62591bace684801a77b023a02958ead07027e46fd8abb41e5350',
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
# Modules the unit may reach: those of the previous unit, that unit, and this module.
MODULES = {
    'Abalone.RGeometry', 'Abalone.Rules', 'Abalone.RMemory', 'Abalone.RSource', 'Abalone.XBaseGeometry',
    'Abalone.ImmediateCertificate', 'Abalone.ImmediateWin', 'Abalone.CenterCertificate', 'Abalone.CenterWin',
    'Abalone.RBaseGates', 'Abalone.RStartCentral',
}
FORBIDDEN_MODULES = {
    'Abalone.RWholeComplete', 'Abalone.RWholeHandoff', 'Abalone.RColorNonloss', 'Abalone.RBaseAdmission',
    'Abalone.RBaseCertificate', 'Abalone.RBaseGeometry', 'Abalone.RBaseNonloss', 'Abalone.REntryCertificate',
    'Abalone.REntryGeometry', 'Abalone.RGateCertificate', 'Abalone.RGateComplete', 'Abalone.RGateGeometry',
    'Abalone.RGateHandoff', 'Abalone.RGame', 'Abalone.RSourceCheck', 'Abalone.RSourceTable',
    'Abalone.RSourceFamilies', 'Abalone.RSourceMatch', 'Abalone.UpperSearch', 'Abalone.SearchSolution',
    'Abalone.LevelTable', 'Abalone.LevelCheck', 'Abalone.DistanceTable', 'Abalone.StructuralChapterTable',
    'Abalone.StrongSolution',
}
MAIN = {'startCheck_all', 'start_checked', 'start_good', 'start_quiet', 'start_not_after', 'first_move', 'start_move', 'start_target', 'theorem_S', 'startChosen_legal',
        'start_after', 'start_plays_rule', 'start_ranked', 'arrival_safe', 'reach_arrived', 'later_safe',
        'strategy_safe', 'nonloss', 'handoff_by_seven'}
DEFS = {'nineShapes', 'rowShapes', 'w1Rule', 'seRule', 'spRule', 'startRule', 'startShapes', 'startMove',
        'startTarget', 'central', 'good', 'startCheck', 'Start', 'startChosen', 'After', 'startRegion', 'later',
        'strategy'}
TRIPLES = [''.join(c) for c in itertools.combinations('abcdefghij', 3)]
CONTROL = 'Abalone.RWhole.nonloss'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bare_source(file):
    text = (ROOT / file).read_text(encoding='utf-8')
    return re.sub(r'--[^\n]*', '', re.sub(r'/\-.*?\-/', '', text, flags=re.S))


def declared(text):
    theorems = set(re.findall(r'^theorem (\S+)', text, re.M))
    defs = set(re.findall(r'^(?:noncomputable )?(?:def|abbrev|structure) (\S+)', text, re.M))
    return theorems, defs


def static_checks():
    if MODULE_SHA is not None:
        require(sha(ROOT / MODULE) == MODULE_SHA, 'RStartCentral changed; review it and update MODULE_SHA')
    if CHAPTER_SHA is not None:
        whole = (ROOT / CHAPTER).read_bytes().decode('utf-8')
        part = whole[whole.index(CHAPTER_PART[0]):whole.index(CHAPTER_PART[1])]
        require(hashlib.sha256(part.encode('utf-8')).hexdigest() == CHAPTER_SHA,
                'Sections 1-4 of the chapter changed; review them and update CHAPTER_SHA')
    for name, value in UPSTREAM.items():
        require(sha(ROOT / name) == value, 'The previous unit changed: ' + name)
    text = bare_source(MODULE)
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b|debug\.skipKernelTC')
    require(forbidden.search(text) is None, 'Forbidden proof shortcut')
    for name in ('RWhole', 'RColorNonloss', 'RFoundation', 'RGate', 'REntry', 'RSourceTable', 'RSourceCheck',
                 'UpperSearch', 'SearchSolution', 'LevelTable', 'LevelCheck', 'DistanceTable', 'StrongSolution',
                 'StructuralChapter'):
        require(name not in text, 'The module names ' + name)
    require(re.findall(r'^import (\S+)', text, re.M) == ['Abalone.RBaseGates', 'Abalone.RSource'],
            'Unexpected imports')
    blocks = re.findall(r'^theorem s_(\w+) : rowAll startCheck \(CellSet\.ofList \[(\w),(\w),(\w)\]\) = true := '
                        r'by decide \+kernel$', text, re.M)
    require([b[0] for b in blocks] == TRIPLES and all(b[0] == ''.join(b[1:]) for b in blocks),
            'The kernel blocks are not exactly the 120 Black triples in order')
    proof = text[text.index('theorem startCheck_all'):text.index('def Start')]
    require(re.findall(r'\bs_(\w{3})\b', proof) == TRIPLES, 'startCheck_all does not join every block')
    theorems, defs = declared(text)
    require({'s_' + t for t in TRIPLES} | MAIN == theorems, 'Theorem list differs: ' +
            ', '.join(sorted(theorems ^ ({'s_' + t for t in TRIPLES} | MAIN))))
    require(DEFS <= defs, 'Missing definitions: ' + ', '.join(sorted(DEFS - defs)))
    # Every Lean name of the chapter's section 8.1 (this unit's part of section 8; 8.2 belongs to unit B and
    # its checker) exists in the module, the previous unit or R's definition.
    chapter = (ROOT / CHAPTER).read_text(encoding='utf-8')
    section = chapter[chapter.index('## 8. Lean'):chapter.index('### 8.2')]
    named = set(re.findall(r'`([A-Za-z_][A-Za-z_0-9]*)`', section))
    known = defs | theorems | {'RBaseGates', 'RSource'}
    for other in ('formal/Abalone/RBaseGates.lean', 'formal/Abalone/RSource.lean'):
        known |= set().union(*declared(bare_source(other)))
    require(not named - known, 'The chapter names undefined Lean items: ' + ', '.join(sorted(named - known)))


def parse_reports(output):
    reports = {}
    for name, hits, modules, axioms in re.findall(r'REPORT (\S+) \| \[(.*?)\] \| \[(.*?)\] \| \[(.*?)\]', output, re.S):
        split = lambda body: {v.strip() for v in body.split(',') if v.strip()}
        reports[name] = (split(hits), split(modules), split(axioms))
    return reports


def check_reports(output):
    reports = parse_reports(output)
    control = reports.pop(CONTROL, None)
    require(control is not None and CONTROL in control[0] and control[1] & FORBIDDEN_MODULES,
            'The control was not flagged')
    expected = {'Abalone.RStartCentral.' + n for n in MAIN | {'s_' + t for t in TRIPLES}}
    require(expected <= set(reports), 'Theorems without a report: ' + ', '.join(sorted(expected - set(reports))))
    # The other reports are declarations Lean generates itself (proof terms, equation lemmas, structure
    # lemmas, private match lemmas); they get the same module and axiom checks below.
    generated = re.compile(r'^(_private\.Abalone\.RStartCentral\.0\.)?Abalone\.RStartCentral\.[\w.]+?'
                           r'(\._(proof|simp)_[\d_]+|\.eq_\d+|\.mk\.(inj|injEq|sizeOf_spec)|\.match_\d+\.eq_\d+)$')
    odd = sorted(n for n in set(reports) - expected if not generated.match(n))
    require(not odd, 'Reports for unexpected declarations: ' + ', '.join(odd))
    for name, (hits, modules, axioms) in reports.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(modules <= MODULES, name + ' reaches ' + ', '.join(sorted(modules - MODULES)))
        require(not modules & FORBIDDEN_MODULES, name + ' reaches a forbidden module')
        require(axioms <= ALLOWED, 'Nonstandard axiom in ' + name + ': ' + str(sorted(axioms)))
    return reports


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
    static_checks()
    if args.static_only:
        print('PASS: no forbidden name or shortcut / previous unit unchanged / 120 blocks joined / '
              'theorem and definition lists / chapter names')
        return
    lake = shutil.which(args.lake)
    require(lake is not None, 'Lake not found; provide --lake with its executable path')
    lake = str(Path(lake).resolve())
    names = ['formal/lakefile.toml', 'formal/lean-toolchain', 'formal/lake-manifest.json', CHAPTER,
             'verification/r_start_entries/check.py', 'verification/r_start_entries/fixtures.py',
             'verification/r_start_entries/deps.lean', 'extensions/v3/code/io_utils.py']
    names += [p.relative_to(ROOT).as_posix() for p in sorted(FORMAL.rglob('*.lean')) if '.lake' not in p.parts]
    before = {n: sha(ROOT / n) for n in names}
    out.mkdir(parents=True)
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), lake_executable=lake,
                  source_sha256=before, commands=[],
                  scope="R's central starts (proofs_v2/R_START_ENTRIES.ko.md, sections 1-4) in "
                        "Abalone.RStartCentral: Theorem S (at an R start where Black has a W1 or holds exactly one "
                        "centre, the rule's move is legal and lands on a W1 arrival or on the base or a gate of "
                        "height at most 3) and Corollary R for these starts (Black does not lose; every play of 7 "
                        "plies or more has handed over to the base's or a win's strategy). The first move is the "
                        "rule's move; the kernel confirms it on every live board (120 blocks). R membership is "
                        "computed from its definition. The outer starts (Black without a centre and without a W1) "
                        "are not part of this unit.",
                  stdlib_imports_trusted=True)
    target = out / 'EXECUTIONS.json'
    env = dict(os.environ, PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1', LEAN_NUM_THREADS='1')

    def run(label, extra, expected=0, reason=None, fixture=None):
        cmd = [lake, *extra]
        start = time.time()
        proc = subprocess.run(cmd, cwd=FORMAL, env=env, capture_output=True, text=True, encoding='utf-8',
                              errors='replace', stdin=subprocess.DEVNULL,
                              creationflags=getattr(subprocess, 'BELOW_NORMAL_PRIORITY_CLASS', 0))
        entry = dict(label=label, command=cmd, cwd=str(FORMAL), exit_code=proc.returncode,
                     expected_exit_code=expected, seconds=round(time.time() - start, 3),
                     stdout=proc.stdout, stderr=proc.stderr)
        if fixture is not None:
            entry.update(fixture_sha256=sha(fixture), expected_diagnostic=reason)
        report['commands'].append(entry)
        ok = (proc.returncode == 0) if expected == 0 else (proc.returncode != 0)
        report['status'] = 'RUNNING' if ok else 'FAIL'
        target.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
        print(label, 'exit', proc.returncode, 'seconds', round(time.time() - start), flush=True)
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
    run('strict-build', ['build', 'Abalone.RStartCentral', 'Abalone.RWholeComplete'])
    reports = check_reports(run('dependencies-and-axioms', ['env', 'lean', '-DautoImplicit=false',
                                                            str(HERE / 'deps.lean')]))
    for label, (expected, text, reason) in FIXTURES.items():
        fixture = out / (label + '.lean')
        fixture.write_text(text, encoding='utf8', newline='\n')
        run('fixture:' + label, ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
            '--root=' + str(out), str(fixture)], expected, reason, fixture)
    if not args.skip_replay:
        run('kernel-replay-RStartCentral', ['env', 'leanchecker', 'Abalone.RStartCentral'])
    require(before == {n: sha(ROOT / n) for n in names}, 'Checked input changed')
    report.update(status='PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS', exit_code=0, input_bytes_unchanged=True,
                  kernel_replay='NOT_RUN' if args.skip_replay else 'PASS (module Abalone.RStartCentral)',
                  theorems=len(reports), modules=sorted(set().union(*(m for _, m, _ in reports.values()))),
                  axioms=sorted(set().union(*(a for _, _, a in reports.values()))),
                  positive_fixtures=sum(e == 0 for e, _, _ in FIXTURES.values()),
                  false_claims_rejected=sum(e == 1 for e, _, _ in FIXTURES.values()))
    target.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(('PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS') +
          ': static checks / strict build / dependencies and axioms / fixtures' +
          ('' if args.skip_replay else ' / kernel replay of the module'))


if __name__ == '__main__':
    main()
