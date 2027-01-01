"""Strict build, axiom audit, dependency check, fixtures and kernel replay for the lower bound 12, for a human reader.

Runs the pinned Lake on formal/ without rewriting any input. `Abalone.LowerHuman` is the Lean side of
proofs_v2/DISTANCE_LOWER.ko.md: one Black move per board from the chapter's table (50 rows in four frames),
a check that is sound for every table, and the kernel's evaluation of that check at V3, V5, the two branch
points and the three roots. Every theorem of the module must use only the standard axioms, stay inside the
previous unit's modules (`r_brace_gates`) and reach none of R's starts, the strong solution, the level and
distance tables, the dodge rule of `LowerDodge` or the old lower-bound proofs. The old proof of the roots'
bound (`LowerPrincipal.h01_no_eleven`) is the control: the same report must flag it. Since 2026-11-30
formal/Abalone.lean imports the module (verification/v2_library); the build still names it.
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
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(HERE))
from extensions.v3.code.io_utils import guard_output_directory
from fixtures import FIXTURES

MODULE = 'formal/Abalone/LowerHuman.lean'
MODULE_SHA = '7999bdbd0df9929fbeb04031b5ee806045c8da5a39fb6dec0045141d743e4e89'  # pinned 2026-11-27 after review
CHAPTER = 'proofs_v2/DISTANCE_LOWER.ko.md'
CHAPTER_SHA = 'fbfeb06e4685bd0bded818c09475a5472c26e592aad1589b1ee7e2aa8fc85c2c'  # the whole chapter; pinned 2026-11-27 after review, re-pinned for the status line
# The previous unit is used as it was committed; the old lower-bound proofs and the library root stay as they are.
UPSTREAM = {
    'formal/Abalone/RBaseGates.lean': '3e973e795893b1347123777757366bcabc9e080964126d4f79c1b9b9734e887f',
    'proofs_v2/R_BRACE_AND_GATES.ko.md': '3f724862eabf62591bace684801a77b023a02958ead07027e46fd8abb41e5350',
    'formal/Abalone/LowerDodge.lean': '420d3a789374bd7c6137b3f24b103ef8e8cbf3781b63bc56a03c16166e6f576b',
    'formal/Abalone/LowerPrincipal.lean': 'b6082824ec7468be563205f31384c60d02849f7010a7ba3d3ce5d91835b8e802',
    'formal/Abalone/DistanceLowerMap.lean': '7a5c1227aa4be4c384172e91a9426e584839d799f123be294a55d05a6ce04792',
    'formal/Abalone.lean': 'e9ab018d61c201f505aa249225721e80effc1f63f3ba83f6ed87a68fcb967921',
}
# Every file below proofs/ (79 files: the chapters and their indexes), as one digest of paths and contents.
PROOFS_SHA = '35696a35c2cafb3a835392c143f3fcfce72f483dda8809feaae320aad61e1d12'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
# The previous unit's modules and this module.
MODULES = {
    'Abalone.RGeometry', 'Abalone.Rules', 'Abalone.RMemory', 'Abalone.RSource', 'Abalone.XBaseGeometry',
    'Abalone.ImmediateCertificate', 'Abalone.ImmediateWin', 'Abalone.CenterCertificate', 'Abalone.CenterWin',
    'Abalone.RBaseGates', 'Abalone.LowerHuman',
}
FORBIDDEN_MODULES = {
    'Abalone.RWholeComplete', 'Abalone.RWholeHandoff', 'Abalone.RColorNonloss', 'Abalone.RBaseNonloss',
    'Abalone.RGame', 'Abalone.RSourceCheck', 'Abalone.RSourceTable', 'Abalone.RStartCentral', 'Abalone.RStartOuter',
    'Abalone.UpperSearch', 'Abalone.SearchSolution', 'Abalone.LevelTable', 'Abalone.LevelCheck',
    'Abalone.DistanceTable', 'Abalone.StrongSolution', 'Abalone.StructuralNamed', 'Abalone.StructuralWin',
    'Abalone.StructuralChapterTable', 'Abalone.BoardSymmetry', 'Abalone.DistanceLowerMap',
    'Abalone.DistanceLowerLines', 'Abalone.CenterLowerLines', 'Abalone.CenterLowerMap', 'Abalone.CenterLowerPairs',
    'Abalone.LowerDodge', 'Abalone.LowerPrincipal',
}
IMPORTS = ['Abalone.RBaseGates', 'AbstractGame.WinTail', 'AbstractGame.Composition']
CHECKS = {'v3_check': 'holdG 3 v3 = true', 'v5_check': 'holdG 5 v5 = true', 'h05_check': 'holdG 9 h05 = true',
          'h04_check': 'holdG 9 h04 = true',
          'roots_check': 'holdB 11 h01 = true ∧ holdB 11 h02 = true ∧ holdB 11 h03 = true'}
TABLE_FACTS = {'rows_length', 'moves_length', 'moves_function', 'moves_no_push'}
MAIN = {'GrayNoWin.zero', 'GrayNoWin.down', 'GrayNoWin.ended', 'GrayNoWin.of_nonloss', 'GrayNoWin.loser',
        'GrayNoWin.winner', 'turn_after', 'after_black', 'black_one', 'closes_nonloss', 'holdG_sound_of',
        'holdWith_sound', 'holdGWith_sound', 'hold_sound', 'holdG_sound', 'v3_no_four', 'v5_no_six',
        'h05_no_ten', 'h04_no_ten', 'h01_no_eleven', 'h02_no_eleven', 'h03_no_eleven'} | set(CHECKS) | TABLE_FACTS
DEFS = {'Pos', 'GrayNoWin', 'rows', 'board', 'movesIn', 'moves', 'replyIn', 'closes', 'holdWith', 'holdGWith',
        'holdB', 'holdG', 'mk', 'v3', 'v5', 'h05', 'h04', 'h01', 'h02', 'h03'}
# The theorems' statements, as written in the module.
STATEMENTS = {
    'v3_no_four': 'GrayNoWin v3 4', 'v5_no_six': 'GrayNoWin v5 6', 'h05_no_ten': 'GrayNoWin h05 10',
    'h04_no_ten': 'GrayNoWin h04 10',
    'h01_no_eleven': '¬ ∃ σ : Strategy Rules.game .second, WinWithin σ h01 11',
    'h02_no_eleven': '¬ ∃ σ : Strategy Rules.game .second, WinWithin σ h02 11',
    'h03_no_eleven': '¬ ∃ σ : Strategy Rules.game .second, WinWithin σ h03 11',
}
POSITIONS = {'v3': ('aci', 'bef', 'second'), 'v5': ('abj', 'efg', 'second'), 'h05': ('afh', 'deg', 'second'),
             'h04': ('fhj', 'abd', 'second'), 'h01': ('abh', 'deg', 'first'), 'h02': ('ach', 'deg', 'first'),
             'h03': ('chj', 'abd', 'first')}
CONTROL = 'Abalone.LowerPrincipal.h01_no_eleven'
# What the control must be caught by, besides itself and its own module.
CONTROL_HITS = {'Abalone.RSource.protectedSource', 'Abalone.LowerDodge.dodge_iff', 'Abalone.LowerPrincipal.replies'}
CONTROL_MODULES = {'Abalone.LowerDodge', 'Abalone.DistanceLowerMap'}
FIXTURE_COUNTS = (3, 16)  # positive entries, false claims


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


def lean_rows(text):
    body = text[text.index('def rows'):text.index('def board')]
    cells = r'\[(\w),(\w),(\w)\]'
    return [(''.join(r[0:3]), ''.join(r[3:6]), ''.join(r[6:9]))
            for r in re.findall(r'\(' + cells + ', ' + cells + ', ' + cells + r'\)', body)]


def chapter_rows(chapter):
    section = chapter[chapter.index('### 9.3'):]
    found = re.findall(r'^\| (\d+) \| `([a-j]{3})/([a-j]{3});흑` \| ([a-j]{1,2})→([a-j]{1,2}) \| '
                       r'`([a-j]{3})/([a-j]{3});회` \| [^|\n]+ \|$', section, re.M)
    return found


def static_checks():
    if MODULE_SHA is not None:
        require(sha(ROOT / MODULE) == MODULE_SHA, 'LowerHuman changed; review it and update MODULE_SHA')
    if CHAPTER_SHA is not None:
        require(sha(ROOT / CHAPTER) == CHAPTER_SHA, 'The chapter changed; review it and update CHAPTER_SHA')
    for name, value in UPSTREAM.items():
        require(sha(ROOT / name) == value, 'A file this unit must not change has changed: ' + name)
    require(proofs_digest() == (79, PROOFS_SHA), 'proofs/ changed')
    text = bare_source(MODULE)
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b'
                           r'|debug\.skipKernelTC')
    require(forbidden.search(text) is None, 'Forbidden proof shortcut')
    for name in ('RSource', 'RWhole', 'RColorNonloss', 'RStart', 'StrongSolution', 'DistanceLower', 'DistanceTable',
                 'LowerDodge', 'LowerPrincipal', 'CenterLower', 'StructuralNamed', 'StructuralWin', 'BoardSymmetry',
                 'LevelCheck', 'LevelTable', 'UpperSearch', 'SearchSolution', 'everyBoard', 'dodge', 'noExit'):
        require(name not in text, 'The module names ' + name)
    require(re.findall(r'^import (\S+)', text, re.M) == IMPORTS, 'Unexpected imports')
    # The kernel evaluates exactly the five checks and the four table facts.
    kernel = re.findall(r'^theorem (\S+) : ([^\n]*?) :=\s*(?:by\s*)?decide \+kernel$', text, re.M)
    require({n: s.strip() for n, s in kernel if n in CHECKS} == CHECKS, 'The kernel checks are not the five checks')
    require({n for n, _ in kernel} == set(CHECKS) | TABLE_FACTS, 'Unexpected kernel evaluations')
    require(text.count('decide +kernel') == len(CHECKS) + len(TABLE_FACTS), 'decide +kernel outside the checks')
    require('def holdB : Nat → Pos → Bool := holdWith moves' in text and
            'def holdG : Nat → Pos → Bool := holdGWith moves' in text and
            'def moves : List (Board × Board) := movesIn Frame4.all rows' in text, 'The chapter table is not used')
    for name, statement in STATEMENTS.items():
        require(re.search(r'^theorem ' + re.escape(name) + r' : ' + re.escape(statement) + ' :=', text, re.M),
                'Statement differs: ' + name)
    for name, (bl, gr, turn) in POSITIONS.items():
        cells = lambda w: '[' + ','.join(w) + ']'
        require('def ' + name + ' : Pos := mk ' + cells(bl) + ' ' + cells(gr) + ' .' + turn + ' (by decide)' in text,
                'Position differs: ' + name)
    theorems, defs = declared(text)
    require(theorems == MAIN, 'Theorem list differs: ' + ', '.join(sorted(theorems ^ MAIN)))
    require(defs == DEFS, 'Definition list differs: ' + ', '.join(sorted(defs ^ DEFS)))
    # The chapter's table in 9.3 is the module's rows, in order; each move label names the cells that change.
    chapter = (ROOT / CHAPTER).read_text(encoding='utf-8')
    rows = lean_rows(text)
    table = chapter_rows(chapter)
    require(len(rows) == 50 and [int(r[0]) for r in table] == list(range(1, 51)), 'The table does not have 50 rows')
    for (bl, gr, to), (_, cbl, cgr, src, dst, cto, cgr2) in zip(rows, table):
        require((bl, gr, gr) == (cbl, cgr, cgr2) and ''.join(sorted(to)) == cto,
                'Row differs from the chapter: ' + bl + '/' + gr)
        require(set(bl) - set(to) == set(src) - set(dst) and set(to) - set(bl) == set(dst) - set(src)
                and set(src) <= set(bl) and not set(gr) & set(to), 'Move label does not fit: ' + bl + '/' + gr)
    # Every Lean name of the chapter's section 9 (dotted names too) is a declaration of the module, of the
    # previous unit's RBaseGates, RSource, RMemory or of Rules, or the name of an actual module.
    section = chapter[chapter.index('## 9. Lean'):]
    named = set(re.findall(r'`([A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*)`', section))
    modules = {p.relative_to(FORMAL).with_suffix('').as_posix().replace('/', '.')
               for p in FORMAL.rglob('*.lean') if '.lake' not in p.parts}
    modules |= {m.split('.', 1)[1] for m in modules if m.startswith('Abalone.')}
    decls = {'': defs | theorems}
    for space in ('RBaseGates', 'RSource', 'RMemory', 'Rules'):
        decls[space] = set().union(*declared(bare_source('formal/Abalone/' + space + '.lean')))
    def known(name):
        if name in modules or name in decls['']:
            return True
        space, _, last = name.rpartition('.')
        return any(last in v for k, v in decls.items() if k) if not space else last in decls.get(space, set())
    unknown = sorted(n for n in named if not known(n))
    require(not unknown, 'The chapter names undefined Lean items: ' + ', '.join(unknown))


def parse_reports(output):
    reports = {}
    for name, hits, modules, axioms in re.findall(r'REPORT (\S+) \| \[(.*?)\] \| \[(.*?)\] \| \[(.*?)\]', output, re.S):
        split = lambda body: {v.strip() for v in body.split(',') if v.strip()}
        reports[name] = (split(hits), split(modules), split(axioms))
    return reports


def check_reports(output):
    reports = parse_reports(output)
    control = reports.pop(CONTROL, None)
    require(control is not None and CONTROL_HITS <= control[0] and CONTROL_MODULES <= control[1],
            'The control was not flagged')
    expected = {'Abalone.LowerHuman.' + n for n in MAIN}
    require(expected <= set(reports), 'Theorems without a report: ' + ', '.join(sorted(expected - set(reports))))
    # The other reports are declarations Lean generates itself (proof terms, equation lemmas, match lemmas);
    # they get the same module and axiom checks below.
    generated = re.compile(r'^(_private\.Abalone\.LowerHuman\.0\.)?Abalone\.LowerHuman\.[\w.]+?'
                           r'(\._(proof|simp)_[\d_]+|\.eq_\d+|\.eq_def|\.match_\d+\.eq_\d+|\.induct)$')
    odd = sorted(n for n in set(reports) - expected if not generated.match(n))
    require(not odd, 'Reports for unexpected declarations: ' + ', '.join(odd))
    for name, (hits, modules, axioms) in reports.items():
        require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
        require(modules <= MODULES, name + ' reaches ' + ', '.join(sorted(modules - MODULES)))
        require(not modules & FORBIDDEN_MODULES, name + ' reaches a forbidden module')
        require(axioms <= ALLOWED, 'Nonstandard axiom in ' + name + ': ' + str(sorted(axioms)))
    return reports, control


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
        print('PASS: no forbidden name or shortcut / imports / pinned files unchanged / five kernel checks / '
              'statements and positions / theorem and definition lists / the chapter table is the rows / chapter names')
        return
    lake = shutil.which(args.lake)
    require(lake is not None, 'Lake not found; provide --lake with its executable path')
    lake = str(Path(lake).resolve())
    names = ['formal/lakefile.toml', 'formal/lean-toolchain', 'formal/lake-manifest.json', CHAPTER,
             'verification/lower_human/check.py', 'verification/lower_human/fixtures.py',
             'verification/lower_human/deps.lean', 'extensions/v3/code/io_utils.py']
    names += [p.relative_to(ROOT).as_posix() for p in sorted(FORMAL.rglob('*.lean')) if '.lake' not in p.parts]
    before = {n: sha(ROOT / n) for n in names}
    out.mkdir(parents=True)
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), lake_executable=lake,
                  source_sha256=before, commands=[],
                  scope='The lower bound 12 (proofs_v2/DISTANCE_LOWER.ko.md) in Abalone.LowerHuman: Gray cannot '
                        'win within 4 plies at V3 aci/bef;G, within 6 at V5 abj/efg;G, within 10 at afh/deg;G and '
                        'fhj/abd;G, and within 11 at the roots abh/deg;B, ach/deg;B, chj/abd;B. The check is sound '
                        'for every table of Black moves; the kernel evaluates it with the chapter table (50 rows in '
                        'four frames), Gray moves and Black moves taken from Rules.successors, and W0, W1, the base '
                        'and the gates from RBaseGates.',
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
                    'unknown identifier' not in low and 'file does not exist' not in low and
                    'maximum recursion' not in low and 'deep recursion' not in low and 'heartbeats' not in low,
                    'Import, name or resource failure is not a false-claim rejection: ' + label)
        return proc.stdout

    version = run('version', ['env', 'lean', '--version'])
    require('version 4.35.0,' in version, 'Wrong Lean version')
    run('strict-build', ['build', 'Abalone.LowerHuman', 'Abalone.LowerPrincipal'])
    reports, control = check_reports(run('dependencies-and-axioms', ['env', 'lean', '-DautoImplicit=false',
                                                                     str(HERE / 'deps.lean')]))
    for label, (expected, text, reason) in FIXTURES.items():
        fixture = out / (label + '.lean')
        fixture.write_text(text, encoding='utf8', newline='\n')
        run('fixture:' + label, ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
            '--root=' + str(out), str(fixture)], expected, reason, fixture)
    if not args.skip_replay:
        run('kernel-replay-LowerHuman', ['env', 'leanchecker', 'Abalone.LowerHuman'])
    require(before == {n: sha(ROOT / n) for n in names}, 'Checked input changed')
    report.update(status='PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS', exit_code=0, input_bytes_unchanged=True,
                  kernel_replay='NOT_RUN' if args.skip_replay else 'PASS (module Abalone.LowerHuman)',
                  theorems=len(reports), modules=sorted(set().union(*(m for _, m, _ in reports.values()))),
                  axioms=sorted(set().union(*(a for _, _, a in reports.values()))),
                  control=dict(name=CONTROL, flagged_names=sorted(control[0]),
                               forbidden_modules=sorted(control[1] & FORBIDDEN_MODULES)),
                  positive_fixtures=sum(e == 0 for e, _, _ in FIXTURES.values()),
                  false_claims_rejected=sum(e == 1 for e, _, _ in FIXTURES.values()))
    target.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(('PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS') +
          ': static checks / strict build / dependencies and axioms / fixtures' +
          ('' if args.skip_replay else ' / kernel replay of the module'))


if __name__ == '__main__':
    main()
