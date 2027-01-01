"""Strict build, axiom audit, dependency check, fixtures and kernel replay for R's base and seven gates.

Runs the pinned Lake on formal/ without rewriting any input. `Abalone.RBaseGates` is the Lean side of
proofs_v2/R_BRACE_AND_GATES.ko.md: one definition per item of the chapter, one Black move per Black
turn (the rule's move; the kernel only confirms that it is an actual move), and the kernel check on
every live board in 120 blocks, one per Black triple. Every theorem of the module must use only the
standard axioms and stay away from R's existing non-loss proofs (RWhole..., RColorNonloss, the old
RBase... and RGate... modules), the search, the chapter, level and distance tables and the strong
solution. The old R base's non-loss theorem is the control: the same report must flag it.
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

MODULE = 'formal/Abalone/RBaseGates.lean'
MODULE_SHA = '3e973e795893b1347123777757366bcabc9e080964126d4f79c1b9b9734e887f'  # pinned 2026-11-26 after review
CHAPTER = 'proofs_v2/R_BRACE_AND_GATES.ko.md'
CHAPTER_SHA = '3f724862eabf62591bace684801a77b023a02958ead07027e46fd8abb41e5350'  # pinned 2026-11-26 after review
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
# Modules the unit may reach: the rules, the geometry, the fourteen ejection patterns, the move list,
# the triple list, and the existing immediate and centre wins.
MODULES = {
    'Abalone.RGeometry', 'Abalone.Rules', 'Abalone.RMemory', 'Abalone.RSource', 'Abalone.XBaseGeometry',
    'Abalone.ImmediateCertificate', 'Abalone.ImmediateWin', 'Abalone.CenterCertificate', 'Abalone.CenterWin',
    'Abalone.RBaseGates',
}
FORBIDDEN_MODULES = {
    'Abalone.RWholeComplete', 'Abalone.RWholeHandoff', 'Abalone.RColorNonloss', 'Abalone.RBaseAdmission',
    'Abalone.RBaseCertificate', 'Abalone.RBaseGeometry', 'Abalone.RBaseNonloss', 'Abalone.RGateCertificate',
    'Abalone.RGateComplete', 'Abalone.RGateGeometry', 'Abalone.RGateHandoff', 'Abalone.RGame',
    'Abalone.UpperSearch', 'Abalone.SearchSolution', 'Abalone.LevelTable', 'Abalone.LevelCheck',
    'Abalone.DistanceTable', 'Abalone.StructuralChapterTable', 'Abalone.StrongSolution',
}
MAIN = {'everyBoard_at', 'tripleWords_eq', 'check_all', 'level_guard', 'guard_of_base', 'level_base', 'check_at',
        'ready_live', 'ready_turn', 'ready_target', 'ready_mono', 'gray_step', 'rule_move', 'chosen_legal',
        'w0_nonloss', 'w1_nonloss', 'exit_nonloss', 'zero_lt', 'baseH_ready', 'base_target', 'base_plays_rule',
        'base_nonloss', 'theorem_B', 'arrive_nonloss', 'gateH_ready', 'gate_target', 'gate_plays_rule',
        'rank_gray', 'rank_black', 'gate_ranked', 'theorem_G', 'gate_nonloss', 'gate_heights'}
DEFS = {'isWord', 'frameOf', 'go', 'pushFG', 'braced', 'sevenShapes', 'braceRule', 'preBlockRows', 'preBlock',
        'centerPush', 'permitted', 'braceBase', 'cycles', 'cycle', 'base', 'cycleRule', 'gates', 'gateAt',
        'gateRule', 'ruleShapes', 'rule', 'blackMove', 'ruleTarget', 'outside', 'level', 'centerSafe', 'bound',
        'answers', 'check', 'ready', 'W0', 'W1', 'Exit', 'BaseH', 'GateH', 'Arrive', 'rank'}
TRIPLES = [''.join(c) for c in itertools.combinations('abcdefghij', 3)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bare_source(file):
    text = (ROOT / file).read_text(encoding='utf-8')
    return re.sub(r'--[^\n]*', '', re.sub(r'/\-.*?\-/', '', text, flags=re.S))


def static_checks():
    if MODULE_SHA is not None:
        require(sha(ROOT / MODULE) == MODULE_SHA, 'RBaseGates changed; review it and update MODULE_SHA')
    if CHAPTER_SHA is not None:
        require(sha(ROOT / CHAPTER) == CHAPTER_SHA, 'The chapter changed; review it and update CHAPTER_SHA')
    text = bare_source(MODULE)
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b|debug\.skipKernelTC')
    require(forbidden.search(text) is None, 'Forbidden proof shortcut')
    for name in ('RWhole', 'RColorNonloss', 'RFoundation', 'RGate', 'UpperSearch', 'SearchSolution', 'LevelTable',
                 'LevelCheck', 'DistanceTable', 'StrongSolution', 'StructuralChapter'):
        require(name not in text, 'The module names ' + name)
    require(re.findall(r'^import (\S+)', text, re.M) ==
            ['Abalone.RSource', 'Abalone.CenterWin', 'Abalone.ImmediateWin', 'AbstractGame.Rank'], 'Unexpected imports')
    blocks = re.findall(r'^theorem c_(\w+) : rowAll check \(CellSet\.ofList \[(\w),(\w),(\w)\]\) = true := by decide \+kernel$',
                        text, re.M)
    require([b[0] for b in blocks] == TRIPLES and all(b[0] == ''.join(b[1:]) for b in blocks),
            'The kernel blocks are not exactly the 120 Black triples in order')
    proof = text[text.index('theorem check_all'):text.index('theorem level_guard')]
    require(re.findall(r'\bc_(\w{3})\b', proof) == TRIPLES, 'check_all does not join every block')
    theorems = set(re.findall(r'^theorem (\S+)', text, re.M))
    require({'c_' + t for t in TRIPLES} | MAIN == theorems, 'Theorem list differs: ' +
            ', '.join(sorted(theorems ^ ({'c_' + t for t in TRIPLES} | MAIN))))
    defs = set(re.findall(r'^(?:noncomputable )?(?:def|abbrev|structure) (\S+)', text, re.M))
    require(DEFS <= defs, 'Missing definitions: ' + ', '.join(sorted(DEFS - defs)))
    # Every Lean name of the chapter's section 8 exists in the module.
    chapter = (ROOT / CHAPTER).read_text(encoding='utf-8')
    section = chapter[chapter.index('## 8. Lean'):]
    named = set(re.findall(r'`([A-Za-z_][A-Za-z_0-9]*)`', section))
    outside_module = {'ImmediateWin', 'transform'}
    missing = {n for n in named - outside_module if n not in defs | theorems}
    require(not missing, 'The chapter names undefined Lean items: ' + ', '.join(sorted(missing)))


def parse_reports(output):
    reports = {}
    for name, hits, modules, axioms in re.findall(r'REPORT (\S+) \| \[(.*?)\] \| \[(.*?)\] \| \[(.*?)\]', output, re.S):
        split = lambda body: {v.strip() for v in body.split(',') if v.strip()}
        reports[name] = (split(hits), split(modules), split(axioms))
    return reports


def check_reports(output):
    reports = parse_reports(output)
    control = reports.pop('Abalone.RFoundation.nonloss', None)
    require(control is not None and 'Abalone.RFoundation.nonloss' in control[0] and
            'Abalone.RBaseNonloss' in control[1], 'The control was not flagged')
    expected = {'Abalone.RBaseGates.' + n for n in MAIN | {'c_' + t for t in TRIPLES}}
    require(expected <= set(reports), 'Theorems without a report: ' + ', '.join(sorted(expected - set(reports))))
    # The other reports are declarations Lean generates itself (proof terms, equation lemmas, structure
    # lemmas, private match lemmas); they get the same module and axiom checks below.
    generated = re.compile(r'^(_private\.Abalone\.RBaseGates\.0\.)?Abalone\.RBaseGates\.[\w.]+?'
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
        print('PASS: no forbidden name or shortcut / 120 blocks joined / theorem and definition lists / chapter names')
        return
    lake = shutil.which(args.lake)
    require(lake is not None, 'Lake not found; provide --lake with its executable path')
    lake = str(Path(lake).resolve())
    names = ['formal/lakefile.toml', 'formal/lean-toolchain', 'formal/lake-manifest.json', CHAPTER,
             'verification/r_brace_gates/check.py', 'verification/r_brace_gates/fixtures.py',
             'verification/r_brace_gates/deps.lean', 'extensions/v3/code/io_utils.py']
    names += [p.relative_to(ROOT).as_posix() for p in sorted(FORMAL.rglob('*.lean')) if '.lake' not in p.parts]
    before = {n: sha(ROOT / n) for n in names}
    out.mkdir(parents=True)
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), lake_executable=lake,
                  source_sha256=before, commands=[],
                  scope="R's base and seven gates (proofs_v2/R_BRACE_AND_GATES.ko.md) in Abalone.RBaseGates: "
                        "Theorem B (Black does not lose on the base: braced allowed Gray turns that are not pre-block "
                        "boards, and the two cycles' anchors) and Theorem G (from a gate of height h Black does not "
                        "lose and every play of 2h plies or more has handed over to the base or a win). Black's move "
                        "is the rule's move; the kernel confirms on every live board (120 blocks) that every Gray "
                        "move from a base or gate board is answered by W0 or by the rule's legal move to a W1 arrival "
                        "or a lower level. The start split and the 7-ply statement are not part of this unit.",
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
    run('strict-build', ['build', 'Abalone.RBaseGates', 'Abalone.RBaseNonloss'])
    reports = check_reports(run('dependencies-and-axioms', ['env', 'lean', '-DautoImplicit=false',
                                                            str(HERE / 'deps.lean')]))
    for label, (expected, text, reason) in FIXTURES.items():
        fixture = out / (label + '.lean')
        fixture.write_text(text, encoding='utf8', newline='\n')
        run('fixture:' + label, ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
            '--root=' + str(out), str(fixture)], expected, reason, fixture)
    if not args.skip_replay:
        run('kernel-replay-RBaseGates', ['env', 'leanchecker', 'Abalone.RBaseGates'])
    require(before == {n: sha(ROOT / n) for n in names}, 'Checked input changed')
    report.update(status='PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS', exit_code=0, input_bytes_unchanged=True,
                  kernel_replay='NOT_RUN' if args.skip_replay else 'PASS (module Abalone.RBaseGates)',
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
