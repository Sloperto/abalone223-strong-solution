"""Strict build, axiom audit, table independence, fixtures and kernel replay for StructuralArgument.

Runs the pinned Lake on formal/ without rewriting any input. Beyond the usual steps it asks
Lean which constants each argument theorem reaches, and refuses any reach into the chapter's
table, the claim scan, or a certificate. The scanning proof of slow C1 is the control: the
same report must flag it.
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

UNIT_FILE = 'formal/Abalone/StructuralArgument.lean'
MODULE_SHA = 'c207bfb33365725cc8ae710e8fab32647675055785d3dc012d98ebe870aa92f8'
CHAPTER = 'proofs/STRUCTURAL_DISTANCE_BOUND.md'
CHAPTER_SHA = 'ccfcf0c11a23294f0c5b02ff9183ba5f1e6b07cd3aef9f1cb4aab2981328261c'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
MAIN = {'slow_c1', 'q8', 'w9', 'q_a', 'q_b', 'qstar_pre', 'n_deep_pre', 'n_xstar_pre', 'e_long_pre', 'rows_are_moves',
        'q_le_ten', 'entry_le_eleven', 'shallow_ok', 'bypass_ok', 'six_concessions', 'np_evidence',
        'sq_ok', 'deep_rows_real', 'deep_rest', 'deep_copies', 'deep_win_moves', 'x_star_entries', 'long_copies'}
BUDGETS = {'base_won', 'q_won', 'entry_won', 'q8_won', 'w9_won', 'qp1_within', 'np_won',
           'deep_loss_within', 'deep_win_within', 'x_star_within', 'long_loss_within'}
# Rules, moves, geometry, and definitions. StrongSolution gives `posOf`, BoardImages `imgs`,
# XBaseGeometry the triples. StructuralChapter and its Check give the statements' definitions;
# the theorems and the table in those modules are refused by name and by module below.
ALLOWED_MODULES = {
    'Abalone.BoardImages', 'Abalone.MoveSpec', 'Abalone.MoveSpecAction', 'Abalone.MoveSpecGeometry',
    'Abalone.MoveSpecOperations', 'Abalone.RGeometry', 'Abalone.RMemory', 'Abalone.RawGeometry',
    'Abalone.RawPreservation', 'Abalone.RawValidity', 'Abalone.RuleEquivalence', 'Abalone.Rules',
    'Abalone.StrongSolution', 'Abalone.StructuralArgument', 'Abalone.StructuralChapter',
    'Abalone.StructuralChapterCheck', 'Abalone.XBaseGeometry',
}
# A cost is a win budget through the existing center and immediate theorems, as in the chapter.
BUDGET_MODULES = ALLOWED_MODULES | {
    'Abalone.CenterCertificate', 'Abalone.CenterWin', 'Abalone.ColorSwap', 'Abalone.ImmediateCertificate',
    'Abalone.ImmediateWin', 'Abalone.RColorNonloss', 'Abalone.StructuralWin',
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def theorem_names():
    text = (ROOT / UNIT_FILE).read_text(encoding='utf-8')
    return {'Abalone.StructuralArgument.' + n for n in re.findall(r'^theorem (\S+)', text, re.M)}


def static_checks():
    require(sha(ROOT / CHAPTER) == CHAPTER_SHA, 'The chapter changed')
    require(sha(ROOT / UNIT_FILE) == MODULE_SHA, 'The module changed; review it and update MODULE_SHA')
    text = (ROOT / UNIT_FILE).read_text(encoding='utf-8')
    bare = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    bare = re.sub(r'--[^\n]*', '', bare)
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC')
    require(forbidden.search(bare) is None, 'Forbidden proof shortcut')
    require(re.search(r'StructuralChapter\.(q_ab|claim_at|claims_ok|scan_ok|step_all)\b|\bword\b|\bfTag\b|\ballBoards', bare) is None,
            'The module names a table step')
    missing = {'Abalone.StructuralArgument.' + n for n in MAIN | BUDGETS} - theorem_names()
    require(not missing, 'Main theorem missing: ' + ', '.join(sorted(missing)))
    require(any(e == 0 for e, _, _ in FIXTURES.values()) and any(e == 1 for e, _, _ in FIXTURES.values()),
            'Both valid and intentionally false fixtures are required')


def parse_reports(output):
    reports = {}
    for name, hits, modules in re.findall(r'REPORT (\S+) \| \[(.*?)\] \| \[(.*?)\]', output, re.S):
        reports[name] = ({h.strip() for h in hits.split(',') if h.strip()},
                         {m.strip() for m in modules.split(',') if m.strip()})
    return reports


def check_reports(reports):
    for shorts, allowed in ((MAIN, ALLOWED_MODULES), (BUDGETS, BUDGET_MODULES)):
        for short in shorts:
            name = 'Abalone.StructuralArgument.' + short
            require(name in reports, 'No dependency report for ' + name)
            hits, modules = reports[name]
            require(not hits, name + ' reaches ' + ', '.join(sorted(hits)))
            require(modules <= allowed, name + ' reaches ' + ', '.join(sorted(modules - allowed)))
    control = reports.get('Abalone.StructuralChapter.slow_c1')
    require(control is not None and 'Abalone.StructuralChapter.word' in control[0] and
            'Abalone.StructuralChapterTable' in control[1], 'The control was not flagged')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--static-only', action='store_true')
    args = parser.parse_args()
    out = args.output.resolve()
    require(out.is_relative_to(ROOT / '.review'), 'Output must be below .review')
    guard_output_directory(out, inputs=[ROOT / n for n in
        ('formal', 'proofs', 'docs', 'verification', 'extensions', 'results', 'history')])
    require(not out.exists(), 'Use a new output directory')
    static_checks()
    if args.static_only:
        print('PASS: chapter hash / module hash / no forbidden name in the source / main theorems present')
        return
    lake = shutil.which(args.lake)
    require(lake is not None, 'Lake not found; provide --lake with its executable path')
    lake = str(Path(lake).resolve())
    names = ['formal/lakefile.toml', 'formal/lean-toolchain', 'formal/lake-manifest.json', CHAPTER,
             'verification/structural_argument/check.py', 'verification/structural_argument/fixtures.py',
             'verification/structural_argument/table_free.lean', 'extensions/v3/code/io_utils.py']
    names += [p.relative_to(ROOT).as_posix() for p in sorted(FORMAL.rglob('*.lean')) if '.lake' not in p.parts]
    before = {n: sha(ROOT / n) for n in names}
    out.mkdir(parents=True)
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), lake_executable=lake,
                  source_sha256=before, commands=[],
                  scope="The DB-G chapter's reasoning for slow C1, Q8, W9, the four reversal tables, H_L, H_W, X* and T1/T2, without the chapter table or the claim scan; the win budgets also use the existing center and immediate theorems. Small lists are checked by decide; some concrete boards are computed. The class budgets and theorem DB-G stay in StructuralChapter",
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
    reports = parse_reports(run('table-free', ['env', 'lean', '-DautoImplicit=false',
        str(ROOT / 'verification/structural_argument/table_free.lean')]))
    check_reports(reports)
    for label, (expected, text, reason) in FIXTURES.items():
        fixture = out / (label + '.lean')
        fixture.write_text(text, encoding='utf8', newline='\n')
        run('fixture:' + label, ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
            '--root=' + str(out), str(fixture)], expected, reason, fixture)
    run('kernel-replay-AbstractGame', ['env', 'leanchecker', 'AbstractGame'])
    run('kernel-replay-Abalone', ['env', 'leanchecker', 'Abalone'])
    require(before == {n: sha(ROOT / n) for n in names}, 'Checked input changed')
    report.update(status='PASS', exit_code=0, input_bytes_unchanged=True,
                  unit_axiom_dependencies={n: dependencies[n] for n in sorted(required)},
                  audited_declarations=len(dependencies), only_standard_axioms=True,
                  table_free={n: sorted(reports[n][1]) for n in sorted(reports)},
                  positive_fixtures=sum(e == 0 for e, _, _ in FIXTURES.values()),
                  false_claims_rejected=sum(e == 1 for e, _, _ in FIXTURES.values()))
    target.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print('PASS: chapter and module hash / strict build / axiom audit / table independence / fixtures / both library replays')


if __name__ == '__main__':
    main()
