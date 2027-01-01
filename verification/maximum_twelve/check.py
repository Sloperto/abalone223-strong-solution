"""Strict build, axiom audit, import closure, fixtures and kernel replay for MaximumTwelve.

Runs the pinned Lake on formal/ without rewriting any input: version, strict
build, the axiom audit (the module's theorems must appear and use only the three
standard axioms), concrete positive and false-claim fixtures, and leanchecker
replay of both libraries. Before any of that, it walks the imports of the module
and refuses any module that carries the distance certificate, requires that the
search module `UpperSearch` imports only the rules and their geometry, and checks
that its 120 agreement theorems cover the 120 black triples. The module `SearchSolution` reads
the win/loss/draw classification, the lower bound and the 24 positions that need exactly 12
plies off the same search; its results must reach only the rules, their geometry and the search.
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
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from extensions.v3.code.io_utils import guard_output_directory
from fixtures import FIXTURES

UNIT_FILES = ['formal/Abalone/MaximumTwelve.lean', 'formal/Abalone/UpperSearch.lean',
              'formal/Abalone/SearchSolution.lean']
REQUIRED = {
    'Abalone.MaximumTwelve.winner_unique',
    'Abalone.MaximumTwelve.all_wins_within_twelve',
    'Abalone.MaximumTwelve.root1_lost',
    'Abalone.MaximumTwelve.root2_lost',
    'Abalone.MaximumTwelve.root3_lost',
    'Abalone.MaximumTwelve.root_exact',
    'Abalone.MaximumTwelve.twelve_needed',
    'Abalone.MaximumTwelve.maximum_twelve',
    'Abalone.UpperSearch.agree_rows',
    'Abalone.UpperSearch.agree',
    'Abalone.UpperSearch.fixed',
    'Abalone.UpperSearch.sound',
    'Abalone.UpperSearch.complete',
    'Abalone.UpperSearch.within_twelve',
    'Abalone.UpperSearch.twelve',
    'Abalone.UpperSearch.loss_of_mask',
    'Abalone.UpperSearch.mask_of_loss',
    'Abalone.SearchSolution.wins_eleven',
    'Abalone.SearchSolution.win_eleven',
    'Abalone.SearchSolution.classify',
    'Abalone.SearchSolution.classify_exclusive',
    'Abalone.SearchSolution.W_iff',
    'Abalone.SearchSolution.L_iff',
    'Abalone.SearchSolution.roots_not_eleven',
    'Abalone.SearchSolution.no_eleven',
    'Abalone.SearchSolution.maximum_twelve_search',
    'Abalone.SearchSolution.idx_inj',
    'Abalone.SearchSolution.twelve_mask',
    'Abalone.SearchSolution.roots24',
    'Abalone.SearchSolution.exactly_twelve',
    'Abalone.SearchSolution.exactly_twelve_any',
}
# The search may import only the rules, their geometry and the abstract game.
SEARCH_IMPORTS = {'Abalone.Rules', 'Abalone.RGeometry', 'Abalone.RMemory', 'Abalone.XBaseGeometry',
                  'Abalone.UpperSearch'}
# The whole theorem must not reach the strong solution, the level lists, the level table or the DB-G claims.
WHOLE_ROOTS = ['Abalone.MaximumTwelve.all_wins_within_twelve', 'Abalone.MaximumTwelve.root_exact',
               'Abalone.MaximumTwelve.twelve_needed', 'Abalone.MaximumTwelve.maximum_twelve']
# The Abalone modules the whole theorem may reach (measured 2026-11-13); the upper half alone
# reaches only the rules, their geometry and the search.
WHOLE_MODULES = {'Abalone.' + m for m in (
    'CenterLowerLines CenterLowerMap ColorSwap DistanceLowerLines DistanceLowerMap LowerDodge MaximumTwelve '
    'MoveSpec MoveSpecAction MoveSpecGeometry MoveSpecOperations RColorNonloss RGeometry RawGeometry '
    'RawPreservation RawValidity RuleEquivalence Rules StructuralNamed StructuralWin UpperSearch '
    'XBaseGeometry').split()}
UPPER_MODULES = {'Abalone.' + m for m in 'MaximumTwelve RGeometry Rules UpperSearch XBaseGeometry'.split()}
# The results read off the search reach only the rules, their geometry, the search and (for the
# three roots) their names; not the lower half, the strong solution or any table.
SOLUTION_ROOTS = ['Abalone.SearchSolution.' + n for n in
                  'win_eleven classify classify_exclusive no_eleven maximum_twelve_search exactly_twelve exactly_twelve_any'.split()]
SOLUTION_MODULES = UPPER_MODULES | {'Abalone.SearchSolution', 'Abalone.StructuralNamed'}
# The classification itself does not even reach the roots or MaximumTwelve.
CLASSIFY_ROOTS = ['Abalone.SearchSolution.win_eleven', 'Abalone.SearchSolution.classify']
CLASSIFY_MODULES = {'Abalone.' + m for m in 'RGeometry Rules SearchSolution UpperSearch XBaseGeometry'.split()}
# The comparison with the strong solution must reach it.
COMPARISON = ['Abalone.SearchSolution.W_iff', 'Abalone.SearchSolution.L_iff']
# Kernel computations of SearchSolution, as they must appear in the source.
KERNEL_FACTS = [r'^theorem wins_eleven : \(masks 11\)\.1 = \(masks 12\)\.1 := by decide \+kernel$',
                r'^theorem twelve_mask : \(masks 12\)\.2 &&& \(ALL \^\^\^ \(masks 11\)\.2\) = boardsMask rootBoards24 := by\n  decide \+kernel$',
                r'^theorem roots24 : rootBoards24\.length = 24 ∧ rootBoards24\.Nodup ∧\n    rootBoards24\.all Rules\.liveBoard = true := by decide \+kernel$',
                r'^theorem roots_not_eleven :\n    \(masks 11\)\.2\.testBit \(idx MaximumTwelve\.root1\.val\) = false ∧\n'
                r'    \(masks 11\)\.2\.testBit \(idx MaximumTwelve\.root2\.val\) = false ∧\n'
                r'    \(masks 11\)\.2\.testBit \(idx MaximumTwelve\.root3\.val\) = false := by decide \+kernel$']
# Modules that hold stored tables or certificates; the controls must reach one of them.
TABLE_MODULES = re.compile(r'Abalone\.(Level\w*|StrongSolution|StructuralDistanceMap|StructuralChapter\w*|'
                           r'Distance(?!Lower(Map|Lines)$)\w*|SymmetryInvariance|\w*Certificate|RSource\w*)$')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
ROOT_MODULE = 'Abalone.MaximumTwelve'
DISTANCE_MODULE = re.compile(r'Abalone\.(Distance(?!Lower(Map|Lines)$)\w*|SymmetryInvariance)$')
# The DL rows, the reply tables and their proofs; the lower half must reach none of them.
LOWER_ROOTS = ['Abalone.MaximumTwelve.root_exact', 'Abalone.MaximumTwelve.twelve_needed',
               'Abalone.MaximumTwelve.maximum_twelve']


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def import_closure(module):
    seen, stack = set(), [module]
    while stack:
        name = stack.pop()
        path = FORMAL / (name.replace('.', '/') + '.lean')
        if name in seen:
            continue
        if not path.exists():
            require(not name.startswith(('Abalone.', 'AbstractGame.')), 'Imported module file missing: ' + name)
            continue
        seen.add(name)
        stack += re.findall(r'^(?:public |meta )*import (\S+)', path.read_text(encoding='utf-8'), re.M)
    return seen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    out = args.output.resolve()
    require(out.is_relative_to(ROOT / '.review'), 'Output must be below .review')
    guard_output_directory(out, inputs=[ROOT / n for n in
        ('formal', 'proofs', 'docs', 'verification', 'extensions', 'results', 'history')])
    require(not out.exists(), 'Use a new output directory')
    lake = shutil.which(args.lake)
    require(lake is not None, 'Lake not found; provide --lake with its executable path')
    lake = str(Path(lake).resolve())
    names = ['formal/lakefile.toml', 'formal/lean-toolchain', 'formal/lake-manifest.json',
             'verification/maximum_twelve/check.py', 'verification/maximum_twelve/fixtures.py',
             'verification/maximum_twelve/lower_half_deps.lean',
             'verification/maximum_twelve/search_deps.lean',
             'extensions/v3/code/io_utils.py']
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
    require({'Abalone.UpperSearch', 'Abalone.LowerDodge'} <= closure,
            'Import walk did not reach the expected modules')
    search = import_closure('Abalone.UpperSearch')
    require({n for n in search if n.startswith('Abalone.')} == SEARCH_IMPORTS,
            'UpperSearch imports more than the rules: ' + str(sorted(search)))
    text = (ROOT / 'formal/Abalone/UpperSearch.lean').read_text(encoding='utf-8')
    rows = re.findall(r'^theorem agree_([a-j]{3}) : agreeRow \(CellSet\.ofList \[([a-j]),([a-j]),([a-j])\]\) = true := by decide \+kernel$',
                      text, re.M)
    words = [''.join(t) for t in itertools.combinations('abcdefghij', 3)]
    require([r[0] for r in rows] == words and all(r[0] == r[1] + r[2] + r[3] for r in rows),
            'Agreement theorems do not match the 120 black triples')
    listed = re.search(r'^def allTriples : List CellSet := \[(.*)\]$', text, re.M)
    require(listed is not None and re.findall(r'CellSet\.ofList \[([a-j]),([a-j]),([a-j])\]', listed.group(1)) ==
            [tuple(w) for w in words], 'allTriples is not the 120 triples in order')
    combine = re.search(r'^theorem agree_rows : allTriples\.all agreeRow = true := by\n  simp only \[(.*)\]$', text, re.M)
    require(combine is not None and set(re.findall(r'agree_([a-j]{3})', combine.group(1))) == set(words),
            'agree_rows does not use every agreement theorem')
    require(re.search(r'^theorem triples_eq : XFoundation\.triples = allTriples := by decide \+kernel$', text, re.M)
            is not None, 'allTriples is not tied to the triples')
    require(re.search(r'^theorem fixed : masks 13 = masks 12 := by decide \+kernel$', text, re.M) is not None,
            'The fixed point is not a kernel computation')
    solution = (ROOT / 'formal/Abalone/SearchSolution.lean').read_text(encoding='utf-8')
    require(all(re.search(k, solution, re.M) for k in KERNEL_FACTS), 'A SearchSolution fact is not a kernel computation')
    require(re.search(r'^import Abalone\.MaximumTwelve$', solution, re.M) and
            len(re.findall(r'^(?:public |meta )*import', solution, re.M)) == 1, 'SearchSolution imports more than MaximumTwelve')
    closure |= import_closure('Abalone.SearchSolution')
    certificate = sorted(n for n in closure if DISTANCE_MODULE.match(n))
    require(not certificate, 'Distance certificate imported: ' + ', '.join(certificate))
    require(any(e == 0 for e, _, _ in FIXTURES.values()) and any(e == 1 for e, _, _ in FIXTURES.values()),
            'Both valid and intentionally false fixtures are required')
    out.mkdir(parents=True)
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), lake_executable=lake,
                  source_sha256=before, commands=[],
                  scope='One theorem: from a live position a side that can force a win at all can do so within 12 plies, and no smaller bound holds. The upper half is a bit-parallel retrograde search of the rules (UpperSearch, 2026-11-13: move templates computed from the rules, kernel agreement with Rules.successors at every live board, fixed point at 12, the rest drawn by DrawClosure); the lower half reaches no DL row table or reply table (LowerDodge, 2026-11-12). The whole theorem reaches (by constants) neither strong_solution, the level lists W and L, the level table nor the DB-G claims, and only a fixed list of modules (the upper half: the rules, their geometry and the search; the lower half also reaches the generated maps DistanceLowerMap and CenterLowerMap, but no table of them, see the lower-half step); through imports StrongSolution is still loaded. SearchSolution (2026-11-15) reads off the same search, by constants without the lower half, the strong solution or any table: every live position is a win of the mover within 11 plies, a loss within 12 or a draw (classify); the roots are not lost within 11 plies, so the theorem holds without LowerDodge (maximum_twelve_search); the positions whose winner needs exactly 12 plies are the 24 images of the three roots (exactly_twelve, exactly_twelve_any); W_iff and L_iff compare with the strong solution and use it',
                  stdlib_imports_trusted=True, import_closure=sorted(closure), replay_fresh=False)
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
    deps = run('lower-half-deps', ['env', 'lean', '-DautoImplicit=false',
        str(ROOT / 'verification/maximum_twelve/lower_half_deps.lean')])
    require('MISSING' not in deps, 'Dependency check names a constant that does not exist')
    reports = dict(re.findall(r'DEPS (\S+) \| (\S+)', deps))
    require(reports.pop('Abalone.DistanceLowerMap.h01_no_eleven', 'NONE') != 'NONE', 'Dependency control not caught')
    require(sorted(reports) == sorted(LOWER_ROOTS), 'Dependency report missing: ' + str(sorted(reports)))
    require(all(v == 'NONE' for v in reports.values()), 'DL rows or reply tables reached: ' + str(reports))
    whole = run('search-deps', ['env', 'lean', '-DautoImplicit=false',
        str(ROOT / 'verification/maximum_twelve/search_deps.lean')])
    require('MISSING' not in whole, 'Search dependency check names a constant that does not exist')
    named = dict(re.findall(r'NAMED (\S+) \| (\S+)', whole))
    modules = dict(re.findall(r'MODULES (\S+) \| (\S*)', whole))
    require(named.pop('Abalone.StructuralDistanceMap.upper_W', 'NONE') != 'NONE', 'Search dependency control not caught')
    require('Abalone.StrongSolution.strong_solution' in named.pop('Abalone.DistanceLowerMap.h01_no_eleven', ''),
            'strong_solution control not caught')
    modules.pop('Abalone.DistanceLowerMap.h01_no_eleven', None)
    for t in COMPARISON:
        require('Abalone.StrongSolution.strong_solution' in named.pop(t, ''), 'Comparison does not reach strong_solution: ' + t)
        modules.pop(t, None)
    solved = {t: named.pop(t, 'MISSING') for t in SOLUTION_ROOTS}
    require(all(v == 'NONE' for v in solved.values()), 'Search solution reaches the strong solution or tables: ' + str(solved))
    reach = {t: set(m for m in modules.pop(t, 'MISSING').split(',') if m) for t in SOLUTION_ROOTS}
    require(all(ms and ms <= SOLUTION_MODULES for ms in reach.values()),
            'Search solution reaches more than the rules and the search: ' + str({t: sorted(ms - SOLUTION_MODULES) for t, ms in reach.items()}))
    require(all(reach[t] <= CLASSIFY_MODULES for t in CLASSIFY_ROOTS),
            'The classification reaches more than the rules and the search: ' + str({t: sorted(reach[t]) for t in CLASSIFY_ROOTS}))
    report['solution_modules'] = {t: sorted(ms) for t, ms in reach.items()}
    require(sorted(named) == sorted(WHOLE_ROOTS), 'Search dependency report missing: ' + str(sorted(named)))
    require(all(v == 'NONE' for v in named.values()), 'Strong solution, level lists or claims reached: ' + str(named))
    control = modules.pop('Abalone.StructuralDistanceMap.upper_W', '').split(',')
    require(any(TABLE_MODULES.match(m) for m in control), 'Table-module control not caught')
    reached = {t: [m for m in modules[t].split(',') if m] for t in WHOLE_ROOTS}
    tables = {t: [m for m in ms if TABLE_MODULES.match(m)] for t, ms in reached.items()}
    require(all(not v for v in tables.values()), 'Table or certificate module reached: ' + str(tables))
    require(all(set(ms) <= WHOLE_MODULES for ms in reached.values()),
            'Module outside the allowed list reached: ' + str({t: sorted(set(ms) - WHOLE_MODULES) for t, ms in reached.items()}))
    require(set(reached['Abalone.MaximumTwelve.all_wins_within_twelve']) <= UPPER_MODULES,
            'The upper half reaches more than the rules and the search')
    report['whole_theorem_modules'] = reached['Abalone.MaximumTwelve.maximum_twelve']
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
    print('PASS: import closure / search agreement rows / search solution / strict build / axiom audit / lower-half and whole-theorem dependencies / maximum-twelve fixtures / both library replays')


if __name__ == '__main__':
    main()
