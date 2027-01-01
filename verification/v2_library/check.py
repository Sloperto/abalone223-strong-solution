"""The eight proofs_v2 modules as part of the library: root imports, strict build of the whole library, the
axiom audit of every audited declaration, examples through the root alone, and the kernel replay of both
libraries.

Runs the pinned Lake on formal/ without rewriting any input. The eight modules (`RBaseGates`,
`RStartCentral`, `RStartOuter`, `LowerHuman`, `EBDefense`, `SDefense`, `StrongHuman`, `UpperHuman`) were
checked one by one by verification/{r_brace_gates, r_start_entries, r_start_outer, lower_human, eb_defense,
s_strong, upper_human}. This checker adds nothing to their mathematics. It checks that formal/Abalone.lean
imports the 70 earlier modules and the eight new ones, that the modules and the six chapters are the pinned
bytes, that every theorem of the eight modules (1,382) is listed in formal/Audit.lean after the 2,650 earlier
declarations, that the whole library builds strictly, that all 4,032 audited declarations use only the
standard axioms, that the root alone reaches the modules (fixtures), and that the kernel replays both
libraries.

Stages: 1 static checks; 2 version and strict build (and the list of built modules the replay will take);
3 axiom audit; 4 fixtures; 5 kernel replay of AbstractGame and Abalone (skipped with --skip-replay; the
record then says PASS_WITHOUT_REPLAY).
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

# The 70 imports of the root before this unit, in order.
OLD_IMPORTS = [
    'Abalone.RGeometry', 'Abalone.RMemory', 'Abalone.RMemoryAdequacy', 'Abalone.RMemoryExamples', 'Abalone.Rules',
    'Abalone.RGame', 'Abalone.RulesExamples', 'Abalone.RawValidity', 'Abalone.RuleEquivalence',
    'Abalone.MoveSpecExamples', 'Abalone.RXHandoff', 'Abalone.RXComplete', 'Abalone.RSource',
    'Abalone.RControllerCover', 'Abalone.RTIFoundation', 'Abalone.RWholeComplete', 'Abalone.ColorSwap',
    'Abalone.RColorNonloss', 'Abalone.ImmediateCertificate', 'Abalone.ImmediateWin', 'Abalone.CenterCertificate',
    'Abalone.CenterWin', 'Abalone.StructuralWin', 'Abalone.StructuralNamed', 'Abalone.LevelTable',
    'Abalone.LevelCheck', 'Abalone.BoardImages', 'Abalone.LevelSymmetry', 'Abalone.LevelRepFamilies',
    'Abalone.LevelRep', 'Abalone.LevelCorr', 'Abalone.StrongSolution', 'Abalone.DistanceTable',
    'Abalone.DistanceCheck', 'Abalone.DistanceProof', 'Abalone.Distance', 'Abalone.RSourceTable',
    'Abalone.RSourceCheck', 'Abalone.RSourceFamilies', 'Abalone.RSourceMatch', 'Abalone.StartPosition',
    'Abalone.BoardSymmetry', 'Abalone.SymmetryInvariance', 'Abalone.DistanceSymmetry',
    'Abalone.DistanceColorSymmetry', 'Abalone.DistanceColorRepFamilies', 'Abalone.DistanceColorRep',
    'Abalone.CenterLowerMap', 'Abalone.CenterLowerPairs', 'Abalone.CenterLowerLines', 'Abalone.DistanceLowerMap',
    'Abalone.DistanceLowerLines', 'Abalone.LowerDodge', 'Abalone.LowerPrincipal', 'Abalone.StructuralDistanceMap',
    'Abalone.UpperSearch', 'Abalone.MaximumTwelve', 'Abalone.SearchSolution', 'Abalone.StructuralChapter',
    'Abalone.StructuralArgument', 'Abalone.StructuralClasses', 'Abalone.StructuralDNB', 'Abalone.StructuralEDirect',
    'Abalone.StructuralDNS', 'Abalone.StructuralSCurrent', 'Abalone.StructuralClassBridge', 'Abalone.StructuralProse',
    'Abalone.StructuralProseRest', 'Abalone.StructuralSDefense', 'Abalone.StructuralRound',
]
# The eight modules of proofs_v2, in an order in which each comes after the ones it imports.
NEW_MODULES = ['RBaseGates', 'RStartCentral', 'RStartOuter', 'LowerHuman', 'EBDefense', 'SDefense', 'StrongHuman',
               'UpperHuman']
NEW_IMPORTS = ['Abalone.' + m for m in NEW_MODULES]
# The root and the audit file before this unit: the first bytes of the present files must be these.
ROOT_OLD = (2152, 'a3ebb9f68c8a07cf0741719b6b702a49ba638e918c6d7c2a3215f129f244d739')
AUDIT_OLD = (160504, 'c2d29599a9c8fea08f0f972469b931450b5663a7cb78f901a4639b3b44c03531')
OLD_AUDITED = 2650
# The theorems of each module (every `theorem` of the source; none is private).
COUNTS = dict(RBaseGates=153, RStartCentral=139, RStartOuter=137, LowerHuman=31, EBDefense=164, SDefense=144,
              StrongHuman=429, UpperHuman=185)
NEW_AUDITED = 1382
PINNED = {
    'formal/Abalone/RBaseGates.lean': '3e973e795893b1347123777757366bcabc9e080964126d4f79c1b9b9734e887f',
    'formal/Abalone/RStartCentral.lean': '3add2c734550b248b7dddde9cae55ed34077a6f939705fb31cabd4e7613817e3',
    'formal/Abalone/RStartOuter.lean': 'da89497b4d924ff9d8324513bb056de928fb39b2e531ba187666584e786ee19b',
    'formal/Abalone/LowerHuman.lean': '7999bdbd0df9929fbeb04031b5ee806045c8da5a39fb6dec0045141d743e4e89',
    'formal/Abalone/EBDefense.lean': '10d9a67ad7173e95bc0f538ebdf62ad03b9f8f833c6b505aaab268060bfafd9a',
    'formal/Abalone/SDefense.lean': '87793abd48395e7d6bf8f43b2ea3aa05ff5841ec1372c515141c08a873d1935d',
    'formal/Abalone/StrongHuman.lean': '6ac39d7d4bbc6729552c3244b03a292c76b64d709779970564d0bfcbabf79cee',
    'formal/Abalone/UpperHuman.lean': '8b4bf285499866274f2df90b9364dbf364a10cbbf35c54b04c6d03ded3ad9fff',
    'proofs_v2/R_BRACE_AND_GATES.ko.md': '3f724862eabf62591bace684801a77b023a02958ead07027e46fd8abb41e5350',
    'proofs_v2/R_START_ENTRIES.ko.md': '563160ea10a0e89d57cacf3980f2309f4f8895fd75bf33ee2fb5397594a04510',
    'proofs_v2/DISTANCE_LOWER.ko.md': 'fbfeb06e4685bd0bded818c09475a5472c26e592aad1589b1ee7e2aa8fc85c2c',
    'proofs_v2/EB_DEFENSE.ko.md': '94419433c0e5aec0bfee16e78f853d4b9492ff4e0707f315f03884ecc5684467',
    'proofs_v2/S_STRONG_SOLUTION.ko.md': 'f5df8eba0a1fdf9de38118c71154940d4dabf1b13bb1b25caa3269c15b095fd8',
    'proofs_v2/DISTANCE_UPPER.ko.md': '51d3045d11c553b16644272085d5ead247d68f652a01c3f9d308f0c8b371d10a',
    'formal/lakefile.toml': '9dfd50dbbed80be7bb39726b5d3b4a9056aaf05854193d7c141e5049c80743af',
    'formal/lean-toolchain': 'ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c',
}
# Every file below proofs/ (79 files: the chapters and their indexes), as one digest of paths and contents.
PROOFS = (79, '35696a35c2cafb3a835392c143f3fcfce72f483dda8809feaae320aad61e1d12')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
# Theorems the audit file must also show with `#check @`.
MAIN = {
    'Abalone.RBaseGates.theorem_B', 'Abalone.RBaseGates.theorem_G', 'Abalone.RStartCentral.theorem_S',
    'Abalone.RStartOuter.theorem_S', 'Abalone.RStartOuter.nonloss', 'Abalone.LowerHuman.h01_no_eleven',
    'Abalone.LowerHuman.h02_no_eleven', 'Abalone.LowerHuman.h03_no_eleven', 'Abalone.EBDefense.e_direct',
    'Abalone.EBDefense.e_dn', 'Abalone.EBDefense.t11', 'Abalone.EBDefense.b_dn', 'Abalone.SDefense.s_direct',
    'Abalone.SDefense.dn_s', 'Abalone.StrongHuman.strong_solution', 'Abalone.StrongHuman.exclusive',
    'Abalone.StrongHuman.counts', 'Abalone.StrongHuman.start_draw', 'Abalone.UpperHuman.W_win_eleven',
    'Abalone.UpperHuman.L_win_twelve', 'Abalone.UpperHuman.root_exact', 'Abalone.UpperHuman.maximum_twelve',
}
FIXTURE_COUNTS = (1, 2)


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


def imports_of(module):
    path = FORMAL / (module.replace('.', '/') + '.lean')
    return re.findall(r'^import (\S+)', path.read_text(encoding='utf-8'), re.M)


def lines_of(raw, what):
    """The lines of a file with one kind of line ending and a final newline."""
    parts = raw.split(b'\n')
    require(parts[-1] == b'', what + ' does not end with a newline')
    parts = parts[:-1]
    require(len({p.endswith(b'\r') for p in parts}) == 1, what + ' mixes line endings')
    return [p.rstrip(b'\r').decode('utf-8') for p in parts]


def module_theorems():
    """The full names of the theorems of the eight modules, in source order."""
    names = {}
    for mod in NEW_MODULES:
        text = bare_source('formal/Abalone/' + mod + '.lean')
        found = re.findall(r'^theorem (\S+)', text, re.M)
        require(len(found) == len(set(found)) == COUNTS[mod], 'Unexpected number of theorems in ' + mod)
        # no theorem hides behind `private`, an attribute or an indentation
        require(len(re.findall(r'\btheorem\b', text)) == len(found), 'A theorem of ' + mod + ' is not at column 0')
        require(all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*', n) for n in found), 'Unexpected theorem name in ' + mod)
        require(re.findall(r'^namespace (\S+)', text, re.M) == ['Abalone.' + mod], 'Unexpected namespace in ' + mod)
        names[mod] = ['Abalone.' + mod + '.' + n for n in found]
    require(sum(len(v) for v in names.values()) == NEW_AUDITED, 'Unexpected total of theorems')
    return names


def static_checks():
    # 1. the root: the 70 earlier imports, then the eight new ones, and nothing else
    raw = (FORMAL / 'Abalone.lean').read_bytes()
    require(hashlib.sha256(raw[:ROOT_OLD[0]]).hexdigest() == ROOT_OLD[1],
            'The first 70 lines of formal/Abalone.lean are not the earlier root')
    lines = lines_of(raw, 'formal/Abalone.lean')
    require(all(re.fullmatch(r'import \S+', l) for l in lines), 'formal/Abalone.lean has a line that is not an import')
    require([l.split()[1] for l in lines] == OLD_IMPORTS + NEW_IMPORTS,
            'formal/Abalone.lean does not import the 70 earlier modules and then the eight new ones')
    for name in OLD_IMPORTS + NEW_IMPORTS:
        require((FORMAL / (name.replace('.', '/') + '.lean')).is_file(), 'No source for ' + name)
    for i, name in enumerate(NEW_IMPORTS):
        later = set(imports_of(name)) & set(NEW_IMPORTS[i:])
        require(not later, name + ' is listed before a module it imports: ' + str(sorted(later)))
    # 2. the eight modules, the six chapters, proofs/, the Lake file and the toolchain are the pinned bytes
    for name, value in PINNED.items():
        require(sha(ROOT / name) == value, 'A pinned file has changed: ' + name)
    require(proofs_digest() == PROOFS, 'proofs/ changed')
    # 3. no shortcut in the eight modules
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b'
                           r'|debug\.skipKernelTC')
    for mod in NEW_MODULES:
        require(forbidden.search(bare_source('formal/Abalone/' + mod + '.lean')) is None,
                'Forbidden proof shortcut in ' + mod)
    # 4. the audit file: the earlier file, then a comment, `#check @` lines and one `#print axioms` line for
    #    every theorem of the eight modules, module by module in source order
    names = module_theorems()
    raw = (FORMAL / 'Audit.lean').read_bytes()
    require(hashlib.sha256(raw[:AUDIT_OLD[0]]).hexdigest() == AUDIT_OLD[1],
            'The first part of formal/Audit.lean is not the earlier audit file')
    old_lines = lines_of(raw[:AUDIT_OLD[0]], 'formal/Audit.lean (earlier part)')
    new_lines = lines_of(raw[AUDIT_OLD[0]:], 'formal/Audit.lean (new part)')
    lines_of(raw, 'formal/Audit.lean')  # one kind of line ending in the whole file
    old_prints = [l[len('#print axioms '):] for l in old_lines if l.startswith('#print axioms ')]
    require(len(old_prints) == len(set(old_prints)) == OLD_AUDITED, 'Unexpected earlier audit list')
    require(all(l.startswith(('-- ', '#check @', '#print axioms ')) for l in new_lines),
            'The new part of formal/Audit.lean has an unexpected line')
    prints = [l[len('#print axioms '):] for l in new_lines if l.startswith('#print axioms ')]
    expected = [n for mod in NEW_MODULES for n in names[mod]]
    require(prints == expected, 'The new part of formal/Audit.lean is not the 1,382 theorems in source order: ' +
            str(sorted(set(expected) ^ set(prints))[:8]))
    require(not (set(prints) & set(old_prints)), 'A theorem is audited twice')
    checks = [l[len('#check @'):] for l in new_lines if l.startswith('#check @')]
    require(len(checks) == len(set(checks)) and set(checks) <= set(expected) and MAIN <= set(checks),
            'The `#check @` lines of the new part do not name the main theorems of the eight modules')
    require((sum(e == 0 for e, _, _ in FIXTURES.values()), sum(e == 1 for e, _, _ in FIXTURES.values()))
            == FIXTURE_COUNTS, 'Unexpected fixture counts')
    require(all(re.findall(r'^import (\S+)', text, re.M) == ['Abalone'] for _, text, _ in FIXTURES.values()),
            'A fixture imports something other than the root')
    return old_prints + prints


def closure(start):
    """The modules of formal/ reached from a root by its imports."""
    seen, stack = set(), [start]
    while stack:
        m = stack.pop()
        if m in seen or not (FORMAL / (m.replace('.', '/') + '.lean')).is_file():
            continue
        seen.add(m)
        stack += imports_of(m)
    return seen


def replay_targets():
    """`leanchecker <prefix>` replays every built module below the prefix, not only the root's imports. The
    built modules must contain everything the two roots import, and each must have a source."""
    lib = FORMAL / '.lake' / 'build' / 'lib' / 'lean'
    built = sorted('.'.join(p.relative_to(lib).with_suffix('').parts) for p in lib.rglob('*.olean'))
    require(all(m.split('.')[0] in ('Abalone', 'AbstractGame') for m in built), 'Unexpected built module')
    reached = closure('Abalone') | closure('AbstractGame')
    require(reached <= set(built), 'A module the roots import is not built: ' + str(sorted(reached - set(built))))
    stale = [m for m in built if not (FORMAL / (m.replace('.', '/') + '.lean')).is_file()]
    require(not stale, 'A built module has no source; move its .olean away before the replay: ' + str(stale))
    require(set(NEW_IMPORTS) <= closure('Abalone'), 'The root does not reach the eight modules')
    return dict(built_modules=len(built),
                below_Abalone=sum(m.split('.')[0] == 'Abalone' for m in built),
                below_AbstractGame=sum(m.split('.')[0] == 'AbstractGame' for m in built),
                reached_from_the_roots=len(reached),
                built_but_not_reached=sorted(set(built) - reached))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--static-only', action='store_true')
    parser.add_argument('--skip-replay', action='store_true',
                        help='stop before the kernel replay of the libraries; the record says PASS_WITHOUT_REPLAY')
    args = parser.parse_args()
    out = args.output.resolve()
    require(out.is_relative_to(ROOT / '.review'), 'Output must be below .review')
    guard_output_directory(out, inputs=[ROOT / n for n in
        ('formal', 'proofs', 'proofs_v2', 'docs', 'verification', 'extensions', 'results', 'history')])
    require(not out.exists(), 'Use a new output directory')
    listed = static_checks()
    if args.static_only:
        print('PASS: the root imports the 70 earlier modules and the eight new ones / pinned modules, chapters, '
              'proofs/, Lake file and toolchain unchanged / no forbidden shortcut / the audit file lists the '
              '2,650 earlier declarations and the 1,382 theorems of the eight modules / fixtures import the root only')
        return
    lake = shutil.which(args.lake)
    require(lake is not None, 'Lake not found; provide --lake with its executable path')
    lake = str(Path(lake).resolve())
    names = ['formal/lakefile.toml', 'formal/lean-toolchain', 'formal/lake-manifest.json',
             *(n for n in PINNED if n.startswith('proofs_v2/')),
             'verification/v2_library/check.py', 'verification/v2_library/fixtures.py',
             'extensions/v3/code/io_utils.py']
    names += [p.relative_to(ROOT).as_posix() for p in sorted(FORMAL.rglob('*.lean')) if '.lake' not in p.parts]
    before = {n: sha(ROOT / n) for n in names}
    started = time.time()
    out.mkdir(parents=True)
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), lake_executable=lake,
                  source_sha256=before, commands=[],
                  scope='The eight proofs_v2 modules (RBaseGates, RStartCentral, RStartOuter, LowerHuman, EBDefense, '
                        'SDefense, StrongHuman, UpperHuman) as part of the library: formal/Abalone.lean imports them '
                        'after the 70 earlier modules; the whole library builds strictly; every audited declaration '
                        '(2,650 earlier and the 1,382 theorems of the eight modules) uses only the standard axioms; '
                        'the root alone reaches the modules; the kernel replays AbstractGame and Abalone. The '
                        'mathematics of each module is checked by its own unit, not here.',
                  stdlib_imports_trusted=True, replay_fresh=False)
    target = out / 'EXECUTIONS.json'
    env = dict(os.environ, PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1', LEAN_NUM_THREADS='1')

    def save():
        target.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')

    def run(label, extra, expected=0, reason=None, fixture=None):
        cmd = [lake, *extra]
        start = time.time()
        log = out / (label.replace(':', '_') + '.log')
        report['running'] = dict(label=label, started=time.strftime('%Y-%m-%d %H:%M:%S'), log=log.name)
        save()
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
        del report['running']
        ok = (proc.returncode == 0) if expected == 0 else (proc.returncode != 0)
        report['status'] = 'RUNNING' if ok else 'FAIL'
        save()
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

    # 2. version, strict build of both libraries, and what the replay will take
    version = run('version', ['env', 'lean', '--version'])
    require('version 4.35.0,' in version, 'Wrong Lean version')
    run('strict-build', ['build'])
    targets = replay_targets()
    report['replay_targets'] = targets
    save()
    # 3. the axiom audit of every audited declaration
    audit = run('axioms', ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true', 'Audit.lean'])
    found = re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit)
    dependencies = {}
    for name, _, body in found:
        deps = [v.strip() for v in body.split(',') if v.strip()]
        require(set(deps) <= ALLOWED, 'Nonstandard axiom in ' + name + ': ' + str(deps))
        dependencies[name] = deps
    require(len(found) == len(dependencies) == OLD_AUDITED + NEW_AUDITED and set(dependencies) == set(listed),
            'The axiom audit does not report exactly the listed declarations: ' + str(len(found)) + ' reports, ' +
            str(sorted(set(listed) ^ set(dependencies))[:8]))
    new_names = set(listed[OLD_AUDITED:])
    by_axioms = {}
    for name, deps in dependencies.items():
        key = ', '.join(sorted(deps)) or '(none)'
        by_axioms.setdefault(key, [0, 0])[name in new_names] += 1
    # 4. fixtures through the root alone
    for label, (expected, text, reason) in FIXTURES.items():
        fixture = out / (label.replace(':', '_') + '.lean')
        fixture.write_text(text, encoding='utf8', newline='\n')
        run('fixture:' + label, ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
            '--root=' + str(out), str(fixture)], expected, reason, fixture)
    # 5. the kernel replay of both libraries
    if not args.skip_replay:
        run('kernel-replay-AbstractGame', ['env', 'leanchecker', 'AbstractGame'])
        run('kernel-replay-Abalone', ['env', 'leanchecker', 'Abalone'])
    require(before == {n: sha(ROOT / n) for n in names} and proofs_digest() == PROOFS, 'Checked input changed')
    require(replay_targets() == targets, 'The built modules changed during the run')
    report.update(status='PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS', exit_code=0, input_bytes_unchanged=True,
                  kernel_replay='NOT_RUN' if args.skip_replay else 'PASS (AbstractGame and Abalone, every built module)',
                  root_imports=len(OLD_IMPORTS) + len(NEW_IMPORTS), new_imports=NEW_IMPORTS,
                  audited_declarations=len(dependencies), earlier_audited=OLD_AUDITED, new_audited=NEW_AUDITED,
                  new_audited_by_module=dict(COUNTS), only_standard_axioms=True,
                  axiom_sets={k: dict(earlier=v[0], new=v[1]) for k, v in sorted(by_axioms.items())},
                  positive_fixtures=sum(e == 0 for e, _, _ in FIXTURES.values()),
                  false_claims_rejected=sum(e == 1 for e, _, _ in FIXTURES.values()),
                  total_seconds=round(time.time() - started, 3))
    save()
    print(('PASS_WITHOUT_REPLAY' if args.skip_replay else 'PASS') +
          ': static checks / strict build of the library / axiom audit of ' + str(len(dependencies)) +
          ' declarations / fixtures through the root' +
          ('; kernel replay NOT_RUN' if args.skip_replay else ' / both library replays'))


if __name__ == '__main__':
    main()
