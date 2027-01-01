"""The Lean library of v1.3: the same declarations as v1.2 with lighter proofs.

The v1.2 checkers (verification/v2_library, the seven units of the eight proofs_v2 modules, structural_argument,
structural_chapter, structural_classes, maximum_twelve) pin the v1.2 files and stay as they were. This checker
connects them to the present files:

1. static: the present files are the pinned ones; the files that did not change are the bytes of the kernel record
   of 30 November 2026; every declaration of v1.2 is still there with the same imports, kind and statement, and
   every definition with the same body; what was added is only `private`/public theorems, definitions and
   structures, whose numbers are pinned, and no added name can be read in an old statement; the v1.2 static checks
   pass, unmodified, on the v1.2 sources (v1_2_sources.zip); tampered sources are rejected;
2. Lean: strict build, the axiom audit (4,032 declarations in the pinned axiom sets, the `#check` lines of the
   record), the dependency reports of the v1.2 units judged by their own rules, the agreement of the search with
   the rules, and every example of the v1.2 units (true ones accepted, false ones rejected for the stated reason);
3. the table cross-check verify_appD.py and the ledger check verify_ledgers.py;
4. with --replay core|full, the kernel replay by formal/run_leanchecker.py; or, with --replay-record, a replay
   already made by it, accepted only if it covers every module and its hashes are those of the pinned sources and
   of the compiled files after the strict build. Without either the record says PASS_WITHOUT_REPLAY.

Nothing outside --output is written.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse
import hashlib
import importlib.util
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time
import zipfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'formal'
HERE = Path(__file__).resolve().parent
V = ROOT / 'verification'
PINS = json.loads((HERE / 'pins.json').read_text(encoding='utf-8'))
OLD_ZIP = HERE / 'v1_2_sources.zip'
RECORD = V / 'v2_library/records/EXECUTIONS.json'  # v1.2: build, audit and kernel replay of 30 November 2026
ROUTE_B = ['r_brace_gates', 'r_start_entries', 'r_start_outer', 'lower_human', 'eb_defense', 's_strong', 'upper_human']
STATIC_UNITS = ROUTE_B + ['structural_argument', 'structural_chapter', 'structural_classes', 'v2_library']
FIXTURE_UNITS = ROUTE_B + ['v2_library', 'maximum_twelve', 'structural_argument', 'structural_chapter',
                           'structural_classes']
EIGHT = ['RBaseGates', 'RStartCentral', 'RStartOuter', 'LowerHuman', 'EBDefense', 'SDefense', 'StrongHuman',
         'UpperHuman']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'\b(sorry|admit|axiom|native_decide|ofReduceBool|ofReduceNat|trustCompiler|unsafe|partial|'
                       r'implemented_by|extern|opaque|csimp|skipKernelTC|run_cmd|run_elab|elab|macro|macro_rules|'
                       r'syntax|notation|infixl?|infixr|prefix|postfix|initialize|addDecl)\b|decide\s*\+native')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    return digest(Path(path).read_bytes())


REPLAY_MODULES = {'full': 127, 'core': 53}  # the library after a clean `lake build`; route B with its imports


def record_digest(record):
    """What this checker uses of the v1.2 record; the published copy differs in a masked account name only."""
    audit = next(c['output'] for c in record['commands'] if c['label'] == 'axioms')
    return digest(json.dumps([record['status'], record['source_sha256'], audit], sort_keys=True).encode())


# ---------------------------------------------------------------- 1. the sources

def strip_comments(text):
    """The text without `--` and nested `/- -/` comments (no Lean string of the library contains either)."""
    out, i, depth = [], 0, 0
    for m in re.finditer(r'/-|-/|--[^\n]*|\n|[^\n/-]+|.', text):
        t = m.group(0)
        if t.startswith('--') and depth:
            # inside a block comment `--` is ordinary text, but `--/` would end it
            depth -= t.count('-/') if '-/' in t else 0
        elif t == '/-':
            depth += 1
        elif t == '-/' and depth:
            depth -= 1
        elif t == '\n' or (not depth and not t.startswith('--')):
            out.append(t)
        require(depth >= 0, 'Comment brackets do not match')
    require(depth == 0, 'An unterminated comment')
    return ''.join(out)


COMMAND = re.compile(r'(?:@\[|#|(?!(?:by|fun|then|else|do|where|termination_by|decreasing_by|at|with|from)\b)[a-z_]+\b)')
DECL = re.compile(r'((?:@\[[^\]]*\]\s*)*)((?:(?:private|protected|noncomputable|local|scoped)\s+)*)'
                  r'(theorem|lemma|def|abbrev|structure|inductive|instance|class|example)\s+(\S+)', re.S)


def norm(s):
    return ' '.join(s.split())


def read_module(text):
    """imports, {full name: (kind, modifiers and attributes, statement, whole text)}, other commands."""
    blocks = []
    for line in strip_comments(text.replace('\r\n', '\n')).split('\n'):
        if COMMAND.match(line):
            blocks.append([line])
        elif blocks:
            blocks[-1].append(line)
        else:
            require(not line.strip(), 'Text before the first command: ' + line[:60])
    imports, decls, others, spaces = [], {}, [], []
    for block in ('\n'.join(b) for b in blocks):
        if block.startswith('import '):
            imports.append(norm(block))
        elif re.match(r'namespace (\S+)', block):
            spaces.append(block.split()[1])
        elif re.match(r'end (\S+)', block) and spaces and spaces[-1] == block.split()[1]:
            spaces.pop()
        elif DECL.match(block):
            attributes, modifiers, kind, name = DECL.match(block).groups()
            depth, statement = 0, block
            for i, c in enumerate(block):
                depth += (c in '([{⟨') - (c in ')]}⟩')
                if depth == 0 and block.startswith(':=', i):
                    statement = block[:i]
                    break
            full = '.'.join(spaces + [name])
            if kind in ('example', 'instance'):  # may have no name
                full += '#' + str(len(decls))
            require(full not in decls, 'Declared twice: ' + full)
            decls[full] = (kind, norm(attributes + ' ' + modifiers), norm(statement), norm(block))
        else:
            others.append(norm(block))
    return imports, decls, others


def words(text):
    """Identifiers not written after a dot: what `open` and the current namespace can resolve."""
    return set(re.findall(r"(?<![\w.'!?₀-₉])[^\W\d][\w'!?₀-₉]*", text))


def compare(old, new):
    """The v1.2 declarations are in the present sources unchanged. `old`, `new`: {path: text} of the changed files."""
    require(set(old) == set(new), 'The changed files are not the listed ones')
    counts, public, added = {}, {}, {}
    parsed = {}
    for name in sorted(new):
        short = Path(name).stem
        require(FORBIDDEN.search(strip_comments(new[name])) is None, 'Forbidden word in ' + short)
        (oi, od, oo), (ni, nd, no) = parsed[name] = read_module(old[name]), read_module(new[name])
        require(oi == ni, 'Imports changed in ' + short)
        gone = sorted(set(od) - set(nd))
        require(gone == PINS['removed_private'].get(short, []) and all('private' in od[n][1] for n in gone),
                'Declarations missing from ' + short + ': ' + ', '.join(gone))
        for n in set(od) - set(gone):
            require(od[n][:3] == nd[n][:3], 'Statement changed: ' + n)
            require(od[n][0] in ('theorem', 'lemma') or od[n][3] == nd[n][3], 'Definition changed: ' + n)
        more = set(nd) - set(od)
        require({nd[n][0] for n in more} <= {'theorem', 'def', 'abbrev', 'structure'}, 'A new kind of command in ' + short)
        require({nd[n][1] for n in more} <= {'', 'private'}, 'An attribute on an added declaration in ' + short)
        extra = [c for c in no if c not in oo]
        require(all(re.fullmatch(r'section(?: \w+)?|end(?: \w+)?|set_option (?:maxRecDepth|maxHeartbeats) \d+(?: in)?'
                                 r'|open Abalone\.[\w.]+(?: \([\w ]+\))?', c) for c in extra),
                'An unexpected command in ' + short + ': ' + str(extra)[:200])
        require(all(re.fullmatch(r'set_option (?:maxRecDepth|maxHeartbeats) \d+(?: in)?', c) for c in oo if c not in no),
                'A command of ' + short + ' is gone')
        added[name] = {n.rsplit('.', 1)[-1] for n in more}
        public[name] = {n for n in more if 'private' not in nd[n][1]}
        th = [n for n in nd if nd[n][0] == 'theorem']
        private = sum('private' in nd[n][1] for n in th)
        counts[short] = [len(th) - private, private]
    everywhere = {n.rsplit('.', 1)[-1] for s in public.values() for n in s}
    for name, (o, _) in parsed.items():
        used = set().union(*(words(d[2] if d[0] == 'theorem' else d[3]) for d in o[1].values()))
        caught = used & (added[name] | everywhere)
        require(not caught, 'An added name occurs in an old statement of ' + Path(name).stem + ': ' + str(sorted(caught)))
    eight = sorted(n for m in EIGHT for n in public['formal/Abalone/' + m + '.lean']
                   if parsed['formal/Abalone/' + m + '.lean'][1][1][n][0] == 'theorem')
    require(eight == PINS['new_public_theorems_of_the_eight'], 'The new public theorems of the eight modules differ')
    require({m: counts[m] for m in EIGHT} == PINS['theorems_public_private'], 'Theorem counts differ: ' +
            str({m: counts[m] for m in EIGHT}))
    return counts, everywhere


def tampered(new):
    """Changes that must be rejected, each with the expected message."""
    p = lambda m: 'formal/Abalone/' + m + '.lean'
    search, human, base = p('UpperSearch'), p('StrongHuman'), p('RBaseGates')

    def sub(name, a, b):
        require(new[name].count(a) >= 1, 'Tamper target missing: ' + a[:50])
        return {**new, name: new[name].replace(a, b, 1)}
    start = new[search].index('def agreeB ')
    body = new[search][start:new[search].index('\n\n', start)]
    hollow = ('def agreeB (x : Board) : Bool :=\n  if (code x.black &&& code x.gray) == 0 then code x.black < 1024 '
              '&& code x.gray < 1024 else true')
    end = '\nend Abalone.UpperSearch'
    return {
        'an empty agreeB': (sub(search, body, hollow), 'Definition changed: Abalone.UpperSearch.agreeB'),
        'a weaker fixed point': (sub(search, 'theorem fixed : masks 13 = masks 12', 'theorem fixed : masks 13 = masks 13'),
                                 'Statement changed: Abalone.UpperSearch.fixed'),
        'a renamed theorem': (sub(search, 'theorem fixed :', 'theorem fixed_point :'), 'Declarations missing from UpperSearch'),
        'a sorry': (sub(search, 'theorem fixed : masks 13 = masks 12 := by decide +kernel',
                        'theorem fixed : masks 13 = masks 12 := sorry'), 'Forbidden word in UpperSearch'),
        'an import': (sub(search, 'import Abalone.XBaseGeometry\n',
                          'import Abalone.XBaseGeometry\nimport Abalone.LevelTable\n'), 'Imports changed in UpperSearch'),
        'a notation': (sub(search, end, '\nnotation "W" => 1\n' + end), 'Forbidden word in UpperSearch'),
        'an instance': (sub(search, end, '\ninstance foo : Inhabited Nat := ⟨1⟩\n' + end), 'A new kind of command in UpperSearch'),
        'a captured name': (sub(search, end, '\nprivate def finite : Nat := 0\nprivate def successors : Nat := 0\n'
                                'private def Board : Nat := 0\n' + end), 'An added name occurs in an old statement'),
        'an unlisted public theorem': (sub(base, 'private theorem ', 'theorem '), 'The new public theorems of the eight modules'),
        'an unlisted private theorem': (sub(human, '\nend Abalone.StrongHuman', '\nprivate theorem extra : True := trivial\n'
                                            '\nend Abalone.StrongHuman'), 'Theorem counts differ'),
    }


def static_checks():
    present = {p.relative_to(ROOT).as_posix(): sha(p) for p in FORMAL.rglob('*.lean') if '.lake' not in p.parts}
    present.update({n: sha(ROOT / n) for n in PINS['files'] if n not in present})
    wrong = sorted(n for n in set(present) | set(PINS['files']) if present.get(n) != PINS['files'].get(n))
    require(not wrong, 'Files that are not the pinned ones: ' + ', '.join(wrong[:8]))
    record = json.loads(RECORD.read_text(encoding='utf-8'))
    require(record_digest(record) == PINS['v1_2_record'], 'The v1.2 record changed')
    before = record['source_sha256']
    with zipfile.ZipFile(OLD_ZIP) as z:
        old = {n: z.read(n) for n in z.namelist()}
    lean = [n for n in present if n.endswith('.lean')]
    require({n for n in before if n.endswith('.lean')} == set(lean), 'The library does not have the files of v1.2')
    require({n: digest(b) for n, b in old.items()} == {n: before[n] for n in old}, 'v1_2_sources.zip is not v1.2')
    require({n for n in present if before.get(n, present[n]) != present[n]} == set(old),
            'The changed files are not those of v1_2_sources.zip')
    require(old['formal/lakefile.toml'] + b'' == b''.join(
        l for l in (FORMAL / 'lakefile.toml').read_bytes().splitlines(True) if l.strip() != b'weakLeanArgs = ["-j1"]'),
        'lakefile.toml differs by more than weakLeanArgs')
    for n in lean:
        text = strip_comments((ROOT / n).read_text(encoding='utf-8'))
        require(FORBIDDEN.search(text) is None, 'Forbidden word in ' + n)
    old_text = {n: b.decode('utf-8') for n, b in old.items() if n.endswith('.lean')}
    new_text = {n: (ROOT / n).read_text(encoding='utf-8') for n in old_text}
    _, everywhere = compare(old_text, new_text)
    for n in sorted(set(lean) - set(old_text)):
        if n in ('formal/Audit.lean',):
            continue
        _, decls, _ = read_module((ROOT / n).read_text(encoding='utf-8'))
        caught = set().union(set(), *(words(d[2] if d[0] == 'theorem' else d[3]) for d in decls.values())) & everywhere
        require(not caught, 'An added name occurs in a statement of ' + n + ': ' + str(sorted(caught)))
    cases = tampered(new_text)
    for label, (texts, message) in cases.items():
        try:
            compare(old_text, texts)
        except ValueError as e:
            require(message in str(e), 'Wrong reason for ' + label + ': ' + str(e)[:200])
        else:
            raise ValueError('Not rejected: ' + label)
    return old, len(old_text), len(cases)


def old_static_checks(old, out):
    """The v1.2 static checks, unmodified, on a copy of the repository with the v1.2 sources put back."""
    tree = out / 'v1_2_tree'
    skip = shutil.ignore_patterns('records', '.lake', '__pycache__')
    for name in ('formal', 'proofs', 'proofs_v2', 'verification', 'extensions', 'docs'):
        if (ROOT / name).is_dir():
            shutil.copytree(ROOT / name, tree / name, ignore=skip)
    for p in ROOT.glob('*.py'):
        shutil.copy2(p, tree / p.name)
    for name, data in old.items():
        (tree / name).write_bytes(data)

    def one(unit):
        p = subprocess.run([sys.executable, '-X', 'utf8', '-B', str(tree / 'verification' / unit / 'check.py'),
                            '--static-only', '--output', str(tree / '.review' / unit)], cwd=tree, capture_output=True,
                           text=True, encoding='utf-8', errors='replace', stdin=subprocess.DEVNULL)
        last = ((p.stdout + p.stderr).strip().splitlines() or [''])[-1]
        require(p.returncode == 0 and last.startswith('PASS'), 'v1.2 static checks of ' + unit + ': ' + last[:300])
        return unit
    with ThreadPoolExecutor(4) as pool:
        done = list(pool.map(one, STATIC_UNITS))
    shutil.rmtree(tree)
    return done


# ---------------------------------------------------------------- 2. Lean

def load_unit(unit):
    """A v1.2 checker as a module, for its examples, allowed lists and judging functions."""
    keep = list(sys.path)
    sys.path[:0] = [str(V / unit), str(ROOT)]
    for name in ('fixtures', 'generate'):
        sys.modules.pop(name, None)
    spec = importlib.util.spec_from_file_location('v1_2_' + unit, V / unit / 'check.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    for name in ('fixtures', 'generate'):
        sys.modules.pop(name, None)
    sys.path[:] = keep
    return module


def judge_unit(unit, output):
    """The unit's own check_reports. Its rule that the module has no other theorem does not hold in v1.3: the names
    it calls unexpected are set aside, everything else is judged by it, and the names set aside must reach no
    forbidden name, module or axiom, except the pinned generated equations (no reported theorem uses them, or
    that theorem would be rejected)."""
    module, aside = UNITS[unit], set()
    parse, phrase = module.parse_reports, 'Reports for unexpected declarations: '
    try:
        module.check_reports(output)
    except ValueError as e:
        require(str(e).startswith(phrase), unit + ': ' + str(e)[:400])
        aside = set(str(e)[len(phrase):].split(', '))
    module.parse_reports = lambda text: {n: r for n, r in parse(text).items() if n not in aside}
    try:
        module.check_reports(output)
    finally:
        module.parse_reports = parse
    reports = parse(output)
    require(aside <= set(reports), 'Unreadable report names in ' + unit)
    bad = sorted(n for n in aside if reports[n][0] or reports[n][1] - module.MODULES or reports[n][2] - ALLOWED)
    require(bad == PINS['generated_exceptions'].get(unit, []), 'An added theorem of ' + unit +
            ' reaches something forbidden: ' + ', '.join(bad)[:400])
    return len(reports) - len(aside), len(aside)


def judge_maximum(search, lower):
    """The rules of verification/maximum_twelve/check.py for its two dependency reports."""
    m = UNITS['maximum_twelve']
    require('MISSING' not in search + lower, 'A dependency report names a constant that does not exist')
    low = dict(re.findall(r'DEPS (\S+) \| (\S+)', lower))
    require(low.pop('Abalone.DistanceLowerMap.h01_no_eleven', 'NONE') != 'NONE', 'Lower control not caught')
    require(sorted(low) == sorted(m.LOWER_ROOTS) and set(low.values()) == {'NONE'}, 'Lower half: ' + str(low))
    named = dict(re.findall(r'NAMED (\S+) \| (\S+)', search))
    mods = {k: {x for x in v.split(',') if x} for k, v in re.findall(r'MODULES (\S+) \| (\S*)', search)}
    strong = 'Abalone.StrongSolution.strong_solution'
    require(all(strong in named[c] for c in [*m.COMPARISON, 'Abalone.DistanceLowerMap.h01_no_eleven']) and
            named['Abalone.StructuralDistanceMap.upper_W'] != 'NONE' and
            any(m.TABLE_MODULES.match(x) for x in mods['Abalone.StructuralDistanceMap.upper_W']), 'Search control not caught')
    extra = {}
    for label, roots in (('WHOLE_MODULES', m.WHOLE_ROOTS), ('SOLUTION_MODULES', m.SOLUTION_ROOTS),
                         ('CLASSIFY_MODULES', m.CLASSIFY_ROOTS),
                         ('UPPER_MODULES', ['Abalone.MaximumTwelve.all_wins_within_twelve'])):
        require(all(named[r] == 'NONE' and mods[r] for r in roots), 'A forbidden constant is reached: ' + label)
        extra[label] = sorted(set().union(*(mods[r] for r in roots)) - getattr(m, label))
    require(not any(extra.values()), 'Modules outside the allowed lists: ' + str(extra))
    require(not any(m.TABLE_MODULES.match(x) for r in m.WHOLE_ROOTS for x in mods[r]), 'A table module is reached')
    return extra


def judge_agreement(output):
    require('MISSING' not in output, 'The agreement report names a constant that does not exist')
    r = {k: set(v.split(',')) - {''} for k, v in re.findall(r'AGREE (\S+) \| (\S*)', output)}
    u = 'Abalone.UpperSearch.'
    rules, agree, boolean = 'Abalone.Rules.successors', u + 'agree', {u + 'agreeB', u + 'agree_rows'}
    require(len(r) == 8 and all(rules in v and u + 'fsucc' in v for v in r.values()), 'Not tied to the rules: ' + str(r))
    require(agree not in r[u + 'agreeB'] and all(agree in r[u + n] for n in ('agree_abc', 'agree_hij', 'agree_rows')),
            'The rows do not follow from agree')
    require(not r[agree] & boolean, 'agree rests on the rows')
    for n in (u + 'twelve', 'Abalone.SearchSolution.classify', 'Abalone.MaximumTwelve.maximum_twelve'):
        require(agree in r[n] and not r[n] & boolean, n + ' does not rest on agree alone')


AXIOMS = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def judge_audit(output, record):
    found = {}
    for name, body in AXIOMS.findall(output):
        require(name not in found, 'Audited twice: ' + name)
        found[name] = sorted(v.strip() for v in body.split(',') if v.strip())
        require(set(found[name]) <= ALLOWED, 'Nonstandard axiom in ' + name)
    listed = re.findall(r'^#print axioms (\S+)', (FORMAL / 'Audit.lean').read_text(encoding='utf-8'), re.M)
    require(len(listed) == 4032 and set(listed) == set(found), 'The audit is not the 4,032 listed declarations')
    sets = {}
    for deps in found.values():
        key = ', '.join(deps) or 'none'
        sets[key] = sets.get(key, 0) + 1
    require(sets == PINS['axiom_sets'], 'Axiom sets differ: ' + str(sets))
    old = next(c['output'] for c in record['commands'] if c['label'] == 'axioms')
    require(AXIOMS.sub('', output).split() == AXIOMS.sub('', old).split(), 'The `#check` lines differ from the v1.2 record')
    return sets


UNITS = {}


def check_replay(path):
    """The replay record of run_leanchecker.py, judged by its lists and by the files present, not by its status alone."""
    spec = importlib.util.spec_from_file_location('run_leanchecker', FORMAL / 'run_leanchecker.py')
    runner = sys.modules['run_leanchecker'] = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    replay = json.loads(path.read_text(encoding='utf-8'))
    modules, target = replay['modules'], replay['target']
    require(replay['status'] == 'PASS' and target in REPLAY_MODULES, 'The replay did not pass')
    olean_dir, built, closure = runner.discover_built_modules(FORMAL)
    wanted = closure if target == 'full' else runner.resolve_plan(FORMAL, olean_dir, built, 'core', None, 4)[1]
    require(set(modules) == wanted and len(modules) == replay['accounted'] == REPLAY_MODULES[target],
            'The replay does not cover the modules of its target')
    ran = [m for r in replay['runs'] for m in r['modules']]
    require(all(r['exit'] == 0 for r in replay['runs']) and
            sorted(ran + replay['umbrellas_checked_in_source']) == sorted(modules) and
            replay['umbrellas_checked_in_source'] == (['Abalone'] if target == 'full' else []),
            'A module was not replayed exactly once')
    require(all(PINS['files']['formal/' + m.replace('.', '/') + '.lean'] == h['lean'] for m, h in modules.items()),
            'The replay is not of the pinned sources')
    require(runner.hash_modules(FORMAL, olean_dir, set(modules)) == modules, 'The replay is not of the present compiled files')
    return {**{k: replay[k] for k in ('target', 'accounted', 'replayed', 'digests', 'total_wall_seconds')},
            'record_sha256': sha(path)}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--static-only', action='store_true')
    parser.add_argument('--jobs', type=int, default=2, help='Lean processes at the same time (default 2)')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay', choices=('none', 'core', 'full'), default='none')
    group.add_argument('--replay-record', type=Path, help='JSON written by run_leanchecker.py --json')
    args = parser.parse_args()
    out = args.output.resolve()
    require(out.is_relative_to(ROOT / '.review'), 'Output must be below .review')
    require(not out.exists(), 'Use a new output directory')
    out.mkdir(parents=True)
    started = time.time()
    old, changed, cases = static_checks()
    units = old_static_checks(old, out)
    print(f'static: {changed} changed Lean files carry every v1.2 declaration; {cases} tampered sources rejected; '
          f'{len(units)} v1.2 static checks pass on the v1.2 sources', flush=True)
    if args.static_only:
        print('PASS (static only)')
        return
    lake = shutil.which(args.lake)
    require(lake is not None, 'Lake not found; provide --lake with its executable path')
    record = json.loads(RECORD.read_text(encoding='utf-8'))
    inputs = sorted({*PINS['files'], *(p.relative_to(ROOT).as_posix() for u in {*STATIC_UNITS, *FIXTURE_UNITS, 'lean_v1_3'}
                     for p in (V / u).iterdir() if p.suffix in ('.py', '.lean', '.json', '.zip')),
                     'verification/appendix_d/verify_appD.py', 'proofs_v2_en/verify_ledgers.py',
                     'formal/run_leanchecker.py', 'paper/abalone223.tex'})
    before = {n: sha(ROOT / n) for n in inputs}
    report = dict(status='RUNNING', command=['python', *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), source_sha256=before,
                  static=dict(changed_lean_files=changed, tampered_sources_rejected=cases, v1_2_static_checks=units),
                  commands=[], stdlib_imports_trusted=True, replay_fresh=False)
    env = dict(os.environ, PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1', LEAN_NUM_THREADS='1')

    def run(label, cmd, cwd=FORMAL, expected=0, reason=None, extra_env=None):
        begin = time.time()
        p = subprocess.run(cmd, cwd=cwd, env={**env, **(extra_env or {})}, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, encoding='utf-8', errors='replace',
                           stdin=subprocess.DEVNULL, creationflags=getattr(subprocess, 'BELOW_NORMAL_PRIORITY_CLASS', 0))
        log = out / (label.replace(':', '/') + '.log')
        log.parent.mkdir(parents=True, exist_ok=True)
        log.write_text(p.stdout, encoding='utf-8')
        entry = dict(label=label, command=[Path(cmd[0]).stem, *(str(c).replace(str(ROOT), '.') for c in cmd[1:])],
                     exit_code=p.returncode, seconds=round(time.time() - begin, 1), output_sha256=digest(p.stdout.encode()))
        if expected:
            entry['expected_diagnostic'] = reason
        report['commands'].append(entry)
        require((p.returncode == 0) == (expected == 0), 'Unexpected exit for ' + label + ': ' + p.stdout[-1200:])
        if expected:
            low = p.stdout.lower()
            require(reason in low, 'Wrong rejection reason for ' + label)
            require(not any(w in low for w in ('unknown module', 'unknown constant', 'unknown identifier',
                                               'file does not exist', 'maximum recursion', 'deep recursion', 'heartbeats')),
                    'Import, name or resource failure is not a false-claim rejection: ' + label)
        return p.stdout

    lean = [lake, 'env', 'lean', '-j1', '-DautoImplicit=false']
    require('version 4.35.0,' in run('version', [lake, 'env', 'lean', '--version']), 'Wrong Lean version')
    run('strict-build', [lake, 'build'])
    print('strict build', flush=True)
    report['axiom_sets'] = judge_audit(run('axioms', [*lean, '-DwarningAsError=true', 'Audit.lean']), record)
    print('axioms', report['axiom_sets'], flush=True)
    UNITS.update({u: load_unit(u) for u in FIXTURE_UNITS})
    jobs = [('deps:' + u, V / u / 'deps.lean') for u in ROUTE_B]
    jobs += [('deps:' + u, V / u / 'table_free.lean') for u in ('structural_argument', 'structural_classes')]
    jobs += [('deps:search', V / 'maximum_twelve/search_deps.lean'), ('deps:lower_half', V / 'maximum_twelve/lower_half_deps.lean'),
             ('deps:agreement', HERE / 'agreement_deps.lean')]
    with ThreadPoolExecutor(args.jobs) as pool:
        got = dict(zip([n for n, _ in jobs], pool.map(lambda j: run(j[0], [*lean, str(j[1])]), jobs)))
    report['dependency_reports'] = {u: dict(zip(('judged_by_the_unit', 'added'), judge_unit(u, got['deps:' + u]))) for u in ROUTE_B}
    a = UNITS['structural_argument']
    a.check_reports(a.parse_reports(got['deps:structural_argument']))
    UNITS['structural_classes'].check_reports(got['deps:structural_classes'])
    report['outside_allowed_modules'] = judge_maximum(got['deps:search'], got['deps:lower_half'])
    judge_agreement(got['deps:agreement'])
    print('dependencies', report['outside_allowed_modules'], flush=True)
    examples = []
    for u in FIXTURE_UNITS:
        folder = out / 'examples' / u
        folder.mkdir(parents=True)
        for label, (expected, text, reason) in UNITS[u].FIXTURES.items():
            path = folder / (label.replace(':', '_') + '.lean')
            path.write_text(text, encoding='utf-8', newline='\n')
            examples.append((u, label, expected, reason, path, folder))
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(lambda x: run('examples:' + x[0] + ':' + x[1], [*lean, '-DwarningAsError=true', '--root=' + str(x[5]),
                                    str(x[4])], expected=x[2], reason=x[3]), examples))
    report['examples'] = {u: [sum(x[0] == u and x[2] == 0 for x in examples), sum(x[0] == u and x[2] != 0 for x in examples)]
                          for u in FIXTURE_UNITS}
    require(report['examples'] == PINS['examples_true_false'], 'Example counts differ: ' + str(report['examples']))
    print('examples (true, false)', report['examples'], flush=True)
    strict = [sys.executable, '-W', 'error', '-OO', '-X', 'utf8', '-B']
    require(run('verify_appD', [*strict, str(V / 'appendix_d/verify_appD.py')], ROOT).strip().endswith('ALL OK'), 'verify_appD')
    require(run('verify_ledgers', [*strict, str(ROOT / 'proofs_v2_en/verify_ledgers.py')], ROOT).strip()
            .endswith('ALL ENGLISH REPLY LEDGERS OK'), 'verify_ledgers')
    if args.replay != 'none':
        run('replay', [sys.executable, '-B', str(FORMAL / 'run_leanchecker.py'), '--target', args.replay, '--lake', lake,
                       '--json', str(out / 'REPLAY.json')], ROOT)
    elif args.replay_record:
        shutil.copyfile(args.replay_record, out / 'REPLAY.json')
    if (out / 'REPLAY.json').exists():
        report['replay'] = {**check_replay(out / 'REPLAY.json'), 'made_by_this_run': args.replay_record is None}
    require(before == {n: sha(ROOT / n) for n in inputs}, 'A checked input changed')
    report['commands'].sort(key=lambda c: c['label'])
    target = report.get('replay', {}).get('target')
    report.update(status={'full': 'PASS', 'core': 'PASS_WITH_CORE_REPLAY', None: 'PASS_WITHOUT_REPLAY'}[target], seconds=round(time.time() - started))
    (out / 'EXECUTIONS.json').write_text(json.dumps(report, ensure_ascii=False, indent=1) + '\n', encoding='utf-8', newline='\n')
    print(report['status'], report['seconds'], 's')


if __name__ == '__main__':
    main()
