"""Check a direct safety invariant for Lemma R, without W/D/L lists or retrograde.

Only legal moves, immediate ejection, central ownership, and the written threat
conditions enter the construction. The Markdown appendix is the finite closure
certificate; surrounding natural-language arguments are not formally checked.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
import hashlib
from itertools import combinations
import json
import math
from pathlib import Path
import platform
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.dont_write_bytecode = True
from verification.split_tactics_compression import check as g
from extensions.v3.code.io_utils import guard_output_file

require = g.require
CENTER = frozenset((4, 5))
EXCEPTION_WORDS = ('adi/cfj;B', 'aeh/cfj;B', 'afh/deg;B')
BRIDGE_WORDS = ('ace/bfg;B', 'ace/fgh;B', 'abj/fgi;B')
BRIDGE_ACTIONS = ('a→d', 'a→d', 'ab→de')
CERTIFICATE = ROOT / 'proofs/r_invariant/RETURN_CERTIFICATE.md'
PROOF = ROOT / 'proofs/LEMMA_R_INVARIANT.md'
PREMISES = ('proofs/PROOFS.md', 'proofs/PROOF_FOUNDATIONS.md', 'proofs/THREAT_ANSWERS.md')
TACTICS = (
    ('RX1', 'adi/cfj;B', 2, 'ALL'), ('RX2', 'aeh/cfj;B', 2, 'ALL'),
    ('RX3', 'afh/deg;B', 2, 'ALL'), ('RY1', 'ade/cfj;G', 1, 'fj→bf'),
    ('RY2', 'adh/cfj;G', 1, 'cf→be'), ('RY3', 'afi/deg;G', 1, 'g→j'),
)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def orbit(s):
    return {g.transform(s, sym) for sym in g.MAPS}


def canonical(s):
    return min(orbit(s))


def all_black_states():
    for b in combinations(range(10), 3):
        for w in combinations([x for x in range(10) if x not in b], 3):
            yield b, w, 0


@lru_cache(None)
def successors(s):
    require(not g.terminal(s), 'Terminal state has no continuation')
    moves = g.moves(s)
    return tuple(sorted(moves)) if moves else ((s[0], s[1], 1-s[2]),)


@lru_cache(None)
def safe_center(s):
    """The player to move can take both centers with no immediate enemy ejection."""
    m = s[2]
    return any(not g.terminal(t) and CENTER <= set(t[m]) and not g.immediate(t)
               for t in successors(s))


@lru_cache(None)
def category(s):
    """Black is the fixed protected player and is to move."""
    require(s[2] == 0 and not g.terminal(s), 'Category requires a live Black turn')
    if g.immediate(s) or CENTER <= set(s[0]):
        return 'W0'
    if CENTER <= set(s[1]):
        return 'L0'
    victims = {v for pair, v in g.PAIRS
               if set(g.cells(pair)) <= set(s[1]) and g.LETTERS.index(v) in s[0]}
    center_threat = safe_center((s[0], s[1], 1))
    if len(victims) >= 2:
        return 'Ⅰ'
    if victims:
        return 'Ⅲ' if center_threat else 'Ⅱ'
    return 'Ⅳ' if center_threat else 'Ⅴ'


@lru_cache(None)
def answers(s):
    """Different successor positions that do not concede ejection or safe center."""
    require(s[2] == 0, 'Answers require Black turn')
    return tuple(t for t in successors(s)
                 if not g.terminal(t) and not g.immediate(t)
                 and not CENTER <= set(t[1]) and not safe_center(t))


@lru_cache(None)
def exceptions():
    return frozenset(t for word in EXCEPTION_WORDS for t in orbit(g.parse(word)))


@lru_cache(None)
def bridges():
    return frozenset(t for word in BRIDGE_WORDS for t in orbit(g.parse(word)))


@lru_cache(None)
def r_domain(s):
    k = category(s)
    if k in ('Ⅱ', 'Ⅴ'):
        return bool(answers(s)) and s not in exceptions()
    return k in ('Ⅲ', 'Ⅳ') and len(answers(s)) >= 2


def inside(s):
    return category(s) == 'W0' or r_domain(s) or s in bridges()


@lru_cache(None)
def capacity(s):
    if category(s) == 'W0':
        return math.inf
    if category(s) == 'L0' or s in exceptions():
        return 0
    return len(answers(s))


@lru_cache(None)
def score(t):
    require(t[2] == 1 and not g.immediate(t), 'Unsafe intermediate Gray turn')
    ys = successors(t)
    require(all(not g.terminal(y) for y in ys), 'Gray can eject inside the invariant')
    return (-min(capacity(y) for y in ys),
            sum(category(y) in ('Ⅲ', 'Ⅳ') and capacity(y) == 1 for y in ys))


def choices(s):
    a = answers(s)
    require(a, 'No surviving answer: '+g.show(s))
    best = min(score(t) for t in a)
    return tuple(t for t in a if score(t) == best)


def apply_action(s, text):
    if text == 'pass':
        require(not g.moves(s), 'Pass with a legal geometric move')
        return s[0], s[1], 1-s[2]
    m = re.fullmatch(r'([a-j]{1,3})→([a-j]{1,3})', text)
    require(m is not None, 'Malformed action: '+text)
    group, dest = set(g.cells(m[1])), set(g.cells(m[2]))
    own = set(s[s[2]])
    require(group <= own and len(group) == len(dest), 'Wrong moving group')
    points = {g.coordinate.COORDS[i] for i in group}
    target = {g.coordinate.COORDS[i] for i in dest}
    require(len(group) == 1 or g.coordinate.contiguous_axis(points) is not None, 'Nonlinear group')
    require(any({g.coordinate.add(p, d) for p in points} == target for d in g.coordinate.DIRECTIONS), 'Not a unit translation')
    require(not (dest-group) & own, 'Blocked action')
    after = tuple(sorted((own-group) | dest))
    found = [t for t in successors(s) if not g.terminal(t) and t[s[2]] == after]
    require(len(found) == 1, 'Action is not a unique legal successor')
    return found[0]


@lru_cache(None)
def describe(s, t):
    if not g.moves(s):
        require(apply_action(s, 'pass') == t, 'Wrong pass successor')
        return 'pass'
    own = set(s[s[2]])
    result = []
    for size in (1, 2, 3):
        for group in combinations(sorted(own), size):
            pts = {g.coordinate.COORDS[i] for i in group}
            if size > 1 and g.coordinate.contiguous_axis(pts) is None:
                continue
            for direction in g.coordinate.DIRECTIONS:
                dest = {g.coordinate.add(p, direction) for p in pts}
                if not dest <= set(g.coordinate.COORDS):
                    continue
                cells = {g.coordinate.COORDS.index(p) for p in dest}
                if (own-set(group)) | cells != set(t[s[2]]) or (cells-set(group)) & own:
                    continue
                action = g.labels(group)+'→'+g.labels(sorted(cells))
                if apply_action(s, action) == t:
                    result.append((size, action))
    require(result, 'No unit move describes '+g.show(s)+' → '+g.show(t))
    return min(result)[1]


def reason(s):
    if category(s) == 'W0':
        return 'W0'
    if r_domain(s):
        return 'R'+category(s)+'('+str(len(answers(s)))+')'
    for i, word in enumerate(BRIDGE_WORDS, 1):
        for sym in g.MAPS:
            if g.transform(s, sym) == g.parse(word):
                return f'C{i}[{sym}]'
    raise ValueError('Outside return region: '+g.show(s))


def score_text(t):
    a, b = score(t)
    return ('WIN' if math.isinf(a) else str(int(-a))), str(b)


def certificate_row(i, s):
    t = min(choices(s))
    a, b = score_text(t)
    replies = ' / '.join(describe(t, y)+'='+g.show(y)+'@'+reason(y) for y in successors(t))
    return (f'RI{i:03}', g.show(s), describe(s, t), a, b, replies)


def read_certificate(path):
    rows = {}
    for line in path.read_text(encoding='utf8').splitlines():
        if not line.startswith('|'):
            continue
        r = tuple(c.strip() for c in line.strip().strip('|').split('|'))
        if r == ('ID', '국면', '흑의 선택', '최소 여유', '외길 수', '회색 응수=도착@근거'):
            continue
        if len(r) == 6 and all(re.fullmatch(r':?-+:?', c) for c in r):
            continue
        require(len(r) == 6 and re.fullmatch(r'RI\d{3}', r[0]) is not None, 'Malformed certificate row')
        require(r[0] not in rows, 'Duplicate certificate ID: '+r[0])
        rows[r[0]] = r
    require(rows, 'Empty certificate')
    return rows


def compute():
    states = tuple(all_black_states())
    require(len(states) == 4200, 'Wrong state universe')
    region = {s for s in states if r_domain(s)}
    extra = set(bridges())
    require(len(exceptions()) == 8 and len(extra) == 12, 'Exception or bridge orbit size differs')
    require(not region & extra and all(category(s) == 'Ⅳ' and len(answers(s)) == 1 for s in extra), 'Bridge membership differs')
    family = region | extra
    easy = {s for s in family if safe_center(s)}
    critical = family-easy
    # The easy family has a written general argument: safe ownership survives
    # every nonterminal opponent move (central ownership, PROOFS theorem 4).
    for s in easy:
        ts = [t for t in successors(s) if not g.terminal(t) and CENTER <= set(t[0]) and not g.immediate(t)]
        require(ts and all(all(not g.terminal(y) and category(y) == 'W0' for y in successors(t)) for t in ts), 'Safe-center exit fails')
    # Independent finite closure obligation; no stored or solved outcome appears.
    metrics = Counter()
    bottleneck_states = set()
    for s in sorted(family):
        top = choices(s)
        for t in top:
            require(-score(t)[0] >= 1, 'Worst future capacity is zero')
            require(score(t)[1] <= 1, 'More than one compound single-answer return')
            if score(t)[1]:
                bottleneck_states.add(s)
            require(not g.immediate(t), 'Selected answer permits immediate ejection')
            for y in successors(t):
                require(not g.terminal(y) and inside(y), 'Selected return escapes the invariant: '+g.show(s)+' / '+g.show(y))
                metrics['all_tied_return_edges'] += 1
        metrics['all_tied_choices'] += len(top)
        if s not in easy:
            t = min(top)
            metrics['critical_selected_return_edges'] += len(successors(t))
    reps = sorted({canonical(s) for s in critical})
    require(set().union(*(orbit(s) for s in reps)) == critical, 'Representative coverage differs')
    rows = [certificate_row(i, s) for i, s in enumerate(reps, 1)]
    for i, (word, action) in enumerate(zip(BRIDGE_WORDS, BRIDGE_ACTIONS), 1):
        s = g.parse(word)
        t = apply_action(s, action)
        require(answers(s) == (t,), f'Bridge C{i} is not forced as written')
        require(len(successors(t)) == 6 and all(r_domain(y) for y in successors(t)), f'Bridge C{i} does not return to R')
    summary = {'R_black_states':len(region),'R_by_class':dict(sorted(Counter(category(s) for s in region).items())),
               'bridge_black_states':len(extra),'family_black_states':len(family),'safe_center_exits':len(easy),
               'critical_black_states':len(critical),'critical_representatives':len(reps),
               'bottleneck_black_states':len(bottleneck_states),
               'bottleneck_representatives':len({canonical(s) for s in bottleneck_states}),
               'black_return_region_including_W0':sum(inside(s) for s in states),
               'certificate_gray_reply_rows':sum(len(successors(min(choices(s)))) for s in reps),
               **metrics}
    return rows, summary


def exception_rows():
    """Six strictly descending tactical rows; no outcome/retrograde input."""
    def label(y, rank):
        if y[2] == 1 and (g.immediate(y) or CENTER <= set(y[1]) or safe_center(y)):
            return 'GRAY_WIN'
        if y[2] == 0 and not g.immediate(y) and all(
                not g.terminal(t) and (g.immediate(t) or CENTER <= set(t[1]) or safe_center(t))
                for t in successors(y)):
            return 'ALL_CONCEDE'
        for name, word, lower, _ in TACTICS:
            for sym in g.MAPS:
                if g.transform(y, sym) == g.parse(word):
                    require(lower < rank, 'Exception tactic rank does not decrease')
                    return name+'['+sym+']'
        raise ValueError('Exception tactic has no finite continuation: '+g.show(y))
    result = []
    for name, word, rank, action in TACTICS:
        s = g.parse(word)
        if s[2] == 0:
            require(action == 'ALL' and not g.immediate(s), 'Black exception tactic must include every nonconceding move')
            ts = answers(s)
            require(ts, 'Missing nonconceding exception reply')
        else:
            ts = (apply_action(s, action),)
        branches = ' / '.join(describe(s, t)+'='+g.show(t)+'@'+label(t, rank) for t in ts)
        result.append((name, word, str(rank), action, branches))
    return result


def read_tactics(path):
    rows = {}
    for line in path.read_text(encoding='utf8').splitlines():
        if not line.startswith('| R'):
            continue
        r = tuple(c.strip() for c in line.strip().strip('|').split('|'))
        require(len(r) == 5 and re.fullmatch(r'R[XYZ]\d', r[0]) is not None, 'Malformed exception-tactic row')
        require(r[0] not in rows, 'Duplicate exception-tactic ID')
        rows[r[0]] = r
    return rows


def check_explanatory_moves():
    """The small board arguments printed in sections 2 and 6, including all moves."""
    s = g.parse('ade/bcf;B')
    ts = successors(s)
    require(len(ts) == 6 and all(g.immediate(t) for t in ts), 'First exception ending differs')
    require(sum(0 in t[0] for t in ts) == 5 and
            apply_action(s, 'ae→ei')[0] == g.cells('dei'), 'Ejection-line explanation differs')
    s = g.parse('adh/bej;B')
    t = apply_action(s, 'h→i')
    require(successors(s) == (t,), 'Second exception ending is not forced')
    y = apply_action(t, 'j→f')
    require(CENTER <= set(y[1]) and not g.immediate(y), 'Second ending has no safe center')
    s = g.parse('afi/dej;B')
    counts = Counter()
    for t in successors(s):
        action = 'de→ef' if 5 in t[0] else 'j→f'
        y = apply_action(t, action)
        require(CENTER <= set(y[1]) and not g.immediate(y), 'Third ending center response fails')
        counts[action] += 1
    require(counts == {'de→ef':3, 'j→f':3}, 'Third ending move partition differs')
    s = g.parse('cde/bfg;B')
    require(category(s) == 'Ⅴ' and not answers(s), 'Turn-sensitive checkpoint explanation differs')
    require(g.transform(apply_action(g.parse('abj/fgi;B'), 'ab→de'), 'H') ==
            g.parse('cde/bfg;G'), 'Two-checkpoint identification differs')


def check(certificate, proof=PROOF):
    expected, summary = compute()
    claimed = read_certificate(certificate)
    require(set(claimed) == {r[0] for r in expected}, 'Certificate ID coverage differs')
    for r in expected:
        require(claimed[r[0]] == r, 'Certificate row differs: '+r[0])
    tactical = exception_rows()
    claimed_tactics = read_tactics(proof)
    require(claimed_tactics == {r[0]:r for r in tactical}, 'Exception-tactic certificate differs')
    check_explanatory_moves()
    summary['exception_tactic_rows'] = len(tactical)
    summary['exception_retained_edges'] = sum(len(r[4].split(' / ')) for r in tactical)
    inputs = {str(certificate.resolve()):digest(certificate), str(proof.resolve()):digest(proof)}
    for module in tuple(sys.modules.values()):
        name = getattr(module, '__file__', None)
        if name:
            p = Path(name).resolve()
            if p.is_relative_to(ROOT) and p.suffix == '.py' and p.is_file():
                inputs[p.relative_to(ROOT).as_posix()] = digest(p)
    return {'status':'PASS','python':sys.version,'platform':platform.platform(),'optimization':sys.flags.optimize,
            'scope':'Finite local closure certificate for fixed-Black nonloss; not natural-language formalization',
            'summary':summary,'premises':['Immediate-ejection geometry','Central-ownership theorem','Forced-pass/infinite-play rules'],
            'WDL_lists':'NOT_USED','tablebase':'NOT_USED','retrograde':'NOT_USED','natural_language_formalization':'NOT_RUN',
            'input_sha256':dict(sorted(inputs.items())),
            'mathematical_premises_hashed_not_semantically_checked':{p:digest(ROOT/p) for p in PREMISES}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', type=Path, default=CERTIFICATE)
    parser.add_argument('--proof', type=Path, default=PROOF)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    certificate = args.certificate.resolve()
    proof = args.proof.resolve()
    output = guard_output_file(args.output, inputs=[ROOT/'proofs',ROOT/'verification',ROOT/'results',ROOT/'solve.py',ROOT/'independent.py',ROOT/'extensions/v3',certificate,proof])
    result = check(certificate, proof)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, ensure_ascii=False, indent=2)+'\n', encoding='utf8')
    print('PASS: direct R invariant; '+str(result['summary']['critical_representatives'])+' representatives; no WDL lists or retrograde')


if __name__ == '__main__':
    main()
