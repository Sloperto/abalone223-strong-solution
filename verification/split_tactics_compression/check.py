"""Check the compressed F proof, without assuming any F outcome or response table.

The original F definition rows are claims, not premises. Only two B:L exits use
the earlier B classification. Stored results are read after proof checks finish.
This is a finite-certificate checker, not a natural-language proof assistant.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
from functools import lru_cache
import hashlib
from itertools import combinations
import json
from pathlib import Path
import platform
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.dont_write_bytecode = True
import independent as coordinate
from solve import Board
from extensions.v3.code.io_utils import guard_output_file

BOARD = Board()
LETTERS = 'abcdefghij'
CENTER = {4, 5}
MAPS = dict(zip('ILHR', ('abcdefghij', 'cbagfedjih', 'hijdefgabc', 'jihgfedcba')))
PAIRS = [('ab', 'c'), ('bc', 'a'), ('hi', 'j'), ('ij', 'h'),
         ('ae', 'i'), ('ei', 'a'), ('bf', 'j'), ('fj', 'b'),
         ('be', 'h'), ('eh', 'b'), ('cf', 'i'), ('fi', 'c'), ('ef', 'd'), ('ef', 'g')]
INPUTS = ['proofs/SPLIT_TACTICS.md', 'proofs/PROOFS.md', 'proofs/DEFENDER_REGION.md',
          'proofs/PROOF_FOUNDATIONS.md', 'proofs/CENTER_REDUCTION.md',
          'independent.py', 'solve.py', 'extensions/v3/code/io_utils.py']


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cells(word):
    require(bool(word) and set(word) <= set(LETTERS) and len(set(word)) == len(word), 'Invalid cells: '+word)
    return tuple(sorted(LETTERS.index(c) for c in word))


def labels(part):
    return ''.join(LETTERS[i] for i in part)


def parse(text):
    m = re.fullmatch(r'([a-j]{3})/([a-j]{3})(?:;([BG]))?', text)
    require(m is not None, 'Invalid state: '+text)
    a, b = cells(m[1]), cells(m[2])
    require(not set(a) & set(b), 'Overlapping state: '+text)
    return a, b, int(m[3] == 'G')


def show(s):
    return f'{labels(s[0])}/{labels(s[1])};'+ 'BG'[s[2]]


def flip(s):
    return s[0], s[1], 1-s[2]


def transform(s, word):
    require(re.fullmatch('[ILHR]C?', word) is not None, 'Bad symmetry')
    a, b = (cells(''.join(MAPS[word[0]][i] for i in p)) for p in s[:2])
    return (b, a, 1-s[2]) if word.endswith('C') else (a, b, s[2])


def orbit(s):
    return {transform(s, t+c) for t in MAPS for c in ('', 'C')}


def masks(s):
    return tuple(sum(1 << i for i in p) for p in s[:2]) + (s[2],)


def terminal(s):
    return len(s[0]) < 3 or len(s[1]) < 3


def kind(s):
    a, b = (set(p) & CENTER for p in s[:2])
    if len(a) == 2 or len(b) == 2:
        return 'A'
    if a and b:
        return 'S'
    if not a and not b:
        return 'E'
    return 'B' if (a if s[2] == 0 else b) else 'N'


@lru_cache(None)
def moves(s):
    result = frozenset(coordinate.successor_boards(*s))
    other = {(tuple(i for i in range(10) if t[0] >> i & 1),
              tuple(i for i in range(10) if t[1] >> i & 1), t[2])
             for t in BOARD.moves(masks(s))}
    require(result == other, 'Move-engine disagreement: '+show(s))
    return result


def threatened(own):
    word = set(labels(own))
    return {LETTERS.index(v) for pair, v in PAIRS if set(pair) <= word}


def immediate(s):
    by_geometry = bool(threatened(s[s[2]]) & set(s[1-s[2]]))
    require(by_geometry == any(terminal(t) for t in moves(s)), 'Ejection criterion disagreement: '+show(s))
    return by_geometry


def quiet(s, action):
    m = re.fullmatch(r'([a-j]{1,3})→([a-j]{1,3})', action)
    require(m is not None, 'Bad quiet action: '+action)
    group, dest = set(cells(m[1])), set(cells(m[2]))
    own, opp = set(s[s[2]]), set(s[1-s[2]])
    require(group <= own and len(group) == len(dest), 'Wrong moving group')
    points = {coordinate.COORDS[i] for i in group}
    target = {coordinate.COORDS[i] for i in dest}
    require(len(group) == 1 or coordinate.contiguous_axis(points) is not None, 'Nonlinear group')
    require(any({coordinate.add(p, d) for p in points} == target for d in coordinate.DIRECTIONS), 'Not a unit translation')
    require(not (dest-group) & (own | opp), 'Blocked action')
    t = list(s)
    t[s[2]] = tuple(sorted((own-group) | dest))
    t[2] = 1-s[2]
    t = tuple(t)
    require(t in moves(s), 'Illegal action')
    return t


def rows(path):
    return [tuple(c.strip() for c in line.strip().strip('|').split('|'))
            for line in path.read_text(encoding='utf-8').splitlines() if line.startswith('|')]


def check(proof, compare):
    # Only definition rows are consumed from the old F document.
    claims = {}
    for r in rows(ROOT/'proofs/SPLIT_TACTICS.md'):
        if len(r) == 4 and re.fullmatch(r'F\d\d', r[0]) and '/' in r[1]:
            require(r[0] not in claims, 'Duplicate F definition')
            claims[r[0]] = (parse(r[1]), r[2], int(r[3]))
    require(set(claims) == {f'F{i:02}' for i in range(1, 71)}, 'F definition IDs differ')
    require(all(v in ('W', 'L') and 1 <= k <= 4 for _, v, k in claims.values()), 'Bad F claim')
    b_values = {}
    for r in rows(ROOT/'proofs/PROOFS.md'):
        if len(r) == 3 and re.fullmatch('[a-j]{3}', r[0]) and re.fullmatch('[WDL, ]+', r[2]):
            opponents, values = r[1].split(', '), r[2].split(', ')
            require(len(opponents) == len(values), 'B row mismatch')
            for opponent, value in zip(opponents, values):
                for s in orbit(parse(r[0]+'/'+opponent)):
                    require(s not in b_values or b_values[s] == value, 'Conflicting B orbit')
                    b_values[s] = value
    require(len(b_values) == 120 and Counter(b_values.values())['L'] == 8, 'B boundary differs')
    threats, wins, losses = {}, {}, {}
    for r in rows(proof):
        name = r[0]
        if name == 'ID' or re.fullmatch(':?-+:?', name):
            continue
        if re.fullmatch(r'T\d\d', name):
            require(len(r) == 5 and name not in threats, 'Bad/duplicate threat row')
            threats[name] = r[1:]
        elif re.fullmatch(r'WF\d\d', name):
            require(len(r) == 4 and name not in wins and name[1:] == r[1], 'Bad/duplicate winning row')
            wins[name] = r[1:]
        elif re.fullmatch(r'LF\d\d', name):
            require(len(r) == 3 and name not in losses and name[1:] == r[1], 'Bad/duplicate losing row')
            pairs = [x.split(':') for x in r[2].split('; ')]
            require(all(len(x) == 2 for x in pairs), 'Bad surviving-action syntax')
            actions = dict(pairs)
            require(len(actions) == len(pairs), 'Duplicate surviving action')
            losses[name] = (r[1], actions)
        else:
            raise ValueError('Unknown proof-table ID: '+name)
    require(set(threats) == {f'T{i:02}' for i in range(1, 8)}, 'Threat IDs differ')
    require(set(wins) == {f'WF{i:02}' for i in [37,38,*range(49,60),*range(61,68),70]}, 'Winning IDs differ')
    require(set(losses) == {f'LF{i:02}' for i in [*range(39,49),60,68,69]}, 'Losing IDs differ')
    proven = {}
    def establish(name, value):
        require(name not in proven and claims[name][1] == value, 'Duplicate proof or false F claim: '+name)
        proven[name] = value
    def reference(t, ref, source, value):
        m = re.fullmatch(r'(F\d\d)\[([ILHR]C?)\]', ref)
        require(m is not None and m[1] in proven, 'Undefined or not-yet-proved reference: '+ref)
        require(proven[m[1]] == value, 'Wrong referenced value: '+ref)
        require(claims[m[1]][2] < claims[source][2], 'Nondecreasing F stage')
        require(transform(t, m[2]) == claims[m[1]][0], 'Wrong symmetry/destination: '+ref)

    # SC-1: check the geometric safety equivalence for every central push in S.
    states = [(a,b,k) for a in combinations(range(10),3)
              for b in combinations(sorted(set(range(10))-set(a)),3)
              if kind((a,b,0)) == 'S' for k in (0,1)]
    require(len(states) == 1680, 'Wrong S domain')
    push_edges = 0
    for s in states:
        require(bool(moves(s)), 'Unexpected S immobilization')
        for t in moves(s):
            if terminal(t) or kind(t) != 'A':
                continue
            require(CENTER <= set(t[s[2]]), 'Push did not secure center')
            x = set(t[s[2]])-CENTER
            outer_attack = any(x == set(cells(v)) and set(cells(p)) <= set(t[1-s[2]])
                               for p,v in PAIRS[:4])
            require(immediate(t) == outer_attack, 'Central-push safety criterion failed')
            push_edges += 1
    for i in range(17,37):
        name = f'F{i:02}'; s = claims[name][0]
        require(any(not terminal(t) and kind(t) == 'A' and not immediate(t) for t in moves(s)), 'No safe central push: '+name)
        establish(name, 'W')

    # SC-2: all nine parameter choices, using theorem 7, not B value lookup.
    trap_states = set(); trap_edges = 0
    for pair in combinations('bcghij',2):
        if not set(pair) & set('bh'):
            continue
        s = parse('adf/'+''.join(sorted('e'+''.join(pair))))
        require(not immediate(s), 'Trap has a winning ejection')
        for t in moves(s):
            require(not terminal(t), 'Unexpected terminal trap move')
            if not immediate(t):
                require(kind(t) == 'B' and not immediate(flip(t)), 'Trap escaped theorem 7')
            trap_edges += 1
        trap_states.add(s)
    require(trap_states == {claims[f'F{i:02}'][0] for i in range(3,12)}, 'Trap family differs')
    for i in range(3,12):
        establish(f'F{i:02}', 'L')

    # SC-3: check threat zones and the precise occupancy claims in the prose.
    threat_edges = 0
    expected_modes = ['OVERLAP','ESCAPE','BLOCKED_TRIPLE',*(['SEPARATE']*4)]
    for index, (key, r) in enumerate(sorted(threats.items())):
        name, zone, victims, mode = r
        require(name == ['F01','F02','F12','F13','F14','F15','F16'][index], 'Threat F mapping differs')
        require(mode == expected_modes[index], 'Unknown/wrong threat mechanism')
        s = claims[name][0]
        require(set(cells(zone)) == threatened(s[1]), 'Wrong threat zone')
        require(set(cells(victims)) == set(s[0]) & set(cells(zone)), 'Wrong initial victims')
        require(not immediate(s), 'Threat row has own ejection')
        for t in moves(s):
            require(not terminal(t) and immediate(t), 'Threat can be escaped')
            if mode != 'ESCAPE':
                require(t[1] == s[1] and set(t[0]) & set(cells(victims)), 'Threat-occupancy claim failed')
            elif 0 not in t[0]:
                require(t == quiet(s,'ae→ei') and set(cells('cf')) <= set(t[1]) and 8 in t[0], 'Wrong exceptional escape')
            else:
                require(set(cells('bc')) <= set(t[1]), 'Persistent bc attack lost')
            threat_edges += 1
        establish(name, 'L')

    discarded = Counter(); remaining_count = 0
    for stage in range(1,5):
        for key, (name, action, ref) in sorted(wins.items()):
            if claims[name][2] != stage:
                continue
            t = quiet(claims[name][0], action)
            if ref == 'B:L':
                require(kind(t) == 'B' and b_values.get(t) == 'L', 'Not an established B:L boundary')
            else:
                reference(t, ref, name, 'L')
            establish(name, 'W')
        for key, (name, actions) in sorted(losses.items()):
            if claims[name][2] != stage:
                continue
            s = claims[name][0]
            require(not immediate(s), 'L claim has immediate win')
            residual = set()
            for t in moves(s):
                if immediate(t):
                    discarded['opponent_immediate'] += 1
                elif kind(t) == 'B' and not immediate(flip(t)):
                    discarded['B_theorem_7'] += 1
                elif t == parse('abh/cde;G'):
                    u = quiet(t,'c→f')
                    require(kind(u) == 'A' and not immediate(u), 'Unsafe exceptional B recovery')
                    discarded['B_victim_enters_center'] += 1
                else:
                    require(kind(t) == 'S', 'Unaccounted non-S exit')
                    residual.add(t)
            claimed = set()
            for action, ref in actions.items():
                t = quiet(s,action)
                require(t not in claimed, 'Duplicate surviving destination')
                reference(t,ref,name,'W')
                claimed.add(t)
            require(claimed == residual, 'Surviving action set differs: '+name)
            remaining_count += len(claimed)
            establish(name,'L')
    require(set(proven) == set(claims) and remaining_count == 24, 'Incomplete F proof')
    counterexample = parse('ace/dfh;B')
    exits = {t for t in moves(counterexample) if not terminal(t) and kind(t) != 'S'}
    require(not immediate(counterexample) and proven['F49'] == 'W', 'Invalid one-step counterexample')
    require(exits == {quiet(counterexample,a) for a in ('e→b','e→i')}, 'Counterexample exits differ')
    require(all(kind(t) == 'B' and not immediate(flip(t)) for t in exits), 'Counterexample has nonlosing exit')
    expanded = {}
    for name, value in proven.items():
        for s in orbit(claims[name][0]):
            require(s not in expanded or expanded[s] == value, 'Contradictory proved orbits')
            expanded[s] = value

    # Deliberately last: do not use tablebase values as proof premises.
    comparisons = 0
    if compare:
        with (ROOT/'results/tablebase.tsv').open(encoding='utf-8',newline='') as stream:
            for r in csv.DictReader(stream,delimiter='\t'):
                if r['terminal'] != '0':
                    continue
                s = cells(r['black']), cells(r['gray']), int(r['turn'])
                if s in expanded:
                    require(all(r[k] == expanded[s] for k in ('pass_value','loss_value','draw_value')), 'Stored result differs: '+show(s))
                    comparisons += 1
        require(comparisons == len(expanded), 'Incomplete tablebase comparison')
    sources = {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in INPUTS}
    sources[str(proof)] = hashlib.sha256(proof.read_bytes()).hexdigest()
    sources[str(Path(__file__).resolve())] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    if compare:
        sources['results/tablebase.tsv'] = hashlib.sha256((ROOT/'results/tablebase.tsv').read_bytes()).hexdigest()
    return {'status':'PASS','python':sys.version,'platform':platform.platform(),
            'optimization':sys.flags.optimize,'claims_proved':len(proven),
            'claim_values':dict(Counter(proven.values())), 'symmetric_states':len(expanded),
            'symmetric_values':dict(Counter(expanded.values())),
            'S_states_for_push_lemma':len(states),'central_push_edges':push_edges,
            'trap_parameter_cases':len(trap_states),'trap_move_edges':trap_edges,
            'threat_types':len(threats),'threat_move_edges':threat_edges,
            'upper_loss_types':len(losses),'surviving_responses':remaining_count,
            'discarded_responses':dict(discarded),'explicit_winning_choices':len(wins),
            'B_loss_boundary_choices':2,'move_engine_states_compared':moves.cache_info().currsize,
            'tablebase_comparison':'PASS' if compare else 'NOT_RUN',
            'one_step_counterexample':{'state':show(counterexample),'value':'W',
                                      'all_boundary_exits':sorted(show(t) for t in exits),
                                      'exit_values_for_next_player':['W','W'],'winning_S_move':'c→b'},
            'compared_states':comparisons,'old_F_move_rows_used_as_premises':False,
            'natural_language_formalization':'NOT_RUN','input_sha256':sources}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof',type=Path,default=ROOT/'proofs/SPLIT_TACTICS_COMPRESSED.md')
    parser.add_argument('--no-tablebase-comparison',action='store_true')
    parser.add_argument('--output',type=Path,required=True)
    args = parser.parse_args()
    proof = args.proof.resolve()
    output = guard_output_file(args.output,inputs=[ROOT/'proofs',ROOT/'results',ROOT/'verification',
                                                 proof,*(ROOT/p for p in INPUTS)])
    report = check(proof,not args.no_tablebase_comparison)
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(f"PASS: {report['claims_proved']} F claims, {report['surviving_responses']} surviving replies")


if __name__ == '__main__':
    main()
