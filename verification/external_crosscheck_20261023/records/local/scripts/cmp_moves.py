"""Compare Lean `Rules.successors` (dumped) with the independent Python generator."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from solve_indep import moves, CELLS

def key(b, g, t):
    return ''.join(sorted(b)) + '/' + ''.join(sorted(g)) + '/' + 'BG'[t]

lean = {}
dups = 0
for line in open(sys.argv[1], encoding='utf-8'):
    line = line.rstrip('\n')
    if '\t' not in line:
        continue
    k, rest = line.split('\t')
    lst = rest.split(',') if rest else []
    if len(lst) != len(set(lst)):
        dups += 1
    lean[k] = lst
print('lean states', len(lean), 'states with duplicate successors', dups)
bad = 0; total_moves = 0
for b in itertools.combinations(CELLS, 3):
    rest = [c for c in CELLS if c not in b]
    for g in itertools.combinations(rest, 3):
        for t in (0, 1):
            b_, g_ = frozenset(b), frozenset(g)
            own, opp = (b_, g_) if t == 0 else (g_, b_)
            mine = set()
            for o2, p2, _ in moves(own, opp):
                nb, ng = (o2, p2) if t == 0 else (p2, o2)
                mine.add(key(nb, ng, 1 - t))
            if not mine:
                mine.add(key(b_, g_, 1 - t))  # compulsory pass
            k = key(b_, g_, t)
            total_moves += len(mine)
            if set(lean.get(k, ['MISSING'])) != mine:
                bad += 1
                if bad < 10:
                    print('DIFF', k, sorted(set(lean.get(k, [])) ^ mine))
print('compared', 8400, 'transitions', total_moves, 'mismatching states', bad)
