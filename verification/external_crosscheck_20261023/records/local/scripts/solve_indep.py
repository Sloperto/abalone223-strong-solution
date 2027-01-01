"""Independent from-scratch solver for 2x2x3 Abalone (10 cells, 3 v 3).

Rules: groups of 1..3 own marbles in a straight contiguous line, 6 directions.
Inline: front cell empty, or push of k opponent marbles with k < group size,
the cell after the opponent run empty or off-board (ejection). Broadside: all
target cells empty. Own marbles never leave the board. Single marble cannot
push. First ejection wins. No legal move -> compulsory pass (counts as a ply).
Infinite play is a draw. No repetition history.
"""
import itertools, json, sys
from collections import deque

CELLS = "abcdefghij"
COORD = {'a': (0, 0), 'b': (1, 0), 'c': (2, 0), 'd': (-1, 1), 'e': (0, 1),
         'f': (1, 1), 'g': (2, 1), 'h': (-1, 2), 'i': (0, 2), 'j': (1, 2)}
AT = {v: k for k, v in COORD.items()}
DIRS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def nb(c, d):
    x, y = COORD[c]
    return AT.get((x + d[0], y + d[1]))


def groups():
    gs = set()
    for c in CELLS:
        gs.add(((c,), None))
        for d in DIRS[:3]:
            c2 = nb(c, d)
            if c2:
                gs.add(((c, c2), d))
                c3 = nb(c2, d)
                if c3:
                    gs.add(((c, c2, c3), d))
    return gs


GROUPS = groups()


def moves(own, opp):
    """Return list of (own', opp', ejected) for side-to-move own."""
    out = set()
    for cells, axis in GROUPS:
        if not all(c in own for c in cells):
            continue
        for d in DIRS:
            dest = [nb(c, d) for c in cells]
            if any(x is None for x in dest):
                continue
            inline = axis is not None and (d == axis or d == (-axis[0], -axis[1]))
            if len(cells) == 1:
                inline = True
            new_own = (own - set(cells)) | set(dest)
            if inline:
                # front cell = the dest cell not in cells
                front = [x for x in dest if x not in cells]
                assert len(front) == 1
                f = front[0]
                if f in own:
                    continue
                if f not in opp:
                    out.add((frozenset(new_own), opp, False))
                    continue
                if len(cells) == 1:
                    continue
                run = []
                cur = f
                while cur is not None and cur in opp:
                    run.append(cur)
                    cur = nb(cur, d)
                if len(run) >= len(cells):
                    continue
                if cur is not None and cur in own:
                    continue
                shifted = [nb(x, d) for x in run]
                new_opp = (opp - set(run)) | {x for x in shifted if x is not None}
                out.add((frozenset(new_own), frozenset(new_opp), cur is None))
            else:
                if any(x in own or x in opp for x in dest):
                    continue
                out.add((frozenset(new_own), opp, False))
    return out


def main():
    states = []
    for b in itertools.combinations(CELLS, 3):
        rest = [c for c in CELLS if c not in b]
        for g in itertools.combinations(rest, 3):
            for t in (0, 1):  # 0 black to move
                states.append((frozenset(b), frozenset(g), t))
    idx = {s: i for i, s in enumerate(states)}
    n = len(states)
    succ = [[] for _ in range(n)]
    win1 = [False] * n
    npass = 0
    for i, (b, g, t) in enumerate(states):
        own, opp = (b, g) if t == 0 else (g, b)
        ms = moves(own, opp)
        if not ms:
            npass += 1
            succ[i].append(idx[(b, g, 1 - t)])
            continue
        for o2, p2, ej in ms:
            if ej:
                win1[i] = True
            else:
                nb_, ng = (o2, p2) if t == 0 else (p2, o2)
                succ[i].append(idx[(nb_, ng, 1 - t)])
    # retrograde: value from side to move. dist for W/L.
    pred = [[] for _ in range(n)]
    for i in range(n):
        for j in set(succ[i]):
            pred[j].append(i)
    val = [None] * n
    dist = [None] * n
    cnt = [len(set(s)) for s in succ]
    q = deque()
    for i in range(n):
        if win1[i]:
            val[i] = 'W'; dist[i] = 1; q.append(i)
    # BFS by distance layers ensures correct DTM (min for W, max for L)
    while q:
        j = q.popleft()
        for i in pred[j]:
            if val[i] is not None:
                continue
            if val[j] == 'L':
                val[i] = 'W'; dist[i] = dist[j] + 1; q.append(i)
            else:
                cnt[i] -= 1
                if cnt[i] == 0:
                    val[i] = 'L'; dist[i] = dist[j] + 1; q.append(i)
    for i in range(n):
        if val[i] is None:
            val[i] = 'D'
    from collections import Counter
    c = Counter(val)
    maxd = max(d for d in dist if d is not None)
    nmax = sum(1 for d in dist if d == maxd)
    start_b = frozenset('cgj'); start_g = frozenset('adh')
    res = {
        'states': n, 'counts': dict(c), 'pass_states': npass, 'max_dist': maxd, 'n_max': nmax,
        'dist_hist': {f'{k[0]}{k[1]}': v for k, v in sorted(Counter((val[i], dist[i]) for i in range(n) if dist[i]).items())},
        'start_black': val[idx[(start_b, start_g, 0)]], 'start_gray': val[idx[(start_b, start_g, 1)]],
        'max_states': sorted(''.join(sorted(states[i][0])) + '/' + ''.join(sorted(states[i][1])) + '/' + 'BG'[states[i][2]] for i in range(n) if dist[i] == maxd),
    }
    table = {''.join(sorted(b)) + '/' + ''.join(sorted(g)) + '/' + 'BG'[t]: [val[i], dist[i]] for i, (b, g, t) in enumerate(states)}
    json.dump({'summary': res, 'table': table}, open(sys.argv[1], 'w'), indent=0)
    print(json.dumps({k: v for k, v in res.items() if k != 'max_states'}, default=str, indent=1))
    print(res['max_states'])


if __name__ == '__main__':
    main()
