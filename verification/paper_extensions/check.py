"""Seven 2x2x3 results for the revised manuscript, recomputed from the rules.

The move generator below is written from the board coordinates and the rules of the manuscript (section 2.1).
It does not import solve.py or verify.py. Stage 0 compares the regenerated graph and the three solutions with
results/full_graph.json.gz and results/certificate.json.gz; the seven items then use only the regenerated data.

Items: 1 the largest finite distance of the static game with one saturated state; 2 an upper bound for the
largest finite distance after any legal accumulated history; 3 the cycle witness witness_mk51.json (distance 51
for every k >= 2); 4 the game in which Black may not hold e and f; 5 strongly connected components of the state
graph and of the draw subgraph; 6 the states reached from the start by draw-preserving moves; 7 the misere game.

Every check is an explicit `require`; no check is an `assert`, so -O and -OO run the same checks.
"""
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json
import platform
import re
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from extensions.v3.code.io_utils import guard_output_directory, load_json

CELLS = 'abcdefghij'
COORD = ((0, 0), (1, 0), (2, 0), (-1, 1), (0, 1), (1, 1), (2, 1), (-1, 2), (0, 2), (1, 2))
DIRS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
AT = {c: i for i, c in enumerate(COORD)}
STEP = [[AT.get((q + dq, r + dr)) for dq, dr in DIRS] for q, r in COORD]
POLICIES = 'PLD'
STORED_POLICY = dict(P='pass', L='loss', D='draw')
INPUTS = ('verification/paper_extensions/check.py', 'verification/paper_extensions/witness_mk51.json',
          'extensions/v3/code/io_utils.py', 'results/full_graph.json.gz', 'results/certificate.json.gz')
PROTECTED = ('formal', 'proofs', 'proofs_v2', 'docs', 'verification', 'extensions', 'results', 'history', 'paper',
             'output', 'tools', 'audit')
START = 'cgj/adh;B'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def expect(label, got, want):
    require(got == want, label + ': computed ' + repr(got) + ', expected ' + repr(want))


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def mask(cells):
    return sum(1 << c for c in cells)


def cells_of(m):
    return frozenset(i for i in range(10) if m >> i & 1)


# ---------------------------------------------------------------------------------------------------------
# rules


def legal_moves(own, other):
    """Every legal geometric move of the side `own`; `own` and `other` are frozensets of cell numbers.

    Returns {(new own, new other): ejection}. Different descriptions of one result are one move."""
    out = {}

    def add(new_own, new_other, eject):
        key = (frozenset(new_own), frozenset(new_other))
        require(out.get(key, eject) == eject, 'One result both with and without an ejection')
        out[key] = eject

    for d in range(6):
        for tail in own:
            # Inline: the group is the run of own marbles from `tail` forward in direction d.
            n, front = 1, tail
            while True:
                head = STEP[front][d]
                if head is None:
                    break                                   # an own marble would leave the board
                if head in own:
                    n, front = n + 1, head
                    if n > 3:
                        break
                    continue
                if head not in other:
                    add(own - {tail} | {head}, other, False)
                    break
                line, beyond = 1, STEP[head][d]             # the opposing line in front of the group
                while beyond is not None and beyond in other:
                    line, beyond = line + 1, STEP[beyond][d]
                if line < n and (beyond is None or beyond not in own):
                    add(own - {tail} | {head}, (other - {head}) | (set() if beyond is None else {beyond}),
                        beyond is None)
                break
    for axis in range(3):
        for first in own:
            # Broadside: two or three own marbles in a line move sideways into empty cells.
            group = [first]
            while len(group) < 3:
                nxt = STEP[group[-1]][axis]
                if nxt is None or nxt not in own:
                    break
                group.append(nxt)
                for d in range(6):
                    if d % 3 == axis:
                        continue
                    dest = [STEP[c][d] for c in group]
                    if all(x is not None and x not in own and x not in other for x in dest):
                        add(own - set(group) | set(dest), other, False)
    return out


class Graph:
    """The state graph. A state is (black mask, gray mask, turn); turn 0 is Black. The 8,400 active states
    come first in sorted order, then the states after a first ejection (turn: the side that lost the marble).
    `succ` holds geometric moves only, as sorted lists of state numbers."""

    def __init__(self):
        active = []
        for b in combinations(range(10), 3):
            rest = [c for c in range(10) if c not in b]
            for g in combinations(rest, 3):
                for t in (0, 1):
                    active.append((mask(b), mask(g), t))
        active.sort()
        rows, terminals = [], set()
        for b, g, t in active:
            own, other = (cells_of(b), cells_of(g)) if t == 0 else (cells_of(g), cells_of(b))
            row = set()
            for (new_own, new_other), eject in legal_moves(own, other).items():
                require(len(new_own) == 3 and len(new_other) == (2 if eject else 3) and not new_own & new_other,
                        'A move changed the marbles wrongly')
                child = (mask(new_own), mask(new_other), 1 - t) if t == 0 else (mask(new_other), mask(new_own), 1 - t)
                row.add(child)
                if eject:
                    terminals.add(child)
            rows.append(row)
        self.active = len(active)
        self.states = active + sorted(terminals)
        self.index = {s: i for i, s in enumerate(self.states)}
        self.n = len(self.states)
        self.succ = [sorted(self.index[c] for c in row) for row in rows] + [[] for _ in terminals]
        self.immobile = [i for i in range(self.active) if not self.succ[i]]
        self.turn = [s[2] for s in self.states]

    def name(self, i):
        b, g, t = self.states[i]
        return ''.join(CELLS[c] for c in sorted(cells_of(b))) + '/' + \
            ''.join(CELLS[c] for c in sorted(cells_of(g))) + ';' + 'BG'[t]

    def state(self, text):
        """The number of an active state written as in the manuscript, e.g. cgj/adh;B."""
        require(type(text) is str and re.fullmatch(r'[a-j]{3}/[a-j]{3};[BG]', text) is not None,
                'Not a state name: ' + repr(text))
        b, g, t = text[0:3], text[4:7], text[8]
        require(len(set(b + g)) == 6 and ''.join(sorted(b)) == b and ''.join(sorted(g)) == g,
                'Not a canonical state name: ' + text)
        return self.index[(mask(CELLS.index(c) for c in b), mask(CELLS.index(c) for c in g), 'BG'.index(t))]

    def flip(self, i):
        b, g, t = self.states[i]
        return self.index[(b, g, 1 - t)]

    def game(self, policy):
        """(succ, seeds) under an immobility convention. seeds: terminal -> 'L' or 'W' with rank 0, from the
        view of the side to move. A state without successors and without a seed is a terminal draw."""
        require(policy in POLICIES, 'Unknown policy')
        succ = [list(r) for r in self.succ]
        seeds = {i: 'L' for i in range(self.active, self.n)}
        if policy == 'P':
            for i in self.immobile:
                succ[i] = [self.flip(i)]
        elif policy == 'L':
            for i in self.immobile:
                seeds[i] = 'L'
        return succ, seeds


# ---------------------------------------------------------------------------------------------------------
# solving and certifying


def predecessors(succ):
    pred = [[] for _ in succ]
    for i, row in enumerate(succ):
        for j in row:
            pred[j].append(i)
    return pred


def solve(succ, seeds, blocked=frozenset(), pred=None):
    """Retrograde analysis by layers of rank. A move into a blocked state that is not a terminal is a terminal
    draw; the blocked state itself keeps its moves and gets a value (manuscript, Theorem 8.2: an entering
    edge becomes a draw, original terminals come first). Returns (value, rank, largest rank)."""
    if pred is None:
        pred = predecessors(succ)
    n = len(succ)
    value, rank = [None] * n, [None] * n
    remaining = [len(r) for r in succ]
    frontier = []
    for s, v in seeds.items():
        value[s], rank[s] = v, 0
        frontier.append(s)
    d = 0
    while frontier:
        nxt = []
        d += 1
        for c in frontier:
            if c in blocked and succ[c]:
                continue
            if value[c] == 'L':
                for p in pred[c]:
                    if value[p] is None:
                        value[p], rank[p] = 'W', d
                        nxt.append(p)
            else:
                for p in pred[c]:
                    if value[p] is None:
                        remaining[p] -= 1
                        if not remaining[p]:
                            value[p], rank[p] = 'L', d
                            nxt.append(p)
        frontier = nxt
    for i in range(n):
        if value[i] is None:
            value[i] = 'D'
    return value, rank, d - 1


def certify(succ, seeds, blocked, value, rank, rows=None):
    """The outcome and rank certificate (manuscript, Lemma 3.1) on the given rows, all rows by default.

    A terminal has its seed, or is a draw. A W state has an L child of smaller rank and its rank is one more
    than the least rank of its L children. An L state has moves, all to W children of smaller rank, and its
    rank is one more than their largest. A D state has no L child and has a D child. A move into a blocked
    state that is not a terminal counts as a move to a draw. Returns the number of edges read."""
    edges = 0
    for i in (range(len(succ)) if rows is None else rows):
        v, row = value[i], succ[i]
        if not row:
            if i in seeds:
                require(v == seeds[i] and rank[i] == 0, 'Terminal label')
            else:
                require(v == 'D' and rank[i] is None, 'Terminal draw')
            continue
        require(i not in seeds, 'A seed has moves')
        kids = []
        for j in row:
            edges += 1
            kids.append(('D', None) if j in blocked and succ[j] else (value[j], rank[j]))
        losses = [r for w, r in kids if w == 'L']
        if v == 'W':
            require(bool(losses) and type(rank[i]) is int and rank[i] == 1 + min(losses), 'W equation')
        elif v == 'L':
            require(type(rank[i]) is int and all(w == 'W' and r < rank[i] for w, r in kids) and
                    rank[i] == 1 + max(r for _, r in kids), 'L equation')
        else:
            require(v == 'D' and rank[i] is None and not losses and any(w == 'D' for w, _ in kids), 'D equation')
    return edges


def components(nodes, adj):
    """Strongly connected components (Tarjan, without recursion). A component comes after every component
    it reaches."""
    index, low, on, stack, comps, counter = {}, {}, set(), [], [], 0
    for root in nodes:
        if root in index:
            continue
        index[root] = low[root] = counter
        counter += 1
        stack.append(root)
        on.add(root)
        work = [(root, iter(adj[root]))]
        while work:
            v, it = work[-1]
            pushed = False
            for w in it:
                if w not in index:
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append(w)
                    on.add(w)
                    work.append((w, iter(adj[w])))
                    pushed = True
                    break
                if w in on and index[w] < low[v]:
                    low[v] = index[w]
            if pushed:
                continue
            work.pop()
            if work and low[v] < low[work[-1][0]]:
                low[work[-1][0]] = low[v]
            if low[v] == index[v]:
                comp = []
                while True:
                    w = stack.pop()
                    on.discard(w)
                    comp.append(w)
                    if w == v:
                        break
                comps.append(sorted(comp))
    return comps


def distances(adj, start):
    dist, queue = {start: 0}, deque([start])
    while queue:
        x = queue.popleft()
        for y in adj[x]:
            if y not in dist:
                dist[y] = dist[x] + 1
                queue.append(y)
    return dist


# ---------------------------------------------------------------------------------------------------------
# symmetries


def board_symmetries():
    """The lattice isometries that map the ten cells onto themselves, as permutations of cell numbers."""
    found = set()
    for mirror in (False, True):
        for turns in range(6):
            image = []
            for q, r in COORD:
                if mirror:
                    q, r = r, q
                for _ in range(turns):
                    q, r = -r, q + r
                image.append((q, r))
            for anchor in COORD:
                dq, dr = anchor[0] - image[0][0], anchor[1] - image[0][1]
                moved = [(q + dq, r + dr) for q, r in image]
                if set(moved) == set(COORD):
                    found.add(tuple(AT[c] for c in moved))
    return sorted(found)


def symmetry_group(G):
    """The board symmetries with and without the colour swap, as permutations of state numbers. Each one is
    checked to be an automorphism of the regenerated move relation."""
    perms = board_symmetries()
    group = []
    for swap in (False, True):
        for p in perms:
            image = []
            for b, g, t in G.states:
                b2, g2 = mask(p[c] for c in cells_of(b)), mask(p[c] for c in cells_of(g))
                key = (g2, b2, 1 - t) if swap else (b2, g2, t)
                require(key in G.index, 'A symmetry leaves the state set')
                image.append(G.index[key])
            require(sorted(image) == list(range(G.n)) and all(image[i] < G.active for i in range(G.active)),
                    'A symmetry is not a bijection of the active states')
            require(all(sorted(image[j] for j in G.succ[i]) == G.succ[image[i]] for i in range(G.n)),
                    'A symmetry does not preserve the moves')
            group.append(image)
    require(len({tuple(m) for m in group}) == len(group), 'Two symmetries coincide')
    return perms, group


def constellation_orbits(G, states, perms, swap):
    """Orbits of the constellations (boards without the turn) of the given states."""
    reps = set()
    for i in states:
        b, g, _ = G.states[i]
        images = [(mask(p[c] for c in cells_of(b)), mask(p[c] for c in cells_of(g))) for p in perms]
        if swap:
            images += [(y, x) for x, y in images]
        reps.add(min(images))
    return len(reps)


# ---------------------------------------------------------------------------------------------------------
# stage 0: the regenerated graph against the stored results


def stage0(G):
    expect('active states', G.active, 8400)
    expect('states after an ejection', G.n - G.active, 2448)
    internal = sum(1 for row in G.succ for j in row if j < G.active)
    ejections = sum(1 for row in G.succ for j in row if j >= G.active)
    expect('edges between active states', internal, 52736)
    expect('ejection edges', ejections, 3000)
    immobile = sorted(G.name(i) for i in G.immobile)
    expect('immobile states', immobile, ['adh/bei;B', 'bei/adh;G', 'bfi/cgj;G', 'cgj/bfi;B'])
    stored = load_json(ROOT / 'results/full_graph.json.gz')
    expect('stored graph format', stored['format'], 'abalone-full-graph-v1')
    expect('stored coordinates', [tuple(c) for c in stored['coordinates']], list(COORD))
    expect('stored labels', stored['labels'], CELLS)
    expect('stored active count', stored['active_count'], G.active)
    require([tuple(s) for s in stored['states']] == G.states, 'The stored states differ from the regenerated ones')
    require(stored['successors'] == G.succ, 'The stored successors differ from the regenerated ones')
    require(stored['pass_successors'] == {str(i): [G.flip(i)] for i in G.immobile},
            'The stored pass edges differ from the regenerated ones')
    require(len(stored['actions']) == G.n and all(
        sorted(map(int, row)) == G.succ[i] and all(a['ejection'] == (int(j) >= G.active) for j, a in row.items())
        for i, row in enumerate(stored['actions'])), 'The stored actions differ from the regenerated moves')
    certificate = load_json(ROOT / 'results/certificate.json.gz')
    expect('stored certificate format', certificate['format'], 'abalone-wdl-certificate-v1')
    base, counts, edges = {}, {}, {}
    for policy in POLICIES:
        succ, seeds = G.game(policy)
        value, rank, top = solve(succ, seeds)
        edges[policy] = certify(succ, seeds, frozenset(), value, rank)
        stored_solution = certificate['policies'][STORED_POLICY[policy]]
        require(stored_solution['value'] == value and stored_solution['dtm'] == rank,
                'The stored certificate differs from the regenerated solution under ' + policy)
        expect('largest distance under ' + policy, top, 12)
        counts[policy] = dict(sorted(Counter(value[:G.active]).items()))
        base[policy] = (succ, seeds, value, rank, predecessors(succ))
    expect('values', counts, dict(P=dict(D=1820, L=1700, W=4880), L=dict(D=1820, L=1700, W=4880),
                                  D=dict(D=1824, L=1696, W=4880)))
    perms, group = symmetry_group(G)
    expect('board symmetries', len(perms), 4)
    orbits8 = len({min(m[i] for m in group) for i in range(G.active)})
    orbits4 = len({min(m[i] for m in group[:4]) for i in range(G.active)})
    expect('state orbits', (orbits4, orbits8), (2160, 1080))
    for policy in POLICIES:
        value, rank = base[policy][2], base[policy][3]
        require(all(value[m[i]] == value[i] and rank[m[i]] == rank[i] for m in group for i in range(G.n)),
                'A symmetry changes a value or a distance')
    summary = dict(active_states=G.active, states_after_ejection=G.n - G.active, edges_between_active=internal,
                   ejection_edges=ejections, geometric_edges=internal + ejections, pass_edges=len(G.immobile),
                   immobile=immobile, values=counts, largest_distance=12, certificate_edges_read=edges,
                   stored_graph_equal=True, stored_certificate_equal=True, board_symmetries=[list(p) for p in perms],
                   state_orbits_board=orbits4, state_orbits_board_and_colour=orbits8,
                   symmetries_are_automorphisms=True, symmetries_keep_values_and_distances=True)
    return base, perms, group, summary


# ---------------------------------------------------------------------------------------------------------
# item 1: one saturated state


def item1(G, base, group):
    """For every single state A, the largest finite distance of the static game G_{A} under P, L and D.

    Each solution is certified: the unblocked solution was certified on every row in stage 0, and a row whose
    own label, children's labels and children's blocked status are all unchanged has the same equation, so only
    the other rows are checked again."""
    out, per_policy = {}, {}
    for policy in POLICIES:
        succ, seeds, value0, rank0, pred = base[policy]
        tops, changed_games, rows_checked = [], 0, 0
        for a in range(G.active):
            blocked = frozenset([a])
            value, rank, top = solve(succ, seeds, blocked, pred)
            rows = set(pred[a])
            if value != value0 or rank != rank0:
                changed_games += 1
                for i in range(G.n):
                    if value[i] != value0[i] or rank[i] != rank0[i]:
                        rows.add(i)
                        rows.update(pred[i])
            certify(succ, seeds, blocked, value, rank, sorted(rows))
            rows_checked += len(rows)
            tops.append(top)
        distribution = dict(sorted(Counter(tops).items()))
        expect('item 1 distribution under ' + policy, distribution, {12: 8088, 13: 192, 14: 88, 15: 32})
        require(all(tops[m[a]] == tops[a] for m in group for a in range(G.active)),
                'Item 1: the maximum is not constant on a symmetry orbit')
        above = Counter((value0[a], tops[a]) for a in range(G.active) if tops[a] > 12)
        expect('item 1 saturated states that raise the maximum, by original value, under ' + policy,
               sorted((v, t, c) for (v, t), c in above.items()),
               [('L', 13, 48), ('L', 14, 16), ('L', 15, 8), ('W', 13, 144), ('W', 14, 72), ('W', 15, 24)])
        # the example of the manuscript, section 8.1
        a = G.state('efg/cij;G')
        value, rank, top = solve(succ, seeds, frozenset([a]), pred)
        changed = {G.name(i): [value0[i], rank0[i], value[i], rank[i]] for i in range(G.n)
                   if value[i] != value0[i] or rank[i] != rank0[i]}
        expect('item 1 example of the manuscript under ' + policy, (top, changed),
               (15, {'bgh/cej;B': ['W', 11, 'W', 15], 'fgh/cej;G': ['L', 10, 'L', 14],
                     'fgh/cij;B': ['W', 9, 'W', 13]}))
        per_policy[policy] = tops
        out[policy] = dict(saturated_states_tried=G.active, largest_distance_distribution=distribution,
                           largest=max(tops), games_that_differ_from_the_original=changed_games,
                           rows_certified_again=rows_checked,
                           states_with_fifteen=sorted(G.name(a) for a in range(G.active) if tops[a] == 15),
                           manuscript_example=dict(saturated='efg/cij;G', largest=top, changes=changed))
    out['same_maximum_for_every_state_under_P_L_D'] = per_policy['P'] == per_policy['L'] == per_policy['D']
    out['orbit_representatives'] = len({min(m[a] for m in group) for a in range(G.active)})
    return out


# ---------------------------------------------------------------------------------------------------------
# item 2: an upper bound for every accumulated history


def path_bound(G, succ, value, rank, winner):
    """An upper bound for the finite distance of any static game G_F in which `winner` wins.

    Blocking only adds draws, so a state that is W (L) in G_F is W (L) in the original game, with a distance
    at least the original one. The winner's distance-decreasing line in G_F therefore is a simple path in the
    graph H on the original W states with the winner to move and the original L states with the loser to move.
    A state of original distance 1 has distance 1 in every G_F (its ejection, or under L its move to an
    immobile state, is an original terminal), so the line ends there: such a state is a sink of H. Under L the
    immobile states are terminals and are left out. A line with v vertices takes v plies. The bound is the
    largest number of vertices of a path in H that ends at a sink, taken over the condensation of H: inside a
    component a path alternates colours, so it has at most 2*min(b, g) vertices if it enters and leaves in
    different colours and 2*min(own - 1, other) + 1 if in the same colour."""
    won = [i for i in range(G.active) if G.turn[i] == winner and value[i] == 'W']
    lost = [i for i in range(G.active) if G.turn[i] != winner and value[i] == 'L']
    lost0 = [i for i in lost if rank[i] == 0]
    lost2 = [i for i in lost if rank[i] == 2]
    other_children = sum(1 for i in lost2 for j in succ[i] if not (value[j] == 'W' and rank[j] == 1))
    require(other_children == 0, 'An L state of distance 2 has a child that is not W of distance 1')
    nodes = set(won) | {i for i in lost if rank[i] > 0}
    adj = {}
    for i in nodes:
        if G.turn[i] == winner:
            adj[i] = [] if rank[i] == 1 else [j for j in succ[i] if j in nodes]
            require(rank[i] == 1 or bool(adj[i]), 'A W state has no L child')
        else:
            require(all(j in nodes for j in succ[i]) and bool(succ[i]), 'An L state has a child outside W')
            adj[i] = list(succ[i])
    comps = components(sorted(nodes), adj)
    of = {v: k for k, c in enumerate(comps) for v in c}
    NONE = -10 ** 9
    best, plain = {}, {}
    for k, comp in enumerate(comps):
        own = [sum(1 for v in comp if G.turn[v] == winner), sum(1 for v in comp if G.turn[v] != winner)]
        leaving = [set(), set()]                    # index 0: from a state of the winner, 1: of the loser
        for v in comp:
            for w in adj[v]:
                if of[w] != k:
                    leaving[0 if G.turn[v] == winner else 1].add(of[w])
        sink = len(comp) == 1 and G.turn[comp[0]] == winner and rank[comp[0]] == 1
        for enter in (0, 1):
            result = NONE
            for leave in (0, 1):
                if not own[enter] or not own[leave]:
                    continue
                if len(comp) == 1:
                    inside = 1
                elif enter == leave:
                    inside = 2 * min(own[enter] - 1, own[1 - enter]) + 1
                else:
                    inside = 2 * min(own)
                tail = 0 if sink and leave == 0 else NONE
                for y in leaving[leave]:
                    tail = max(tail, best[(y, 1 - leave)])
                result = max(result, inside + tail)
            best[(k, enter)] = result
        plain[k] = len(comp) + max([plain[y] for y in leaving[0] | leaving[1]], default=0)
    nontrivial = sorted(([len(c), sum(1 for v in c if G.turn[v] == 0), sum(1 for v in c if G.turn[v] == 1)]
                         for c in comps if len(c) > 1), reverse=True)
    return dict(W_states_winner_to_move=len(won), L_states_loser_to_move=len(lost),
                L_of_distance_0=len(lost0), L_of_distance_2=len(lost2),
                children_of_L2_that_are_not_W1=other_children,
                W_of_distance_1=sum(1 for i in won if rank[i] == 1),
                counting_bound=2 * len(lost) + 1,
                L_without_distance_0_and_2=len(lost) - len(lost0) - len(lost2),
                refined_counting_bound=2 * (len(lost) - len(lost0) - len(lost2)) + 3,
                vertices_of_H=len(nodes), components=len(comps),
                nontrivial_components_size_black_gray=nontrivial,
                bound_without_parity=max(plain.values()),
                bound_from_a_W_state=max(best[(k, 0)] for k in range(len(comps))),
                bound_from_an_L_state=max(best[(k, 1)] for k in range(len(comps))))


def item2(G, base):
    out = {}
    lost_states = dict(P=850, L=850, D=848)
    for policy in POLICIES:
        succ, seeds, value, rank, _ = base[policy]
        black = path_bound(G, succ, value, rank, 0)
        gray = path_bound(G, succ, value, rank, 1)
        mirror = dict(gray, nontrivial_components_size_black_gray=[[n, g, b] for n, b, g in
                                                                   gray['nontrivial_components_size_black_gray']])
        require(mirror == black, 'Item 2: the two colours give different numbers under ' + policy)
        expect('item 2 counts under ' + policy,
               (black['L_states_loser_to_move'], black['counting_bound'], black['L_without_distance_0_and_2'],
                black['refined_counting_bound']),
               (lost_states[policy], 2 * lost_states[policy] + 1, 566, 1135))
        expect('item 2 largest component under ' + policy, black['nontrivial_components_size_black_gray'],
               [[1040, 518, 522]])
        expect('item 2 bounds under ' + policy,
               (black['bound_from_a_W_state'], black['bound_from_an_L_state']), (1041, 1040))
        out[policy] = dict(black, the_other_colour_gives_the_same=True)
    out['upper_bound_for_every_k'] = 1041
    return out


# ---------------------------------------------------------------------------------------------------------
# item 3: the cycle witness


def check_witness(G, base, witness):
    """The witness: a simple path P from the start to the current state and a return arc R, which together
    are a simple cycle. For k >= 2 the history runs the cycle k - 2 times and then P. Its saturated set is the
    set of states of P, and the current state has the claimed distance in the static game of that set."""
    require(type(witness) is dict, 'The witness is not an object')
    expect('witness keys', sorted(witness), ['P_states', 'R_states', 'claim', 'current', 'format', 'k_checked',
                                              'original', 'policies', 'start', 'static'])
    expect('witness format', witness['format'], 'abalone223-history-cycle-witness-v1')
    expect('witness policies', witness['policies'], ['P', 'L', 'D'])
    expect('witness k', witness['k_checked'], [2, 3, 4, 5])
    for key in ('original', 'static'):
        require(type(witness[key]) is dict and sorted(witness[key]) == ['distance', 'value'] and
                witness[key]['value'] in ('W', 'L') and type(witness[key]['distance']) is int,
                'The witness field ' + key + ' is malformed')
    names_p, names_r = witness['P_states'], witness['R_states']
    require(type(names_p) is list and type(names_r) is list, 'The witness paths are not lists')
    P, R = [G.state(x) for x in names_p], [G.state(x) for x in names_r]
    expect('states of P', len(P), 80)
    expect('states of R', len(R), 10)
    start, current = G.state(witness['start']), G.state(witness['current'])
    expect('start of the witness', witness['start'], START)
    require(P[0] == start and R[-1] == start, 'P does not begin, or R does not end, at the start')
    require(P[-1] == current and R[0] == current, 'P does not end, or R does not begin, at the current state')
    require(len(set(P)) == len(P), 'P repeats a state')
    require(len(set(R)) == len(R), 'R repeats a state')
    require(not set(P[1:-1]) & set(R[1:-1]) and not set(R[1:-1]) & set(P),
            'P and R share an inner state')
    cycle = P[:-1] + R[:-1]
    expect('states of the cycle', (len(cycle), len(set(cycle))), (88, 88))
    for path, label in ((P, 'P'), (R, 'R')):
        for x, y in zip(path, path[1:]):
            require(bool(G.succ[x]) and y in G.succ[x] and y < G.active,
                    'The witness has an illegal move in ' + label + ': ' + G.name(x) + ' to ' + G.name(y))
    require(not any(i in G.immobile for i in cycle), 'The witness passes through an immobile state')
    histories = {}
    for k in witness['k_checked']:
        history = cycle * (k - 2) + P
        visits = Counter()
        for n, x in enumerate(history):
            if n:
                require(x in G.succ[history[n - 1]], 'The history has an illegal move')
            visits[x] += 1
            require(visits[x] < k, 'The history already ended by repetition')
        saturated = {x for x, c in visits.items() if c == k - 1}
        require(max(visits.values()) == k - 1 and saturated == set(P),
                'The saturated set of the history for k = ' + str(k) + ' is not the set of states of P')
        require(all(visits[x] == k - 2 for x in R[1:-1]), 'An inner state of R has a wrong visit count')
        histories[str(k)] = dict(plies=len(history) - 1, largest_visit_count=max(visits.values()),
                                 saturated_states=len(saturated), saturated_set_is_the_states_of_P=True)
    expect('history lengths', [h['plies'] for h in histories.values()], [79, 167, 255, 343])
    blocked = frozenset(P)
    by_policy = {}
    for policy in POLICIES:
        succ, seeds, value0, rank0, pred = base[policy]
        expect('original value of the current state under ' + policy, [value0[current], rank0[current]],
               [witness['original']['value'], witness['original']['distance']])
        value, rank, top = solve(succ, seeds, blocked, pred)
        edges = certify(succ, seeds, blocked, value, rank)
        expect('static distance of the current state under ' + policy, [value[current], rank[current]],
               [witness['static']['value'], witness['static']['distance']])
        by_policy[policy] = dict(original=[value0[current], rank0[current]], static=[value[current], rank[current]],
                                 static_values=dict(sorted(Counter(value[:G.active]).items())),
                                 largest_static_distance=top, rows_certified=len(succ), edges_read=edges)
    return dict(P_plies=len(P) - 1, P_states=len(set(P)), R_plies=len(R) - 1, R_states=len(set(R)),
                cycle_plies=len(cycle), cycle_states=len(set(cycle)), start=G.name(start), current=G.name(current),
                moves_are_geometric=True, passes=0, immobile_states=0, histories=histories, policies=by_policy)


def item3(G, base):
    out = check_witness(G, base, load_json(HERE / 'witness_mk51.json'))
    expect('item 3 current state', out['current'], 'bhj/cgi;G')
    for policy in POLICIES:
        expect('item 3 under ' + policy, (out['policies'][policy]['original'], out['policies'][policy]['static']),
               (['W', 7], ['W', 51]))
    out['lower_bound_for_every_k'] = 51
    return out


# ---------------------------------------------------------------------------------------------------------
# item 4: Black without the two central cells


def item4(G, base):
    """Black may not make a move without an ejection after which Black holds e and f. A Black state with
    moves but without an allowed move is a dead end (terminal draw). Gray's moves are unchanged. `Survives`
    means that Black still wins. Second reading, for comparison: every state in which Black holds e and f is
    a dead end."""
    e, f = CELLS.index('e'), CELLS.index('f')
    central = [bool(G.states[i][0] >> e & 1 and G.states[i][0] >> f & 1) for i in range(G.n)]
    expected = dict(P=(3290, 2750, 2012), L=(3290, 2750, 2012), D=(3288, 2748, 2008))
    out = {}
    for policy in POLICIES:
        succ, seeds, value0, rank0, _ = base[policy]

        def black_wins(value, i):
            return value[i] == ('W' if G.turn[i] == 0 else 'L')

        winning = [i for i in range(G.active) if black_wins(value0, i)]
        outside = [i for i in winning if not central[i]]
        readings = {}
        for reading in ('moves_removed', 'states_closed'):
            changed = [list(r) for r in succ]
            for i in range(G.active):
                if reading == 'moves_removed' and G.turn[i] == 0:
                    changed[i] = [j for j in succ[i] if j >= G.active or not central[j]]
                if reading == 'states_closed' and central[i]:
                    changed[i] = []
            new_seeds = {i: v for i, v in seeds.items() if i >= G.active or changed[i] == succ[i]}
            value, rank, _ = solve(changed, new_seeds)
            certify(changed, new_seeds, frozenset(), value, rank)
            survivors = [i for i in outside if black_wins(value, i)]
            total, alive = Counter(rank0[i] for i in outside), Counter(rank0[i] for i in survivors)
            readings[reading] = dict(survivors=len(survivors),
                                     by_original_distance={str(d): [alive[d], total[d]] for d in sorted(total)})
        require(readings['moves_removed'] == readings['states_closed'], 'Item 4: the two readings differ')
        table = readings['moves_removed']['by_original_distance']
        expect('item 4 counts under ' + policy,
               (len(winning), len(outside), readings['moves_removed']['survivors']), expected[policy])
        expect('item 4 distances 7 to 12 under ' + policy, [table[str(d)] for d in range(7, 13)],
               [[14, 136], [0, 38], [0, 48], [0, 36], [0, 22], [0, 12]])
        late = [sum(table[str(d)][n] for d in range(8, 13)) for n in (0, 1)]
        expect('item 4 distance at least 8 under ' + policy, late, [0, 156])
        out[policy] = dict(black_winning_states=len(winning), without_e_and_f=len(outside),
                           survivors=readings['moves_removed']['survivors'],
                           survivors_per_mille=round(1000 * readings['moves_removed']['survivors'] / len(outside)),
                           survivors_by_original_distance=table, distance_7=table['7'],
                           distance_at_least_8=late, second_reading_gives_the_same=True)
    return out


# ---------------------------------------------------------------------------------------------------------
# item 5: components


def item5(G, base, group):
    start = G.state(START)
    out = {}
    with_pass = {i: [j for j in base['P'][0][i] if j < G.active] for i in range(G.active)}
    geometric = {i: [j for j in G.succ[i] if j < G.active] for i in range(G.active)}
    sizes = dict(sorted(Counter(len(c) for c in components(range(G.active), with_pass)).items()))
    expect('item 5 components with pass', sizes, {8400: 1})
    dist = distances(with_pass, start)
    named = {x: dist[G.state(x)] for x in ('cfj/aeh;B', 'aeh/cfj;B', 'afg/bde;G')}
    immobile = {G.name(i): dist[i] for i in G.immobile}
    expect('item 5 distances from the start with pass',
           (len(dist), max(dist.values()), named, min(immobile.values())),
           (8400, 14, {'cfj/aeh;B': 2, 'aeh/cfj;B': 12, 'afg/bde;G': 5}, 4))
    out['P'] = dict(component_sizes=sizes, reached_from_start=len(dist), radius_from_start=max(dist.values()),
                    states_at_the_radius=sorted(G.name(i) for i, d in dist.items() if d == max(dist.values())),
                    distance=named, distance_to_immobile=immobile, nearest_immobile=min(immobile.values()))
    comps = components(range(G.active), geometric)
    sizes = dict(sorted(Counter(len(c) for c in comps).items()))
    expect('item 5 components without pass', sizes, {1: 8, 8392: 1})
    indegree = Counter(j for i in range(G.active) for j in geometric[i])
    alone = sorted(c[0] for c in comps if len(c) == 1)
    no_exit = sorted(G.name(i) for i in alone if not geometric[i])
    no_entry = sorted(G.name(i) for i in alone if not indegree[i])
    expect('item 5 isolated states', (no_exit, no_entry),
           (sorted(G.name(i) for i in G.immobile), sorted(G.name(G.flip(i)) for i in G.immobile)))
    require(all(indegree[i] > 0 for i in G.immobile) and all(geometric[G.flip(i)] for i in G.immobile),
            'Item 5: an isolated state has neither entry nor exit')
    dist = distances(geometric, start)
    out['L_and_D'] = dict(component_sizes=sizes, isolated_without_exit=no_exit, isolated_without_entry=no_entry,
                          reached_from_start=len(dist), radius_from_start=max(dist.values()))
    expect('item 5 reach without pass', (len(dist), max(dist.values())), (8396, 13))
    draw = {}
    for policy in POLICIES:
        succ, value = base[policy][0], base[policy][2]
        drawn = [i for i in range(G.active) if value[i] == 'D']
        inside = set(drawn)
        adj = {i: [j for j in succ[i] if j in inside] for i in drawn}
        comps = components(drawn, adj)
        of = {v: k for k, c in enumerate(comps) for v in c}
        kinds, closed, open_cycles = Counter(), [], []
        for k, comp in enumerate(comps):
            leaves = any(of[w] != k for v in comp for w in adj[v])
            cyclic = len(comp) > 1 or comp[0] in adj[comp[0]]
            if cyclic and not leaves:
                closed.append(frozenset(comp))
                kinds['closed cycle of ' + str(len(comp))] += 1
            elif cyclic:
                open_cycles.append(frozenset(comp))
                kinds['open cycle of ' + str(len(comp))] += 1
            elif leaves:
                kinds['transient'] += 1
            else:
                kinds['terminal draw'] += 1

        def classes(sets):
            found = Counter()
            for s in sets:
                found[min(tuple(sorted(m[i] for i in s)) for m in group)] += 1
            return sorted((len(key), count) for key, count in found.items())

        safe = dict(sorted(Counter(len(adj[i]) for i in drawn).items()))
        no_blunder = sorted(G.name(i) for i in drawn if succ[i] and len(adj[i]) == len(succ[i]))
        q0 = G.state('afg/bde;G')
        q_trap = sorted(G.name(i) for c in closed if q0 in c for i in c)
        draw[policy] = dict(draw_states=len(drawn), kinds=dict(sorted(kinds.items())),
                            closed_cycles=len(closed), closed_cycle_classes_size_count=classes(closed),
                            open_cycle_classes_size_count=classes(open_cycles),
                            safe_move_counts=safe, only_one_safe_move=safe.get(1, 0),
                            only_one_safe_move_per_mille=round(1000 * safe.get(1, 0) / len(drawn)),
                            no_blunder_possible=len(no_blunder), no_blunder_states=no_blunder,
                            no_blunder_per_mille=round(1000 * len(no_blunder) / len(drawn)),
                            closed_cycle_with_Q0=q_trap)
    for policy in 'PL':
        d = draw[policy]
        expect('item 5 draw subgraph under ' + policy,
               (d['draw_states'], d['kinds'], d['closed_cycle_classes_size_count'],
                d['open_cycle_classes_size_count'], d['safe_move_counts'], d['no_blunder_possible']),
               (1820, {'closed cycle of 28': 2, 'closed cycle of 4': 8, 'open cycle of 238': 2, 'transient': 1256},
                [(4, 8), (28, 2)], [(238, 2)], {1: 868, 2: 664, 3: 208, 4: 68, 5: 4, 6: 8}, 20))
        expect('item 5 Q0 cycle under ' + policy, d['closed_cycle_with_Q0'],
               ['afg/bde;G', 'afg/deh;B', 'aij/bde;B', 'aij/deh;G'])
    d = draw['D']
    expect('item 5 draw subgraph under D',
           (d['draw_states'], d['kinds'], d['closed_cycle_classes_size_count'], d['safe_move_counts'],
            d['no_blunder_possible']),
           (1824, {'closed cycle of 28': 2, 'closed cycle of 4': 8, 'open cycle of 238': 2, 'terminal draw': 4,
                   'transient': 1256}, [(4, 8), (28, 2)], {0: 4, 1: 868, 2: 664, 3: 208, 4: 68, 5: 4, 6: 8}, 20))
    for policy in POLICIES:
        draw[policy]['closed_cycle_classes_size_count'] = [list(x) for x in
                                                           draw[policy]['closed_cycle_classes_size_count']]
        draw[policy]['open_cycle_classes_size_count'] = [list(x) for x in
                                                         draw[policy]['open_cycle_classes_size_count']]
        draw[policy]['closed_cycle_classes_up_to_symmetry'] = len(draw[policy]['closed_cycle_classes_size_count'])
    out['draw_subgraph'] = draw
    return out


# ---------------------------------------------------------------------------------------------------------
# item 6: draw-preserving play from the start


def item6(G, base, perms, group):
    start = G.state(START)
    out = {}
    for policy in POLICIES:
        succ, value = base[policy][0], base[policy][2]
        require(value[start] == 'D', 'The start is not a draw')
        seen, todo = {start}, [start]
        while todo:
            for y in succ[todo.pop()]:
                if value[y] == 'D' and y not in seen:
                    seen.add(y)
                    todo.append(y)
        boards = {G.states[i][:2] for i in seen}
        drawn = [i for i in range(G.active) if value[i] == 'D']
        inside = set(drawn)
        adj = {i: [j for j in succ[i] if j in inside] for i in drawn}
        core = [set(c) for c in components(drawn, adj) if len(c) == 28 and seen & set(c)]
        require(len(core) == 1, 'Item 6: the reached states do not meet exactly one cycle of 28')
        numbers = dict(states=len(seen), constellations=len(boards),
                       constellation_orbits_board=constellation_orbits(G, seen, perms, False),
                       constellation_orbits_board_and_colour=constellation_orbits(G, seen, perms, True),
                       state_orbits_board=len({min(m[i] for m in group[:4]) for i in seen}),
                       state_orbits_board_and_colour=len({min(m[i] for m in group) for i in seen}),
                       states_in_the_closed_cycle_of_28=len(seen & core[0]),
                       states_before_the_cycle=sorted(G.name(i) for i in seen - core[0]))
        expect('item 6 under ' + policy, numbers,
               dict(states=31, constellations=25, constellation_orbits_board=13,
                    constellation_orbits_board_and_colour=9, state_orbits_board=16,
                    state_orbits_board_and_colour=9, states_in_the_closed_cycle_of_28=28,
                    states_before_the_cycle=['cfg/adh;G', 'cgj/adh;B', 'fgj/adh;G']))
        out[policy] = dict(numbers, reached=sorted(G.name(i) for i in seen))
    return out


# ---------------------------------------------------------------------------------------------------------
# item 7: misere


def item7(G, base):
    """The side that ejects a marble loses: the state after an ejection is a win for the side to move there.
    The immobility conventions are unchanged (under L the immobile side loses)."""
    expected = dict(P=({'D': 8400}, []), D=({'D': 8400}, []),
                    L=({'D': 8368, 'L': 4, 'W': 28}, [['L', 0, 4], ['W', 1, 28]]))
    out = {}
    for policy in POLICIES:
        succ, seeds = base[policy][0], base[policy][1]
        misere = {i: ('W' if i >= G.active else v) for i, v in seeds.items()}
        value, rank, top = solve(succ, misere)
        certify(succ, misere, frozenset(), value, rank)
        counts = dict(sorted(Counter(value[:G.active]).items()))
        decided = sorted([v, d, c] for (v, d), c in Counter(
            (value[i], rank[i]) for i in range(G.active) if value[i] != 'D').items())
        expect('item 7 under ' + policy, (counts, decided), expected[policy])
        row = dict(values=counts, decided_by_value_and_distance=decided)
        if policy == 'L':
            losers = sorted(G.name(i) for i in range(G.active) if value[i] == 'L')
            winners = [i for i in range(G.active) if value[i] == 'W']
            expect('item 7 losers under L', losers, sorted(G.name(i) for i in G.immobile))
            require(all(any(j in G.immobile for j in succ[i]) for i in winners) and
                    len({i for i in range(G.active) for j in succ[i] if j in G.immobile}) == len(winners),
                    'Item 7: the winners under L are not the predecessors of the immobile states')
            row.update(losers_are_the_immobile_states=True, winners_are_their_predecessors=True)
        out[policy] = row
    return out


# ---------------------------------------------------------------------------------------------------------


def prepare_output(path):
    out = Path(path).resolve()
    guard_output_directory(out, inputs=[ROOT / n for n in PROTECTED])
    require(out.is_relative_to(ROOT / '.review'), 'Output must be below .review')
    require(not out.exists(), 'Use a new output directory')
    return out


def digest(items):
    return hashlib.sha256(json.dumps(items, ensure_ascii=False, sort_keys=True).encode('utf-8')).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    out = prepare_output(args.output)
    before = {n: sha(ROOT / n) for n in INPUTS}
    started = time.time()
    out.mkdir(parents=True)
    target = out / 'EXECUTIONS.json'
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), source_sha256=before,
                  scope='Seven results on the 2x2x3 game for the revised manuscript, recomputed from the board '
                        'coordinates and the rules with a move generator of this file: the regenerated graph and '
                        'solutions against the stored results, then items 1 to 7. Python computation; no Lean. '
                        'The transfer from a static game to the game with visit counters is Theorem 8.2 of the '
                        'manuscript and is not proved here.',
                  stdlib_imports_trusted=True, seconds={}, items={})

    def save():
        target.write_bytes((json.dumps(report, ensure_ascii=False, indent=2) + '\n').encode('utf-8'))

    def stage(label, function, *arguments):
        begun = time.time()
        report['running'] = label
        save()
        result = function(*arguments)
        report['seconds'][label] = round(time.time() - begun, 3)
        print(label, 'PASS', report['seconds'][label], 'seconds', flush=True)
        return result

    save()
    try:
        G = stage('engine', Graph)
        base, perms, group, summary = stage('stage 0: stored graph and certificate', stage0, G)
        report['stage0'] = summary
        items = report['items']
        items['1_one_saturated_state'] = stage('item 1', item1, G, base, group)
        items['2_upper_bound'] = stage('item 2', item2, G, base)
        items['3_cycle_witness'] = stage('item 3', item3, G, base)
        items['4_without_e_and_f'] = stage('item 4', item4, G, base)
        items['5_components'] = stage('item 5', item5, G, base, group)
        items['6_draw_preserving_play'] = stage('item 6', item6, G, base, perms, group)
        items['7_misere'] = stage('item 7', item7, G, base)
        require(before == {n: sha(ROOT / n) for n in INPUTS}, 'A checked input changed during the run')
    except Exception as error:
        report.update(status='FAIL', exit_code=1, error=type(error).__name__ + ': ' + str(error),
                      total_seconds=round(time.time() - started, 3))
        save()
        raise
    del report['running']
    report.update(status='PASS', exit_code=0, input_bytes_unchanged=True,
                  bounds_for_every_k_at_least_2=[51, 1041],
                  results_sha256=digest(dict(stage0=report['stage0'], items=report['items'])),
                  total_seconds=round(time.time() - started, 3))
    save()
    print('PASS: stored graph and certificate reproduced / item 1 largest 15 / item 2 at most 1,041 / '
          'item 3 distance 51 / items 4 to 7 / results ' + report['results_sha256'])


if __name__ == '__main__':
    main()
