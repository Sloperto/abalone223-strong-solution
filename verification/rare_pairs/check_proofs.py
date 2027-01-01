"""Check the manuscript's local proofs with Python's standard library only.

Does not import the solver or read its tablebase. The move generator is the
coordinate/run implementation used in the independent audit of 11 Oct 2026.
Finite strategy ranks are checked against every legal reply at losing nodes.
Read-only by default (prints JSON report to stdout); pass --output PATH to save it.
"""
import argparse
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
LABELS = 'abcdefghij'
XY = ((-1, 3), (-1, 1), (-1, -1), (0, 4), (0, 2),
      (0, 0), (0, -2), (1, 3), (1, 1), (1, -1))
DIR = ((0, -2), (1, -1), (1, 1), (0, 2), (-1, 1), (-1, -1))
CELL = {xy: i for i, xy in enumerate(XY)}
STEP = [[CELL.get((x + dx, y + dy), -1) for dx, dy in DIR] for x, y in XY]
EMPTY = 2


class VerificationError(ValueError):
    """The supplied data or a checked invariant is invalid."""


def require(condition, message="verification condition failed"):
    """Keep every check active under -O, -OO, and PYTHONOPTIMIZE."""
    if not condition:
        raise VerificationError(message)


def moves(state):
    cells, player = state
    output = set()
    enemy = 1 - player
    for rear in range(10):
        if cells[rear] != player:
            continue
        for direction in range(6):
            cursor = rear
            for size in (1, 2, 3):
                if cursor < 0 or cells[cursor] != player:
                    break
                cursor = STEP[cursor][direction]
                if cursor < 0:
                    break
                if cells[cursor] == player:
                    continue
                pushed = []
                end = cursor
                while end >= 0 and cells[end] == enemy:
                    pushed.append(end)
                    end = STEP[end][direction]
                if len(pushed) >= size or (end >= 0 and cells[end] != EMPTY):
                    continue
                new = list(cells)
                new[rear] = EMPTY
                new[cursor] = player
                if pushed and end >= 0:
                    new[end] = enemy
                output.add((tuple(new), enemy))
    for rear in range(10):
        for axis in range(3):
            group = [rear]
            for size in (2, 3):
                tip = STEP[group[-1]][axis]
                if tip < 0:
                    break
                group.append(tip)
                if any(cells[i] != player for i in group):
                    break
                for direction in range(6):
                    if direction % 3 == axis:
                        continue
                    targets = [STEP[i][direction] for i in group]
                    if any(i < 0 or cells[i] != EMPTY for i in targets):
                        continue
                    new = list(cells)
                    for i in group:
                        new[i] = EMPTY
                    for i in targets:
                        new[i] = player
                    output.add((tuple(new), enemy))
    return output


def state(text):
    black, gray, turn = text.split('/')
    require(len(set(black + gray)) == len(black + gray))
    require(set(black + gray) <= set(LABELS) and turn in ('B', 'G'))
    return tuple(0 if c in black else 1 if c in gray else EMPTY for c in LABELS), 'BG'.index(turn)


def key(s):
    cells, turn = s
    label = lambda p: ''.join(c for c, value in zip(LABELS, cells) if value == p)
    return f'{label(0)}/{label(1)}/{"BG"[turn]}'


def terminal(s):
    cells, turn = s
    return cells.count(turn) == 2 and cells.count(1 - turn) == 3


def main():
    parser = argparse.ArgumentParser(description="Check the manuscript's local proofs (read-only by default).")
    parser.add_argument("--output", type=Path, default=None, help="Optional path to write the JSON report.")
    args = parser.parse_args()

    certificate = json.loads((HERE / 'local_certificate.json').read_text())
    nodes = certificate['nodes']
    for name, node in nodes.items():
        s = state(name)
        value, rank = node['value'], node['rank']
        require(type(rank) is int and rank >= 0, f"{name}: invalid rank")
        children = set(node['children'])
        if terminal(s):
            require((value, rank, children) == ('L', 0, set()))
            continue
        require(s[0].count(0) == s[0].count(1) == 3)
        legal = {key(t) for t in moves(s)}
        require(legal and rank > 0)  # No immobility rule is used in this proof.
        if value == 'W':
            require(len(children) == 1 and children <= legal)
            child = nodes[next(iter(children))]
            require(child['value'] == 'L' and child['rank'] == rank - 1)
        else:
            require(value == 'L' and children == legal, f"{name}: invalid losing value or replies")
            require(all(nodes[t]['value'] == 'W' and nodes[t]['rank'] < rank for t in children))
            require(max(nodes[t]['rank'] for t in children) == rank - 1)
    require(certificate['loss_roots'] == ['aeh/cfj/B', 'afg/bde/B'])
    require([nodes[n]['rank'] for n in certificate['loss_roots']] == [6, 8])
    require(all(nodes[n]['value'] == 'L' for n in certificate['loss_roots']))
    cycle = certificate['draw_cycle']
    require(cycle == ['afg/bde/G', 'afg/deh/B', 'aij/deh/G', 'aij/bde/B'])
    exits = set()
    draw_table = []
    for i, name in enumerate(cycle):
        legal = {key(s) for s in moves(state(name))}
        require(legal & set(cycle) == {cycle[(i + 1) % len(cycle)]})
        outside = legal - set(cycle)
        require(all(nodes[t]['value'] == 'W' for t in outside))
        exits |= outside
        draw_table.append({'state': name, 'legal_moves': len(legal),
                           'exit_ranks': sorted(nodes[t]['rank'] for t in outside)})
    require(exits == set(certificate['draw_exits']) and len(exits) == 21)

    # Complete geometric enumeration, without tablebase labels.
    active = []
    boundary_histogram = defaultdict(Counter)
    small_boundary = []
    for black in itertools.combinations(range(10), 3):
        boundary = {j for i in black for j in STEP[i] if j >= 0 and j not in black}
        boundary_histogram[len(set(black) & {4, 5})][len(boundary)] += 1
        if len(boundary) <= 3:
            small_boundary.append(''.join(LABELS[i] for i in black))
        for gray in itertools.combinations([i for i in range(10) if i not in black], 3):
            cells = tuple(0 if i in black else 1 if i in gray else EMPTY for i in range(10))
            active.extend([(cells, 0), (cells, 1)])
    require(small_boundary == ['adh', 'cgj'])
    require(len(active) == 8400)
    successors = {s: moves(s) for s in active}
    immobile = {s for s in active if not successors[s]}
    expected = {'adh/bei/B', 'bei/adh/G', 'cgj/bfi/B', 'bfi/cgj/G'}
    require({key(s) for s in immobile} == expected)
    predecessors = {s for s in active if successors[s] & immobile}
    require(len(predecessors) == 28)
    for blocked in immobile:
        require(len([s for s in predecessors if blocked in successors[s]]) == 7)
        require(any(terminal(t) for t in moves((blocked[0], 1 - blocked[1]))))
    cap_predecessors = {key(s) for s in predecessors if state('cgj/bfi/B') in successors[s]}
    require(cap_predecessors == {f'cgj/{g}/G' for g in ('bef', 'beh', 'bfh', 'aei', 'bei', 'afi', 'efi')})
    immediate, three_ply = 0, 0
    for s in predecessors:
        if any(terminal(t) for t in successors[s]):
            immediate += 1
            continue
        # All opponent replies allow an immediate ejection; no passes allowed.
        candidates = [t for t in successors[s] if t not in immobile and successors[t]
                      and all(any(terminal(v) for v in successors[u]) for u in successors[t])]
        require(candidates, key(s))
        three_ply += 1
    require((immediate, three_ply) == (16, 12))
    for initial, after in [('beh', 'efh'), ('aei', 'aef'), ('bei', 'efi')]:
        s, t = state(f'cgj/{initial}/G'), state(f'cgj/{after}/B')
        require(t in successors[s] and successors[t])
        expected_replies = {'bgj', 'cgi'} if initial != 'bei' else {'bgj'}
        require({key(u).split('/')[0] for u in successors[t]} == expected_replies)
        for u in successors[t]:
            black, gray, _ = key(u).split('/')
            target = state(f'{black.replace("g", "")}/{"".join(sorted(gray.replace("e", "") + "g"))}/B')
            require(target in successors[u] and terminal(target))

    # Burnside's lemma: board reflections and optional exchange of colors.
    fixed = []
    for flip_y in (False, True):
        for flip_x in (False, True):
            permutation = [CELL[(-x if flip_x else x, 2-y if flip_y else y)] for x, y in XY]
            counts = []
            for swap in (False, True):
                count = 0
                for cells, turn in active[::2]:
                    transformed = [EMPTY] * 10
                    for i, value in enumerate(cells):
                        transformed[permutation[i]] = 1-value if swap and value != EMPTY else value
                    count += tuple(transformed) == cells
                counts.append(count)
            fixed.append({'flip_x': flip_x, 'flip_y': flip_y, 'fixed': counts})
    require(sum(row['fixed'][0] for row in fixed) // 4 == 1080)
    require(sum(sum(row['fixed']) for row in fixed) // 8 == 555)
    report = {'passed': True, 'finite_nodes': len(nodes),
              'finite_active_nodes': sum(not terminal(state(n)) for n in nodes),
              'finite_terminal_nodes': sum(terminal(state(n)) for n in nodes),
              'draw_cycle': draw_table, 'draw_exits': len(exits),
              'boundary_histogram': dict(boundary_histogram),
              'immobile': sorted(expected), 'immobile_predecessors': len(predecessors),
              'immediate_ejection_predecessors': immediate, 'three_ply_predecessors': three_ply,
              'burnside': fixed}
    text = json.dumps(report, indent=2) + '\n'
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding='utf-8')
    print(text, end='')


if __name__ == '__main__':
    main()
