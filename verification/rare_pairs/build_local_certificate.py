"""Extract small strategy certificates; verification does not trust this script.

Run in the distributed ancillary directory after solve.py.
"""
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    with gzip.open(HERE / 'results/full_graph.json.gz', 'rt') as f:
        graph = json.load(f)
    with gzip.open(HERE / 'results/certificate.json.gz', 'rt') as f:
        proof = json.load(f)['policies']['pass']
    states = graph['states']
    ids = {tuple(s): i for i, s in enumerate(states)}

    def mask(text):
        return sum(1 << ('abcdefghij'.index(x)) for x in text)

    def index(black, gray, turn):
        return ids[mask(black), mask(gray), turn]

    def key(i):
        black, gray, turn = states[i]
        label = lambda bits: ''.join(c for j, c in enumerate('abcdefghij') if bits >> j & 1)
        return f'{label(black)}/{label(gray)}/{"BG"[turn]}'

    roots = [index('aeh', 'cfj', 0), index('afg', 'bde', 0)]
    cycle = [index('afg', 'bde', 1), index('afg', 'deh', 0),
             index('aij', 'deh', 1), index('aij', 'bde', 0)]
    exits = {j for i in cycle for j in graph['successors'][i] if j not in cycle}
    todo = roots + sorted(exits)
    nodes = {}
    while todo:
        i = todo.pop()
        if key(i) in nodes:
            continue
        value, rank = proof['value'][i], proof['dtm'][i]
        assert value in ('W', 'L') and rank is not None
        children = graph['successors'][i] if value == 'L' else [proof['strategy'][i]]
        assert all(j is not None for j in children)
        nodes[key(i)] = {'value': value, 'rank': rank, 'children': [key(j) for j in children]}
        todo.extend(children)
    result = {'description': 'Finite ejection strategies, plus a four-state draw invariant.',
              'loss_roots': [key(i) for i in roots], 'draw_cycle': [key(i) for i in cycle],
              'draw_exits': sorted(key(i) for i in exits), 'nodes': dict(sorted(nodes.items()))}
    (HERE / 'local_certificate.json').write_text(json.dumps(result, indent=2) + '\n')
    print(f'Extracted {len(nodes)} nodes and {len(exits)} draw exits.')


if __name__ == '__main__':
    main()
