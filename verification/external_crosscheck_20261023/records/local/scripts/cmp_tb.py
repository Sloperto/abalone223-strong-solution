import csv, json, sys
mine = json.load(open(sys.argv[1]))['table']
rows = list(csv.DictReader(open(sys.argv[2]), delimiter='\t'))
live = [r for r in rows if r['terminal'] == '0' and len(r['black']) == 3 and len(r['gray']) == 3]
print('rows', len(rows), 'live', len(live), 'terminal', sum(r['terminal'] != '0' for r in rows))
mism = 0; seen = set()
for r in live:
    k = ''.join(sorted(r['black'])) + '/' + ''.join(sorted(r['gray'])) + '/' + 'BG'[int(r['turn'])]
    seen.add(k)
    v, d = mine[k]
    tv, td = r['pass_value'], (None if r['pass_dtm'] == 'None' else int(r['pass_dtm']))
    if v != tv or d != td:
        mism += 1
        if mism < 10: print('MISMATCH', k, (v, d), (tv, td))
print('mismatches', mism, 'coverage', len(seen) == len(mine) == 8400)
