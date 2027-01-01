import json, sys
names = {0: ''}
axioms = []
for line in open(sys.argv[1], encoding='utf-8'):
    o = json.loads(line)
    if 'in' in o:
        d = o.get('str') or o.get('num')
        pre = names.get(d['pre'], '')
        s = d.get('str', str(d.get('i', '')))
        names[o['in']] = (pre + '.' if pre else '') + s
    elif 'axiom' in o:
        axioms.append(o['axiom']['name'])
print([names[a] for a in axioms])
