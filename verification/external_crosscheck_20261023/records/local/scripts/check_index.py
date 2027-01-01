import json, hashlib, os, sys
root = sys.argv[1]
idx = json.load(open(os.path.join(root, 'PACKAGE_INDEX.json'), encoding='utf-8'))
bad = 0; n = 0; listed = set()
for e in idx['entries']:
    p = e['path'].replace(os.sep, '/'); listed.add(p); n += 1
    fp = os.path.join(root, p)
    if not os.path.exists(fp):
        print('MISSING', p); bad += 1; continue
    data = open(fp, 'rb').read()
    if hashlib.sha256(data).hexdigest() != e['sha256'] or len(data) != e['bytes']:
        print('BAD', p); bad += 1
actual = set()
for d, dirs, fs in os.walk(root):
    dirs[:] = [x for x in dirs if x not in ('.lake', '.review')]
    for f in fs:
        actual.add(os.path.relpath(os.path.join(d, f), root).replace(os.sep, '/'))
print('declared', idx['files'], 'indexed', n, 'bad', bad, 'unlisted', sorted(actual - listed))
