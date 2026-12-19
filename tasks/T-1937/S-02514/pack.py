#!/usr/bin/env python3
"""Pack walk.tsv column-major.  'kind' becomes an integer period: 0 censored, -1 identity."""
import base64, json, zlib
KEEP = ['A', 'bits', 'J', 'idx', 'step', 'period']
rows, seen = [], set()
for line in open('walk.tsv'):
    t = line.rstrip('\n').split('\t')
    if len(t) != 7: continue
    A, bits, J, idx, step, kind, cap = int(t[0]), int(t[1]), int(t[2]), int(t[3]), int(t[4]), t[5], int(t[6])
    assert cap == 10 * A * J, (A, J, cap)
    per = 0 if kind == 'censored' else (-1 if kind == 'identity' else int(kind[1:]))
    key = (A, bits, J, idx)
    if key in seen: continue
    seen.add(key)
    rows.append((A, bits, J, idx, step, per))
rows.sort()
cols = [[r[k] for r in rows] for k in range(len(KEEP))]
b64 = base64.b64encode(zlib.compress(json.dumps(cols, separators=(',', ':')).encode(), 9)).decode()
json.dump({'columns': KEEP, 'rows': len(rows), 'b64': b64,
           'exact_a2': json.load(open('exact_out.json')),
           'exact_a6': json.load(open('exact_out_a6.json'))},
          open('data.json', 'w'))
print('rows %d, data.json %d bytes' % (len(rows), len(open('data.json').read())))
