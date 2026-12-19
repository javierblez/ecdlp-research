#!/usr/bin/env python3
"""Pack both grids column-major into one data.json."""
import base64, json, zlib
def pack(path, ncol):
    rows = []
    for line in open(path):
        t = [int(x) for x in line.split()]
        if len(t) != ncol: continue
        rows.append(t)
    rows.sort()
    cols = [[r[i] for r in rows] for i in range(ncol)]
    return len(rows), base64.b64encode(zlib.compress(json.dumps(cols, separators=(',', ':')).encode(), 9)).decode()
nm, bm = pack('runs_final.tsv', 16)
nl, bl = pack('capladder2.tsv', 9)
json.dump({'main': bm, 'main_rows': nm, 'ladder': bl, 'ladder_rows': nl},
          open('data.json', 'w'))
print('main %d, ladder %d, data.json %d bytes' % (nm, nl, len(open('data.json').read())))
