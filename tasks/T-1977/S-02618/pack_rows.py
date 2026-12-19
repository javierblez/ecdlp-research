#!/usr/bin/env python3
"""Pack rows.tsv into a 28-byte binary record per solve and compress with lzma+base64."""
import csv, os, struct, lzma, base64
HERE = os.path.dirname(os.path.abspath(__file__))
REC = struct.Struct('<BBBBIIIHHHHH')
def main():
    rows = list(csv.DictReader(open(os.path.join(HERE, 'rows.tsv')), delimiter='\t'))
    rows.sort(key=lambda r: (int(r['cell']), int(r['curve']), int(r['rep'])))
    buf = bytearray()
    for r in rows:
        cell = int(r['cell']); curve = int(r['curve']); rep = int(r['rep'])
        flags = (1 if int(r['solved']) else 0) | (2 if int(r['ok']) else 0)
        buf += REC.pack(cell, curve, rep, flags, int(r['k']), int(r['adds']), int(r['rounds']),
                        int(r['entries']), int(r['dps']), int(r['useless']), int(r['capped']), int(r['degen']))
    raw = bytes(buf)
    comp = lzma.compress(raw, preset=9)
    b64 = base64.b64encode(comp)
    with open(os.path.join(HERE, 'rows.bin.lzma.b64'), 'wb') as f:
        f.write(b64)
    print('records', len(rows), 'raw bytes', len(raw), 'lzma bytes', len(comp), 'b64 bytes', len(b64))

if __name__ == '__main__':
    main()
