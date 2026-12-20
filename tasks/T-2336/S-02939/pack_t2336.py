import csv, struct, lzma, base64, hashlib
rows=list(csv.DictReader(open('rows2336.csv')))
curves={r['curve']:r for r in rows}
# pack: header + per-row: curve_id u8, bits u8, p u64, n u64, S u32, T u32, attack u8, trial u16, success u8, queries u32, cand u64, n_planted u64
cid={c:i for i,c in enumerate(sorted(curves))}
blob=bytearray(struct.pack('<8sQ', b'T2336D1\0', len(rows)))
for r in rows:
    blob += struct.pack('<BBQQIIBHBIQQ', cid[r['curve']], int(r['bits']), int(r['p']), int(r['n']),
                        int(r['S']), int(r['T']), 0 if r['attack']=='na' else 1, int(r['trial']),
                        int(r['success']), int(r['queries']), int(r['cand']), int(r['n_planted']))
comp=lzma.compress(bytes(blob), preset=9); b85=base64.b85encode(comp)
open('rows2336_packed.b85','wb').write(b85)
print("rows",len(rows),"raw",len(blob),"b85",len(b85),"sha256",hashlib.sha256(b85).hexdigest())
