import csv, struct, lzma, base64, hashlib
rows=list(csv.DictReader(open('rows2264.csv')))
assert len(rows)==240
blob=bytearray(struct.pack('<8sQ', b'T2264D1\0', len(rows)))
for r in rows:
    blob += struct.pack('<BBHHBBIIIII', int(r['idx']), int(r['curve']), int(r['J']), int(r['table']),
                        int(r['salt']), int(r['detp']), int(r['dets']), int(r['lag2_16m']),
                        int(r['lag2_4m']), int(r['lag2_8m']), int(r['esc_16m']))
    for i in range(16): blob += struct.pack('<I', int(r[f'lag2_w{i}']))
    for i in range(16): blob += struct.pack('<I', int(r[f'esc_w{i}']))
comp=lzma.compress(bytes(blob), preset=9)
b85=base64.b85encode(comp)
open('rows2264_packed.b85','wb').write(b85)
print("rows",len(rows),"raw",len(blob),"lzma",len(comp),"b85",len(b85),"sha256",hashlib.sha256(b85).hexdigest())
