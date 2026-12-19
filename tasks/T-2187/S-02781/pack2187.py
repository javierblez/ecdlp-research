#!/usr/bin/env python3
"""Pack T-2187 fresh rows (400 specs x 3 salts = 1200) and checkpoint rows."""
import base64, csv, lzma, os, struct, hashlib
R = r"ecdlp_work\T-2187"
SALTS = ["start0", "salt139", "salt140"]
sp = list(csv.DictReader(open(os.path.join(R, "specs2187.tsv"))))
assert len(sp) == 400
rows = list(csv.DictReader(open(os.path.join(R, "rows2187.csv"))))
assert len(rows) == 1200
k = 0
for idx in range(400):
    for s in SALTS:
        r = rows[k]; k += 1
        assert int(r["idx"]) == idx and r["salt"] == s and int(r["J"]) == int(sp[idx]["J"])
blob = bytearray(struct.pack("<8sQ", b"T2187D01", 1200))
for r in rows:
    l16 = int(r["lag2_16m"]); detp = int(r["detp"])
    assert l16 < (1 << 32) and 0 <= detp <= 64
    blob += struct.pack("<IB", l16, detp)
comp = lzma.compress(bytes(blob), preset=9); b85 = base64.b85encode(comp)
open(os.path.join(R, "rows2187.lzma.b85"), "wb").write(b85)
print("primary rows 1200 raw", len(blob), "b85", len(b85), "sha", hashlib.sha256(b85).hexdigest())
ck = sorted(list(csv.DictReader(open(os.path.join(R, "orig118_start0_out.csv")))), key=lambda x: int(x["idx"]))
assert len(ck) == 118
cblob = bytearray(struct.pack("<8sQ", b"T2187CK1", 118))
for r in ck:
    cblob += struct.pack("<IQQQQQQQQ", int(r["idx"]), int(r["lag2_200k"]), int(r["esc_200k"]), int(r["lag2_4m"]), int(r["esc_4m"]),
                         int(r["lag2_16m"]), int(r["esc_16m"]), int(r["detp"]), int(r["dets"]))
cc = lzma.compress(bytes(cblob), preset=9); cb85 = base64.b85encode(cc)
open(os.path.join(R, "rows_checkpoints_2187.lzma.b85"), "wb").write(cb85)
print("checkpoint rows 118 raw", len(cblob), "b85", len(cb85), "sha", hashlib.sha256(cb85).hexdigest())
