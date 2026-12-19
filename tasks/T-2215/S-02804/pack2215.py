#!/usr/bin/env python3
"""Pack T-2215 fresh rows (400 specs x 3 salts = 1200): lag2_8m u32, lag2_16m u32, detP u8.
Also pack 118 T-2037 start0 checkpoint rows for engine validation."""
import base64, csv, hashlib, lzma, os, struct

ROOT = os.path.dirname(os.path.abspath(__file__))
SALTS = ["start0", "salt223", "salt224"]
sp = list(csv.DictReader(open(os.path.join(ROOT, "specs2215.tsv"), encoding="utf-8")))
assert len(sp) == 400
rows = list(csv.DictReader(open(os.path.join(ROOT, "rows2215.csv"), encoding="utf-8")))
assert len(rows) == 1200
blob = bytearray(struct.pack("<8sQ", b"T2215D01", 1200))
k = 0
for idx in range(400):
    for s in SALTS:
        r = rows[k]; k += 1
        assert int(r["idx"]) == idx and r["salt"] == s and int(r["J"]) == int(sp[idx]["J"])
        l8 = int(r["lag2_8m"]); l16 = int(r["lag2_16m"]); detp = int(r["detp"])
        assert l8 < (1 << 32) and l16 < (1 << 32) and 0 <= detp <= 64
        blob += struct.pack("<IIB", l8, l16, detp)
b85 = base64.b85encode(lzma.compress(bytes(blob), preset=9))
open(os.path.join(ROOT, "rows2215.lzma.b85"), "wb").write(b85)
print("primary rows 1200 raw", len(blob), "b85", len(b85), "sha", hashlib.sha256(b85).hexdigest())
ck = sorted(list(csv.DictReader(open(os.path.join(ROOT, "orig118_start0_out.csv"), encoding="utf-8"))), key=lambda x: int(x["idx"]))
assert len(ck) == 118
cblob = bytearray(struct.pack("<8sQ", b"T2215CK1", 118))
for r in ck:
    cblob += struct.pack("<IQQQQQQQQ", int(r["idx"]), int(r["lag2_200k"]), int(r["esc_200k"]), int(r["lag2_4m"]), int(r["esc_4m"]),
                         int(r["lag2_16m"]), int(r["esc_16m"]), int(r["detp"]), int(r["dets"]))
cb85 = base64.b85encode(lzma.compress(bytes(cblob), preset=9))
open(os.path.join(ROOT, "rows_checkpoints_2215.lzma.b85"), "wb").write(cb85)
print("checkpoint rows 118 raw", len(cblob), "b85", len(cb85), "sha", hashlib.sha256(cb85).hexdigest())
