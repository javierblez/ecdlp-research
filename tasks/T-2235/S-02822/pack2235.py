#!/usr/bin/env python3
"""Pack T-2235 fresh rows (500 specs x 3 salts = 1500): lag2_16m u32, detP u8.
Also pack 118 T-2037 start0 checkpoint rows for engine validation."""
import base64, csv, hashlib, lzma, os, struct

ROOT = os.path.dirname(os.path.abspath(__file__))
SALTS = ["start0", "salt227", "salt228"]
sp = list(csv.DictReader(open(os.path.join(ROOT, "specs2235.tsv"), encoding="utf-8")))
assert len(sp) == 500
rows = list(csv.DictReader(open(os.path.join(ROOT, "rows2235.csv"), encoding="utf-8")))
assert len(rows) == 1500
blob = bytearray(struct.pack("<8sQ", b"T2235D01", 1500))
k = 0
for idx in range(500):
    for s in SALTS:
        r = rows[k]; k += 1
        assert int(r["idx"]) == idx and r["salt"] == s and int(r["J"]) == int(sp[idx]["J"])
        l16 = int(r["lag2_16m"]); detp = int(r["detp"])
        assert l16 < (1 << 32) and 0 <= detp <= 64
        blob += struct.pack("<IB", l16, detp)
b85 = base64.b85encode(lzma.compress(bytes(blob), preset=9))
open(os.path.join(ROOT, "rows2235.lzma.b85"), "wb").write(b85)
print("primary rows 1500 raw", len(blob), "b85", len(b85), "sha", hashlib.sha256(b85).hexdigest())
ck = sorted(list(csv.DictReader(open(os.path.join(ROOT, "orig118_start0_out.csv"), encoding="utf-8"))), key=lambda x: int(x["idx"]))
assert len(ck) == 118
cblob = bytearray(struct.pack("<8sQ", b"T2235CK1", 118))
for r in ck:
    cblob += struct.pack("<IQQQQQQQQ", int(r["idx"]), int(r["lag2_200k"]), int(r["esc_200k"]), int(r["lag2_4m"]), int(r["esc_4m"]),
                         int(r["lag2_16m"]), int(r["esc_16m"]), int(r["detp"]), int(r["dets"]))
cb85 = base64.b85encode(lzma.compress(bytes(cblob), preset=9))
open(os.path.join(ROOT, "rows_checkpoints_2235.lzma.b85"), "wb").write(cb85)
print("checkpoint rows 118 raw", len(cblob), "b85", len(cb85), "sha", hashlib.sha256(cb85).hexdigest())
