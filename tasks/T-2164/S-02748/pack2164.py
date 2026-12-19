#!/usr/bin/env python3
"""Pack T-2164 fresh rows (500 specs x 3 salts = 1500): lag2_16m u32 + detp u8 per row."""
import base64, csv, hashlib, lzma, os, struct
R = r"ecdlp_work\T-2164"
SALTS = ["start0", "salt215", "salt216"]
rows = list(csv.DictReader(open(os.path.join(R, "rows2164.csv"))))
assert len(rows) == 1500
sp = list(csv.DictReader(open(os.path.join(R, "specs2164.tsv"))))
assert len(sp) == 500
k = 0
for idx in range(500):
    for s in SALTS:
        r = rows[k]; k += 1
        assert int(r["idx"]) == idx and r["salt"] == s, (k, r["idx"], r["salt"])
        assert int(r["J"]) == int(sp[idx]["J"]) and int(r["curve"]) == int(sp[idx]["curve"]) and int(r["table"]) == int(sp[idx]["table"])
blob = bytearray(struct.pack("<8sQ", b"T2164D01", 1500))
nz = 0
for r in rows:
    l16 = int(r["lag2_16m"]); detp = int(r["detp"])
    assert l16 < (1 << 32) and 0 <= detp <= 64
    if detp: nz += 1
    blob += struct.pack("<IB", l16, detp)
comp = lzma.compress(bytes(blob), preset=9); b85 = base64.b85encode(comp)
open(os.path.join(R, "rows2164.lzma.b85"), "wb").write(b85)
print("rows", 1500, "raw", len(blob), "lzma", len(comp), "b85", len(b85), "flagged", nz, "sha", hashlib.sha256(b85).hexdigest())
