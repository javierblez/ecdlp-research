#!/usr/bin/env python3
"""Pack T-2159 primary rows (300 specs x 3 salts = 900) and checkpoint rows."""
import base64, csv, lzma, os, struct, hashlib
R = r"ecdlp_work\T-2159"
ALTS = ["start0", "salt215", "salt216"]
rows = list(csv.DictReader(open(os.path.join(R, "rows2159.csv"))))
assert len(rows) == 900
# order check: idx asc, salt in ALTS
k = 0
for idx in range(300):
    for s in ALTS:
        r = rows[k]; k += 1
        assert int(r["idx"]) == idx and r["salt"] == s, (k, r["idx"], r["salt"])
blob = bytearray(struct.pack("<8sQ", b"T2159B01", 900))
for r in rows:
    l4 = int(r["lag2_4m"]); l8 = int(r["lag2_8m"]); l16 = int(r["lag2_16m"])
    detp = int(r["detp"]); dets = int(r["dets"])
    assert detp <= 64 and dets < (1 << 32) and l16 < (1 << 32)
    blob += struct.pack("<IIIBI", l4, l8, l16, detp, dets)
comp = lzma.compress(bytes(blob), preset=9); b85 = base64.b85encode(comp)
open(os.path.join(R, "rows2159.lzma.b85"), "wb").write(b85)
print("primary rows", 900, "raw", len(blob), "lzma", len(comp), "b85", len(b85), "sha", hashlib.sha256(b85).hexdigest())
# checkpoint rows
ck = list(csv.DictReader(open(os.path.join(R, "orig118_start0_out.csv"))))
assert len(ck) == 118
cblob = bytearray(struct.pack("<8sQ", b"T2159CK1", 118))
for r in sorted(ck, key=lambda x: int(x["idx"])):
    cblob += struct.pack("<IQQQQQQQQ", int(r["idx"]), int(r["lag2_200k"]), int(r["esc_200k"]), int(r["lag2_4m"]), int(r["esc_4m"]),
                         int(r["lag2_16m"]), int(r["esc_16m"]), int(r["detp"]), int(r["dets"]))
ccomp = lzma.compress(bytes(cblob), preset=9); cb85 = base64.b85encode(ccomp)
open(os.path.join(R, "rows_checkpoints_2159.lzma.b85"), "wb").write(cb85)
print("checkpoint rows", 118, "raw", len(cblob), "b85", len(cb85), "sha", hashlib.sha256(cb85).hexdigest())
