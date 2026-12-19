#!/usr/bin/env python3
"""Pack T-2195 fresh k=32, J=1, T=8, seeds 3000..3079 solved/verified outcomes into a bitstream.
Order: cidx 0..19, ri 0..5, seed 3000..3079; bit=1 iff solved and verified [n]P=Q."""
import base64, csv, hashlib, lzma, os, struct

ROOT = os.path.dirname(os.path.abspath(__file__))
rows = list(csv.DictReader(open(os.path.join(ROOT, "rows2195.tsv"), encoding="utf-8"), delimiter="\t"))
assert len(rows) == 9600, len(rows)
# Build lookup by key (cidx, ri, seed)
by = {}
for r in rows:
    assert int(r["k"]) == 32 and int(r["arm"]) == 1
    cidx = int(r["cidx"]); ri = int(r["ri"]); seed = int(r["seed"])
    sv = int(r["solved"]); vf = int(r["verified"])
    assert sv == vf, (cidx, ri, seed, sv, vf)
    key = (cidx, ri, seed)
    assert key not in by
    by[key] = sv
assert len(by) == 9600
bits = bytearray((9600 + 7) // 8)
n = 0; solved = 0
for cidx in range(20):
    for ri in range(6):
        for seed in range(3000, 3080):
            sv = by[(cidx, ri, seed)]
            if sv:
                bits[n >> 3] |= 1 << (n & 7); solved += 1
            n += 1
assert n == 9600
blob = struct.pack("<8sQ", b"T2195B01", n) + bytes(bits)
comp = lzma.compress(blob, preset=9)
b85 = base64.b85encode(comp)
out = os.path.join(ROOT, "rows_solved_2195.lzma.b85")
open(out, "wb").write(b85)
print("rows", n, "solved_verified", solved, "raw", len(blob), "lzma", len(comp), "b85", len(b85), "sha256", hashlib.sha256(b85).hexdigest())
