#!/usr/bin/env python3
"""Pack T-2099 solved/verified outcomes (86,400 rows) into a compact bitstream (lzma+b85)."""
import base64, csv, hashlib, lzma, os, struct

ROOT = r"ecdlp_work\T-2099"
Js = [1, 4, 16]; Ts = [1, 4, 8, 16]; SEEDS = list(range(1000, 1020))
bits = bytearray((86400 + 7) // 8)
n = 0; solved = 0; verified = 0; bad = 0
for J in Js:
    for T in Ts:
        rows = list(csv.DictReader(open(os.path.join(ROOT, "rows", "rows_J%d_T%d.tsv" % (J, T))), delimiter="\t"))
        assert len(rows) == 7200, (J, T, len(rows))
        x = 0
        for g in range(60):
            for ri in range(6):
                for si in SEEDS:
                    r = rows[x]; x += 1
                    assert int(r["gid"]) == g and int(r["ri"]) == ri and int(r["seed"]) == si and int(r["arm"]) == 1
                    sv = int(r["solved"]); vf = int(r["verified"])
                    if sv != vf: bad += 1
                    if sv:
                        bits[n >> 3] |= 1 << (n & 7); solved += 1
                    verified += vf
                    n += 1
        assert x == 7200
assert n == 86400 and bad == 0
blob = struct.pack("<8sQ", b"T2099B01", n) + bytes(bits)
comp = lzma.compress(blob, preset=9)
b85 = base64.b85encode(comp)
out = os.path.join(ROOT, "rows_solved_2099.lzma.b85")
open(out, "wb").write(b85)
print("rows", n, "solved", solved, "verified", verified, "bad", bad, "raw", len(blob), "lzma", len(comp), "b85", len(b85), "sha256", hashlib.sha256(b85).hexdigest())
