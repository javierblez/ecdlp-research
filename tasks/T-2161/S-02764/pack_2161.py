#!/usr/bin/env python3
"""Pack main_2161.bin (magic T2161B01 + u64 86400 + byte flags) into rows_solved_2161.lzma.b85."""
import base64
import hashlib
import json
import lzma
import os
import struct

base_dir = os.path.dirname(os.path.abspath(__file__))
in_path = os.path.join(base_dir, "main_2161.bin")
out_path = os.path.join(base_dir, "rows_solved_2161.lzma.b85")
meta_path = os.path.join(base_dir, "meta2161.json")
curves_path = os.path.join(base_dir, "curves_2099.txt")

with open(in_path, "rb") as f:
    raw = f.read()

magic, nrows = struct.unpack_from("<8sQ", raw, 0)
assert magic == b"T2161B01", f"Bad magic: {magic}"
flags = raw[16:]
assert len(flags) == nrows == 86400, f"Bad length: {len(flags)} vs {nrows}"

bits = bytearray((nrows + 7) // 8)
solved = 0
for i, fl in enumerate(flags):
    s = fl & 1
    v = (fl >> 1) & 1
    assert s == v, f"Mismatch solved={s} verified={v} at row {i}"
    if s:
        bits[i >> 3] |= 1 << (i & 7)
        solved += 1

payload = struct.pack("<8sQ", b"T2161B01", nrows) + bytes(bits)
comp = lzma.compress(payload, preset=9)
b85 = base64.b85encode(comp)
sha = hashlib.sha256(b85).hexdigest()

with open(out_path, "wb") as f:
    f.write(b85)
with open(curves_path, "rb") as f:
    curves_sha = hashlib.sha256(f.read()).hexdigest()

meta = {
    "task": "T-2161",
    "grid": {
        "k": [24, 28, 32],
        "curves_per_k": 20,
        "J": [1, 4, 16],
        "T": [1, 4, 8, 16],
        "u": [0.0625, 0.25, 0.5, 1.0, 2.0, 4.0],
        "x_log2_u": [-4, -2, -1, 0, 1, 2],
        "seeds": [2000, 2019],
        "seeds_per_curve": 20,
        "n_per_u": 400,
        "cap_mult": 20.0,
        "W": 64,
        "rows": 86400,
        "solved_verified": solved,
    },
    "packed": {
        "file": "rows_solved_2161.lzma.b85",
        "bytes": len(b85),
        "sha256": sha,
        "layout": "8s magic T2161B01 + Q rows=86400 + 10800-byte bitstream (LSB-first); order cell_idx 0..35 (k asc, J asc, T asc), cidx 0..19, ri 0..5, seed 2000..2019; bit=1 iff solved and verified [n]P=Q",
    },
    "curves_file_sha256": curves_sha,
}
with open(meta_path, "w", encoding="utf-8") as f:
    json.dump(meta, f, indent=2)

print(f"Packed {nrows} rows ({solved} solved & verified) -> {len(b85)} bytes, sha256={sha}")
