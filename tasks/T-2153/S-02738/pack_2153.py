#!/usr/bin/env python3
"""Pack main_2153.bin (8-byte magic + u64 nrows + byte-per-row flags) into rows_solved_2153.lzma.b85."""
import base64
import hashlib
import json
import lzma
import os
import struct

base_dir = os.path.dirname(os.path.abspath(__file__))
in_path = os.path.join(base_dir, "main_2153.bin")
out_path = os.path.join(base_dir, "rows_solved_2153.lzma.b85")
meta_path = os.path.join(base_dir, "meta2153.json")
curves_path = os.path.join(base_dir, "curves_2099.txt")

with open(in_path, "rb") as f:
    raw = f.read()

magic, nrows = struct.unpack_from("<8sQ", raw, 0)
assert magic == b"T2153B01", f"Bad magic: {magic}"
flags = raw[16:]
assert len(flags) == nrows == 76800, f"Bad length: {len(flags)} vs {nrows}"

n_bytes = (nrows + 7) // 8
bits = bytearray(n_bytes)
solved = 0
for i, fl in enumerate(flags):
    s = fl & 1
    v = (fl >> 1) & 1
    assert s == v, f"Mismatch solved={s} verified={v} at row {i}"
    if s:
        bits[i >> 3] |= 1 << (i & 7)
        solved += 1

payload = struct.pack("<8sQ", b"T2153B01", nrows) + bytes(bits)
comp = lzma.compress(payload, preset=9)
b85 = base64.b85encode(comp)
sha = hashlib.sha256(b85).hexdigest()

with open(out_path, "wb") as f:
    f.write(b85)

with open(curves_path, "rb") as f:
    curves_sha = hashlib.sha256(f.read()).hexdigest()

meta = {
    "task": "T-2153",
    "grid": {
        "cells_k_J_T": [
            [24, 16, 4], [24, 16, 8], [24, 16, 16],
            [28, 16, 1],
            [32, 4, 1],
            [32, 16, 4], [32, 16, 8], [32, 16, 16],
        ],
        "curves_per_k": 20,
        "u": [0.0625, 0.25, 0.5, 1.0, 2.0, 4.0],
        "x_log2_u": [-4, -2, -1, 0, 1, 2],
        "seeds": [2000, 2079],
        "seeds_per_curve": 80,
        "n_per_u": 1600,
        "cap_mult": 20.0,
        "W": 64,
        "rows": 76800,
        "solved_verified": solved,
    },
    "packed": {
        "file": "rows_solved_2153.lzma.b85",
        "bytes": len(b85),
        "sha256": sha,
        "layout": "8s magic T2153B01 + Q rows=76800 + 9600-byte bitstream (LSB-first); order cell_idx 0..7, cidx 0..19, ri 0..5, seed 2000..2079; bit=1 iff solved and verified [n]P=Q",
    },
    "curves_file_sha256": curves_sha,
}
with open(meta_path, "w", encoding="utf-8") as f:
    json.dump(meta, f, indent=2)

print(f"Packed {nrows} rows ({solved} solved & verified) -> {len(b85)} bytes, sha256={sha}")
