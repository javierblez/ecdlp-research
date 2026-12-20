#!/usr/bin/env python3
"""
Campaign runner for T-2370:
- 10 fresh primes strictly above 268,436,000 (> 2^28, disjoint from S-02974 & S-02978)
- 150 fresh deterministic (n, seed) instances per prime -> 1,500 pairs per (J, DB) cell
- J in {16, 32, 64}, DB in {4, 10}, W = 16, 5 modes {plain, m1, m4, m5, m6} = 45,000 solves
- Runs on 3 threads with nice -n 15 and packs lossless byte-plane binary data_t2370.lzma.b85.
"""
import base64
import json
import lzma
import math
import random
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEED_BASE = 23700000
N_PER_PRIME = 150
JS = [16, 32, 64]
DBS = [4, 10]
MODES = ["plain", "m1", "m4", "m5", "m6"]
W = 16


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def main():
    primes = []
    cand = 268436001
    while len(primes) < 10:
        if is_prime(cand):
            primes.append(cand)
        cand += 2
    print("Fresh primes (> 268436000):", primes)

    instances = []
    for ci, r in enumerate(primes):
        rng = random.Random(SEED_BASE + ci)
        for ii in range(N_PER_PRIME):
            n = rng.randrange(2, r - 2)
            seed = rng.getrandbits(64)
            instances.append((ci, ii, r, n, seed))

    jobs_p = HERE / "jobs.tsv"
    with jobs_p.open("w", encoding="utf-8") as f:
        cidx = 0
        for J in JS:
            for db in DBS:
                for (ci, ii, r, n, seed) in instances:
                    for mode in range(5):
                        f.write(f"{cidx}\t{ci}\t{ii}\t{J}\t{db}\t{mode}\t{r}\t{n}\t{seed}\t8\n")
                cidx += 1

    out_p = HERE / "out.tsv"
    subprocess.run(["nice", "-n", "15", str(HERE / "t2370_engine"), str(jobs_p), "3", str(out_p)], check=True)

    by_key = {}
    with out_p.open("r", encoding="utf-8") as f:
        for line in f:
            p = [int(x) for x in line.strip().split("\t")]
            cidx, ci, ii, J, db, mode = p[0:6]
            steps, dps, useless, l2, l3, l4, cap, trap, found, k_ok = p[6:16]
            if found == 1:
                assert k_ok == 1, f"k != n at {(cidx, ci, ii, mode)}"
            by_key[(cidx, ci, ii, mode)] = (steps, l2, l3, l4, cap, trap)

    # Lossless byte-plane binary packing
    buf = bytearray()
    cidx = 0
    for J in JS:
        for db in DBS:
            for mode in range(5):
                rows = [by_key[(cidx, ci, ii, mode)] for ci in range(10) for ii in range(N_PER_PRIME)]
                for shift in (0, 8, 16):
                    buf.extend((r[0] >> shift) & 0xFF for r in rows)
                for shift in (0, 8, 16):
                    buf.extend((r[1] >> shift) & 0xFF for r in rows)
                buf.extend(r[2] & 0xFF for r in rows)
                for shift in (0, 8):
                    buf.extend((r[3] >> shift) & 0xFF for r in rows)
                buf.extend(((r[4] << 1) | r[5]) & 0xFF for r in rows)
            cidx += 1

    meta = {
        "task": "T-2370",
        "format": "byteplane_v1",
        "primes": primes,
        "seed_base": SEED_BASE,
        "n_per_prime": N_PER_PRIME,
        "W": W,
        "js": JS,
        "dbs": DBS,
        "modes": MODES,
        "cap_mult": 8,
    }
    meta_bytes = json.dumps(meta, separators=(",", ":")).encode("utf-8")
    blob = len(meta_bytes).to_bytes(4, "little") + meta_bytes + bytes(buf)
    comp = lzma.compress(blob, preset=9)
    b85 = base64.b85encode(comp).decode("ascii")
    lines = [b85[i:i + 100] for i in range(0, len(b85), 100)]
    out_b85 = HERE / "data_t2370.lzma.b85"
    out_b85.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Packed data_t2370.lzma.b85: blob={len(blob)} -> lzma={len(comp)} -> b85={out_b85.stat().st_size} bytes")


if __name__ == "__main__":
    main()
