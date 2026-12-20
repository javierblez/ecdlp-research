#!/usr/bin/env python3
"""
Run T-2366 fresh prospective campaign:
- 10 fresh primes strictly above 268435700 (> 2^28, disjoint from S-02974)
- 200 fresh instances per prime -> 2,000 seed-paired instances per (J, DB) cell
- J in {16, 32, 64, 256}, DB in {4, 6, 8, 10, 12}, W = 16
- 40,000 pairs = 80,000 primary solves (cap=8*sqrt(r)), plus uncensored arm (cap=64*sqrt(r))
  for every primary-trapped run.
- Packs compact per-solve records to data_t2366.lzma.b85.
"""
import base64
import json
import lzma
import math
import random
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEED_BASE = 23660000
N_PER_PRIME = 150
JS = [16, 32, 64, 256]
DBS = [4, 6, 8, 10, 12]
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
    cand = 268435701  # > 2^28 + 244, strictly above S-02974's max prime 268435631
    while len(primes) < 10:
        if is_prime(cand):
            primes.append(cand)
        cand += 2
    print("Fresh primes (> 2^28, disjoint from S-02974):", primes)

    # Generate 200 fresh deterministic (n, seed) instances per prime
    instances = []  # list of (p_idx, inst_idx, r, n, seed)
    for ci, r in enumerate(primes):
        rng = random.Random(SEED_BASE + ci)
        for ii in range(N_PER_PRIME):
            n = rng.randrange(2, r - 2)
            seed = rng.getrandbits(64)
            instances.append((ci, ii, r, n, seed))

    # Write 80,000 primary jobs (cap_mult = 8)
    jobs_path = HERE / "jobs_primary.tsv"
    with jobs_path.open("w", encoding="utf-8") as f:
        cell_idx = 0
        for J in JS:
            for db in DBS:
                for (ci, ii, r, n, seed) in instances:
                    for mode in (0, 1):
                        f.write(f"{cell_idx}\t{ci}\t{ii}\t{J}\t{db}\t{mode}\t{r}\t{n}\t{seed}\t8\n")
                cell_idx += 1

    out_primary = HERE / "out_primary.tsv"
    subprocess.run([str(HERE / "t2366_engine"), str(jobs_path), "10", str(out_primary)], check=True)

    # Parse primary results and queue uncensored (cap_mult=64) for any trapped runs
    # Store compact per-cell rows: for each cell (20 cells), 2000 pairs
    # Format per row: [p_steps, n_steps, p_lag2, n_lag2, p_lag3, n_lag3, p_lag4, n_lag4, p_cap, n_cap, p_trap, n_trap]
    # Also verify k_ok == 1 for EVERY solved run!
    by_key = {}
    trapped_jobs = []
    inst_map = {(ci, ii): (r, n, seed) for (ci, ii, r, n, seed) in instances}
    with out_primary.open("r", encoding="utf-8") as f:
        for line in f:
            parts = [int(x) for x in line.strip().split("\t")]
            cell_idx, ci, ii, J, db, mode = parts[0:6]
            steps, dps, useless, lag2, lag3, lag4, capped, trapped, found, k_ok = parts[6:16]
            if found == 1:
                assert k_ok == 1, f"k != n at {(cell_idx, ci, ii, J, db, mode)}"
            else:
                r, n, seed = inst_map[(ci, ii)]
                trapped_jobs.append((cell_idx, ci, ii, J, db, mode, r, n, seed))
            by_key[(cell_idx, ci, ii, mode)] = (steps, dps, useless, lag2, lag3, lag4, capped, trapped, found, k_ok)

    print(f"Primary trapped runs (cap=8*sqrt(r)): {len(trapped_jobs)} / 80,000")

    uncensored_map = {}
    if trapped_jobs:
        jobs_unc = HERE / "jobs_uncensored.tsv"
        with jobs_unc.open("w", encoding="utf-8") as f:
            for (cell_idx, ci, ii, J, db, mode, r, n, seed) in trapped_jobs:
                f.write(f"{cell_idx}\t{ci}\t{ii}\t{J}\t{db}\t{mode}\t{r}\t{n}\t{seed}\t64\n")
        out_unc = HERE / "out_uncensored.tsv"
        subprocess.run([str(HERE / "t2366_engine"), str(jobs_unc), "10", str(out_unc)], check=True)
        with out_unc.open("r", encoding="utf-8") as f:
            for line in f:
                parts = [int(x) for x in line.strip().split("\t")]
                cell_idx, ci, ii, J, db, mode = parts[0:6]
                steps, dps, useless, lag2, lag3, lag4, capped, trapped, found, k_ok = parts[6:16]
                if found == 1:
                    assert k_ok == 1
                uncensored_map[f"{cell_idx}:{ci}:{ii}:{mode}"] = [steps, lag2, lag3, lag4, capped, trapped, found, k_ok]

    # Pack lossless byte-plane binary columns + JSON header for compact artifact (<200 KB)
    buf = bytearray()
    cell_idx = 0
    for J in JS:
        for db in DBS:
            for mode in (0, 1):
                rows = [by_key[(cell_idx, ci, ii, mode)] for ci in range(10) for ii in range(N_PER_PRIME)]
                # steps (uint24 LE, 3 planes), lag2 (uint24 LE, 3 planes), lag3 (uint8), lag4 (uint16 LE, 2 planes), cap_trap (uint8)
                for shift in (0, 8, 16):
                    buf.extend((r[0] >> shift) & 0xFF for r in rows)
                for shift in (0, 8, 16):
                    buf.extend((r[3] >> shift) & 0xFF for r in rows)
                buf.extend(r[4] & 0xFF for r in rows)
                for shift in (0, 8):
                    buf.extend((r[5] >> shift) & 0xFF for r in rows)
                buf.extend(((r[6] << 1) | r[7]) & 0xFF for r in rows)
            cell_idx += 1

    meta = {
        "task": "T-2366",
        "format": "byteplane_v1",
        "primes": primes,
        "seed_base": SEED_BASE,
        "n_per_prime": N_PER_PRIME,
        "W": W,
        "js": JS,
        "dbs": DBS,
        "primary_cap_mult": 8,
        "uncensored_cap_mult": 64,
        "uncensored": uncensored_map,
    }
    meta_bytes = json.dumps(meta, separators=(",", ":")).encode("utf-8")
    blob = len(meta_bytes).to_bytes(4, "little") + meta_bytes + bytes(buf)
    comp = lzma.compress(blob, preset=9)
    b85 = base64.b85encode(comp).decode("ascii")
    lines = [b85[i:i + 100] for i in range(0, len(b85), 100)]
    out_b85 = HERE / "data_t2366.lzma.b85"
    out_b85.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Packed data_t2366.lzma.b85: blob={len(blob)} -> lzma={len(comp)} -> b85={out_b85.stat().st_size} bytes")


if __name__ == "__main__":
    main()
