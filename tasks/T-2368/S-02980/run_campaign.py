#!/usr/bin/env python3
"""Run T-2368 4-mode lag-2 escape & merge-preservation campaign (J in {16, 32}, DB in {4, 6, 8, 10})."""
import base64
import json
import lzma
import math
import random
import struct
import subprocess
import time
from pathlib import Path

WORK = Path("/home/rou/src/ecdlp/work/t2368")
ENGINE = WORK / "t2368_engine"
SEED_BASE = 23680000
N_PRIMES = 10
N_PER_PRIME = 150  # 1,500 fresh pairs per (J, DB) -> 12,000 quadruples = 48,000 primary solves
JS = [16, 32]
DBS = [4, 6, 8, 10]
MODES = [0, 1, 2, 3]  # 0=plain, 1=neg+1, 2=neg+J/2, 3=neg+hash(rep,ctr)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def first_primes_above(start: int, count: int) -> list:
    out = []
    x = start + 1 if start % 2 == 0 else start + 2
    while len(out) < count:
        if is_prime(x):
            out.append(x)
        x += 2
    return out


def run_engine(jobs: list, threads: int = 16):
    inp = "\n".join(
        f"{ci} {ti} {r} {n} {seed} {j} {db} {mode} {cap_mult}"
        for (ci, ti, r, n, seed, j, db, mode, cap_mult) in jobs
    )
    t0 = time.perf_counter()
    res = subprocess.run([str(ENGINE), str(threads)], input=inp, capture_output=True, text=True, check=True)
    dt = time.perf_counter() - t0
    rows = [[int(x) for x in line.split()] for line in res.stdout.strip().splitlines()]
    assert len(rows) == len(jobs)
    return rows, dt


def main():
    # Fresh 10 primes strictly above 268,436,000 (disjoint from T-2354, T-2363, T-2366)
    primes = first_primes_above(268436000, N_PRIMES)
    print("Fresh 28-bit primes (10):", primes)
    insts = []
    for ci, r in enumerate(primes):
        rng = random.Random(SEED_BASE + ci)
        for ti in range(N_PER_PRIME):
            n = rng.randrange(1, r - 1)
            seed = rng.randrange(1 << 62)
            insts.append((ci, ti, r, n, seed))

    jobs = []
    for j in JS:
        for db in DBS:
            for (ci, ti, r, n, seed) in insts:
                for m in MODES:
                    jobs.append((ci, ti, r, n, seed, j, db, m, 8.0))

    rows, dt = run_engine(jobs, threads=16)
    tot_steps = sum(r[5] for r in rows)
    print(f"Ran {len(rows)} primary solves ({tot_steps/1e9:.3f}B steps) in {dt:.2f} s ({tot_steps/dt/1e6:.1f} M steps/s)")

    # Pack compact per-solve arrays per (J, DB, mode): [steps, lag2, lag3, lag4, capped, flags]
    # where flags = trapped | (k_ok << 1)
    cells = {f"{j}_{db}_{m}": [None] * len(insts) for j in JS for db in DBS for m in MODES}
    full_map = {}
    trapped_jobs = []
    trapped_meta = []

    for row in rows:
        ci, ti, j, db, mode, steps, dps, useless, lag2, lag3, lag4, capped, trapped, found, k_ok = row
        pidx = ci * N_PER_PRIME + ti
        full_map[(j, db, mode, pidx)] = row
        if found:
            assert k_ok == 1, f"k_ok failed: {row}"
        flags = trapped | (k_ok << 1)
        cells[f"{j}_{db}_{mode}"][pidx] = [steps, lag2, lag3, lag4, capped, flags]
        if trapped:
            _, _, r, n, seed = insts[pidx]
            trapped_jobs.append((ci, ti, r, n, seed, j, db, mode, 64.0))
            trapped_meta.append((j, db, mode, pidx))

    # Uncensored sensitivity arm (cap = 64*sqrt(r)) on all trapped runs!
    unc_overrides = []
    if trapped_jobs:
        urows, udt = run_engine(trapped_jobs, threads=16)
        still_t = sum(u[12] for u in urows)
        print(f"Resolved {len(urows)} trapped runs at cap=64*sqrt(r) in {udt:.2f} s (still trapped={still_t})")
        for (j, db, mode, pidx), urow in zip(trapped_meta, urows):
            if urow[13]:
                assert urow[14] == 1
            unc_overrides.append([j, db, mode, pidx, urow[5], urow[11], urow[12], urow[14]])

    # 32 live replay checks: all 8 (J, DB) cells x all 4 modes!
    replay_checks = []
    for ji, j in enumerate(JS):
        for dbi, db in enumerate(DBS):
            ci = (ji * 4 + dbi) % N_PRIMES
            ti = 0
            pidx = ci * N_PER_PRIME + ti
            for m in MODES:
                replay_checks.append(full_map[(j, db, m, pidx)])

    buf = bytearray()
    for j in JS:
        for db in DBS:
            for m in MODES:
                arr = cells[f"{j}_{db}_{m}"]
                buf.extend(struct.pack(f"<{len(arr)}I", *(x[0] for x in arr)))
                buf.extend(struct.pack(f"<{len(arr)}I", *(x[1] for x in arr)))
                buf.extend(struct.pack(f"<{len(arr)}H", *(x[2] for x in arr)))
                buf.extend(struct.pack(f"<{len(arr)}I", *(x[3] for x in arr)))
                buf.extend(struct.pack(f"<{len(arr)}B", *(x[4] for x in arr)))
                buf.extend(struct.pack(f"<{len(arr)}B", *(x[5] for x in arr)))

    meta = {
        "task": "T-2368",
        "primes": primes,
        "seed_base": SEED_BASE,
        "n_per_prime": N_PER_PRIME,
        "W": 16,
        "js": JS,
        "dbs": DBS,
        "modes": {"0": "plain", "1": "neg_p1", "2": "neg_half", "3": "neg_ctr"},
        "cap_mult_primary": 8,
        "cap_mult_uncensored": 64,
        "uncensored_overrides": unc_overrides,
        "replay_checks": replay_checks,
    }
    meta_b = json.dumps(meta, separators=(",", ":")).encode("utf-8")
    blob = struct.pack("<I", len(meta_b)) + meta_b + bytes(buf)
    packed = base64.b85encode(lzma.compress(blob, preset=9))
    data_path = WORK / "data_t2368.lzma.b85"
    data_path.write_bytes(packed + b"\n")
    print(f"Wrote {data_path}: raw={len(blob)} B -> packed={len(packed)+1} B")

    unc_map = {(u[0], u[1], u[2], u[3]): u for u in unc_overrides}
    for j in JS:
        print(f"\n=== J = {j} ===")
        for db in DBS:
            p0 = cells[f"{j}_{db}_0"]
            mp0 = sum(x[0] for x in p0) / len(p0)
            p0_u = sum(unc_map[(j, db, 0, i)][4] if (j, db, 0, i) in unc_map else x[0] for i, x in enumerate(p0)) / len(p0)
            print(f"  DB={db:2d} (plain={mp0:7.1f}):")
            for m, name in [(0, "plain   "), (1, "m1(+1)  "), (2, "m2(+J/2)"), (3, "m3(ctr) ")]:
                arr = cells[f"{j}_{db}_{m}"]
                ms = sum(x[0] for x in arr) / len(arr)
                l2 = sum(x[1] for x in arr) / len(arr)
                l3 = sum(x[2] for x in arr) / len(arr)
                l4 = sum(x[3] for x in arr) / len(arr)
                tr = sum(x[5] & 1 for x in arr)
                cp = sum(1 for x in arr if x[4] > 0)
                ms_u = sum(unc_map[(j, db, m, i)][4] if (j, db, m, i) in unc_map else x[0] for i, x in enumerate(arr)) / len(arr)
                theo_m3 = f" (theo {(0.5 * (1 + (1 << db) / (2.0 * j)))**0.5:.3f})" if m == 3 else ""
                print(
                    f"    {name}: steps={ms:8.1f} rat={ms/mp0:.4f} (unc {ms_u/p0_u:.4f}{theo_m3}) | "
                    f"trap={tr:4d} ({100*tr/len(arr):5.2f}%) cap={cp:2d} | lag2/3/4={l2:7.1f}/{l3:5.1f}/{l4:6.1f}"
                )


if __name__ == "__main__":
    main()
