#!/usr/bin/env python3
"""Run T-2363 28-bit walker-count scaling sweep (W in {4, 16, 64}, DB in {4, 6, 8, 10, 12})."""
import base64
import json
import lzma
import math
import random
import subprocess
import time
from pathlib import Path

WORK = Path("/home/rou/src/ecdlp/work/t2363")
ENGINE = WORK / "t2363_engine"
SEED_BASE = 23630000
N_PRIMES = 10
N_PER_PRIME = 200  # 2,000 fresh pairs per (W, DB) -> 30,000 pairs = 60,000 primary solves
WS = [4, 16, 64]
DBS = [4, 6, 8, 10, 12]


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
        f"{ci} {ti} {r} {n} {seed} {w} {db} {mode} {cap_mult}"
        for (ci, ti, r, n, seed, w, db, mode, cap_mult) in jobs
    )
    t0 = time.perf_counter()
    res = subprocess.run(
        [str(ENGINE), str(threads)],
        input=inp,
        capture_output=True,
        text=True,
        check=True,
    )
    dt = time.perf_counter() - t0
    rows = [[int(x) for x in line.split()] for line in res.stdout.strip().splitlines()]
    assert len(rows) == len(jobs)
    return rows, dt


def ols_fit(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    c = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    base = my - c * mx
    resid = [y - (base + c * x) for x, y in zip(xs, ys)]
    return base, c, resid


def main():
    primes = first_primes_above(1 << 28, N_PRIMES)
    print("28-bit primes (10):", primes)
    insts = []
    for ci, r in enumerate(primes):
        rng = random.Random(SEED_BASE + ci)
        for ti in range(N_PER_PRIME):
            n = rng.randrange(1, r - 1)
            seed = rng.randrange(1 << 62)
            insts.append((ci, ti, r, n, seed))

    jobs = []
    for w in WS:
        for db in DBS:
            for (ci, ti, r, n, seed) in insts:
                jobs.append((ci, ti, r, n, seed, w, db, 0, 8.0))
                jobs.append((ci, ti, r, n, seed, w, db, 1, 8.0))

    rows, dt = run_engine(jobs, threads=16)
    tot_steps = sum(r[5] for r in rows)
    print(f"Ran {len(rows)} primary solves ({tot_steps/1e9:.3f}B steps) in {dt:.2f} s ({tot_steps/dt/1e6:.1f} M steps/s)")

    pairs_by_w_db = {f"{w}_{db}": [None] * len(insts) for w in WS for db in DBS}
    full_map = {}
    trapped_jobs = []
    trapped_meta = []

    for row in rows:
        ci, ti, w, db, mode, steps, dps, useless, lag2, lag3, lag4, capped, trapped, found, k_ok = row
        pidx = ci * N_PER_PRIME + ti
        full_map[(w, db, pidx, mode)] = row
        if found:
            assert k_ok == 1, f"k_ok failed: {row}"
        if trapped:
            _, _, r, n, seed = insts[pidx]
            trapped_jobs.append((ci, ti, r, n, seed, w, db, mode, 64.0))
            trapped_meta.append((w, db, pidx, mode))

    for w in WS:
        for db in DBS:
            arr = pairs_by_w_db[f"{w}_{db}"]
            for pidx in range(len(insts)):
                rp = full_map[(w, db, pidx, 0)]
                rn = full_map[(w, db, pidx, 1)]
                # [steps_p, steps_n, cap_p, cap_n, flags] where flags = trap_p | (trap_n<<1) | (kok_p<<2) | (kok_n<<3)
                flags = rp[12] | (rn[12] << 1) | (rp[14] << 2) | (rn[14] << 3)
                arr[pidx] = [rp[5], rn[5], rp[11], rn[11], flags]

    unc_overrides = []
    if trapped_jobs:
        urows, udt = run_engine(trapped_jobs, threads=16)
        print(f"Resolved {len(urows)} global-cap-trapped runs at cap=64*sqrt(r) in {udt:.2f} s (still trapped={sum(u[12] for u in urows)})")
        for (w, db, pidx, mode), urow in zip(trapped_meta, urows):
            if urow[13]:
                assert urow[14] == 1
            unc_overrides.append([w, db, pidx, mode, urow[5], urow[11], urow[12], urow[14]])

    # Select 30 live replay checks: 1 pair (2 modes) per (W, DB) cell covering all 10 primes + 1 W=4 capped replay!
    replay_checks = []
    for wi, w in enumerate(WS):
        for dbi, db in enumerate(DBS):
            ci = (wi * 5 + dbi) % N_PRIMES
            ti = 0
            pidx = ci * N_PER_PRIME + ti
            for mode in (0, 1):
                replay_checks.append(full_map[(w, db, pidx, mode)])

    ship = {
        "task": "T-2363",
        "primes": primes,
        "seed_base": SEED_BASE,
        "n_per_prime": N_PER_PRIME,
        "J": 256,
        "ws": WS,
        "dbs": DBS,
        "cap_mult_primary": 8,
        "cap_mult_uncensored": 64,
        "pairs": pairs_by_w_db,
        "uncensored_overrides": unc_overrides,
        "replay_checks": replay_checks,
    }
    raw_json = json.dumps(ship, separators=(",", ":")).encode("utf-8")
    packed = base64.b85encode(lzma.compress(raw_json, preset=6))
    data_path = WORK / "data_t2363.lzma.b85"
    data_path.write_bytes(packed + b"\n")
    print(f"Wrote {data_path}: raw={len(raw_json)} B -> packed={len(packed)+1} B")

    unc_map = {(u[0], u[1], u[2], u[3]): u for u in unc_overrides}
    rng_b = random.Random(2363)
    fits = {}
    fits_u = {}
    xs = [1 << db for db in DBS]

    for w in WS:
        print(f"\n=== W = {w} ===")
        mps, mns, mps_u, mns_u = [], [], [], []
        for db in DBS:
            ps = pairs_by_w_db[f"{w}_{db}"]
            mp = sum(p[0] for p in ps) / len(ps)
            mn = sum(p[1] for p in ps) / len(ps)
            mps.append(mp); mns.append(mn)
            tp = sum(p[4] & 1 for p in ps); tn = sum((p[4] >> 1) & 1 for p in ps)
            cp = sum(1 for p in ps if p[2] > 0); cn = sum(1 for p in ps if p[3] > 0)
            cp_tot = sum(p[2] for p in ps); cn_tot = sum(p[3] for p in ps)
            sp_u = sum(unc_map[(w, db, i, 0)][4] if (w, db, i, 0) in unc_map else p[0] for i, p in enumerate(ps)) / len(ps)
            sn_u = sum(unc_map[(w, db, i, 1)][4] if (w, db, i, 1) in unc_map else p[1] for i, p in enumerate(ps)) / len(ps)
            mps_u.append(sp_u); mns_u.append(sn_u)
            boots = []
            for _ in range(1000):
                b0 = b1 = 0
                for _ in range(len(ps)):
                    p = ps[rng_b.randrange(len(ps))]
                    b0 += p[0]; b1 += p[1]
                boots.append(b1 / b0)
            boots.sort()
            print(f"  DB={db:2d}: plain={mp:7.1f} neg={mn:7.1f} ratio={mn/mp:.4f} [{boots[25]:.4f},{boots[975]:.4f}] | trap={tp:3d}/{tn:3d} cap_runs={cp:3d}/{cn:3d} (ev={cp_tot}/{cn_tot}) | unc_rat={sn_u/sp_u:.4f}")
        bp, cp_f, rp = ols_fit(xs, mps)
        bn, cn_f, rn = ols_fit(xs, mns)
        bpu, cpu, _ = ols_fit(xs, mps_u)
        bnu, cnu, _ = ols_fit(xs, mns_u)
        fits[w] = (bp, cp_f, bn, cn_f)
        fits_u[w] = (bpu, cpu, bnu, cnu)
        print(f"  OLS primary:    plain base={bp:7.1f} c={cp_f:.3f} | neg base={bn:7.1f} c={cn_f:.3f} | c_neg/c_plain={cn_f/cp_f:.3f}")
        print(f"  OLS uncensored: plain base={bpu:7.1f} c={cpu:.3f} | neg base={bnu:7.1f} c={cnu:.3f} | c_neg/c_plain={cnu/cpu:.3f}")
        # Local slope DB 4->6
        print(f"  Local slope DB 4->6: plain={(mps[1]-mps[0])/48:.2f}, neg={(mns[1]-mns[0])/48:.2f} (naive W={w})")

    print("\n=== Scaling Summary (W=4 -> W=16 -> W=64) ===")
    for label, fdict in [("Primary (cap=8*sqrt(r))", fits), ("Uncensored (cap=64*sqrt(r))", fits_u)]:
        cp4, cp16, cp64 = fdict[4][1], fdict[16][1], fdict[64][1]
        cn4, cn16, cn64 = fdict[4][3], fdict[16][3], fdict[64][3]
        bp4, bp64 = fdict[4][0], fdict[64][0]
        bn4, bn64 = fdict[4][2], fdict[64][2]
        print(f"  {label}:")
        print(f"    Plain: c={cp4:.3f}/{cp16:.3f}/{cp64:.3f}, c64/c4={cp64/cp4:.3f}, alpha={math.log(cp64/cp4)/math.log(16):.3f}, base64/base4={bp64/bp4:.3f}")
        print(f"    Neg:   c={cn4:.3f}/{cn16:.3f}/{cn64:.3f}, c64/c4={cn64/cn4:.3f}, alpha={math.log(cn64/cn4)/math.log(16):.3f}, base64/base4={bn64/bn4:.3f}")


if __name__ == "__main__":
    main()
