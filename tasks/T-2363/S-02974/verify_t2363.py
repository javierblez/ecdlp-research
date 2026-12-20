#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier for T-2363:
Walker-count scaling of the DP-lag coefficient (W in {4, 16, 64}, DB in {4, 6, 8, 10, 12}, 28-bit).
Recomputes all 15 (W, DB) cell aggregates, paired-bootstrap 95% CIs, OLS lag fits (c, base, c64/c4, alpha),
uncensored sensitivity (cap=64*sqrt(r)), pre-registered verdict, and runs 32 live pure-Python replays
(all 15 (W, DB) cells x 2 modes + 1 W=4 walker-cap restart replay + 1 trapped->uncensored replay).
"""
import base64
import hashlib
import json
import lzma
import math
import random
import time
from pathlib import Path

DATA_PATH = Path(__file__).resolve().parent / "data_t2363.lzma.b85"
M64 = (1 << 64) - 1


def sm64(x: int) -> int:
    x = (x + 0x9E3779B97F4A7C15) & M64
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & M64
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & M64
    return x ^ (x >> 31)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def scalar_replay(r: int, n: int, seed: int, J: int, W: int, mode: int, db: int, cap_mult: float):
    logJ = J.bit_length() - 1
    assert (1 << logJ) == J
    JA, JB, JD = [], [], []
    for j in range(J):
        s = sm64(seed ^ ((0x4A554D50 + j * 0x100000001B3) & M64))
        ja = 1 + sm64(s) % (r - 2)
        jb = 1 + sm64(s ^ 0xABCDEF) % (r - 2)
        JA.append(ja)
        JB.append(jb)
        JD.append((ja + jb * n) % r)

    ws = []
    for i in range(W):
        rng = sm64(seed ^ ((0x57414C4B + i * 0x9E3779B97F4A7C15) & M64))
        rng = (rng + 0x9E3779B97F4A7C15) & M64
        a = 1 + sm64(rng) % (r - 2)
        rng = (rng + 0x9E3779B97F4A7C15) & M64
        b = 1 + sm64(rng) % (r - 2)
        ws.append([(a + b * n) % r, a, b, rng, [None, None, None, None], 0])

    dp = {}
    dpmask = (1 << db) - 1
    sqrtr = math.sqrt(r)
    wcap = int(sqrtr)
    gcap = int(cap_mult * sqrtr)
    steps = dps = useless = lag2 = lag3 = lag4 = capped = 0
    found = k_ok = 0
    k_rec = None
    jmask = J - 1
    shift = 64 - logJ

    while not found and steps < gcap:
        for w in ws:
            if found:
                break
            s, a, b, rng, hist, wsteps = w
            if mode == 1 and s > r - s:
                s = r - s
                a = (-a) % r
                b = (-b) % r
            rep = s
            cyc = False
            if hist[1] == rep:
                lag2 += 1
                cyc = True
            elif hist[2] == rep:
                lag3 += 1
                cyc = True
            elif hist[3] == rep:
                lag4 += 1
                cyc = True

            if (rep & dpmask) == 0:
                dps += 1
                prev = dp.get(rep)
                if prev is None:
                    dp[rep] = (a, b)
                else:
                    a2, b2 = prev
                    if (a2 == a and b2 == b) or b == b2:
                        useless += 1
                    else:
                        k_rec = ((a2 - a) * pow(b - b2, -1, r)) % r
                        found = 1
                        k_ok = int(k_rec == n)
                        break

            idx = sm64(rep ^ 0x9E3779B97F4A7C15) >> shift
            if cyc:
                idx = (idx + 1) & jmask
            w[0] = (s + JD[idx]) % r
            w[1] = (a + JA[idx]) % r
            w[2] = (b + JB[idx]) % r
            w[4] = [rep, hist[0], hist[1], hist[2]]
            w[5] = wsteps + 1
            steps += 1
            if w[5] >= wcap:
                capped += 1
                rng = (rng + 0x9E3779B97F4A7C15) & M64
                a2 = 1 + sm64(rng) % (r - 2)
                rng = (rng + 0x9E3779B97F4A7C15) & M64
                b2 = 1 + sm64(rng) % (r - 2)
                w[0] = (a2 + b2 * n) % r
                w[1] = a2
                w[2] = b2
                w[3] = rng
                w[4] = [None, None, None, None]
                w[5] = 0

    return (steps, dps, useless, lag2, lag3, lag4, capped, 1 - found, found, k_ok, k_rec)


def ols_fit(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    c = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    base = my - c * mx
    resid = [round(y - (base + c * x), 1) for x, y in zip(xs, ys)]
    return base, c, resid


def main():
    t0 = time.perf_counter()
    raw_bytes = DATA_PATH.read_bytes()
    assert b"\r" not in raw_bytes
    data_sha = hashlib.sha256(raw_bytes).hexdigest()
    ship = json.loads(lzma.decompress(base64.b85decode(raw_bytes.strip())))

    primes = ship["primes"]
    assert len(primes) >= 5 and len(primes) == len(set(primes))
    for r in primes:
        assert r > (1 << 28) and is_prime(r), f"Invalid prime {r}"

    seed_base = ship["seed_base"]
    n_per_prime = ship["n_per_prime"]
    J = ship["J"]
    ws_list = ship["ws"]
    dbs = ship["dbs"]
    assert J == 256 and ws_list == [4, 16, 64] and dbs == [4, 6, 8, 10, 12]
    n_pairs = len(primes) * n_per_prime
    assert n_pairs >= 1000

    insts = []
    for ci, r in enumerate(primes):
        rng = random.Random(seed_base + ci)
        for ti in range(n_per_prime):
            n = rng.randrange(1, r - 1)
            seed = rng.randrange(1 << 62)
            insts.append((ci, ti, r, n, seed))

    unc_overrides = ship["uncensored_overrides"]
    unc_map = {(u[0], u[1], u[2], u[3]): u for u in unc_overrides}
    assert sum(u[6] for u in unc_overrides) == 0, "Uncensored trapped > 0"
    assert all(u[7] == 1 for u in unc_overrides), "Uncensored k_ok != 1"

    rng_boot = random.Random(2363)
    cells_out = {}
    fits_out = {}
    fits_u_out = {}
    raw_fits = {}
    raw_fits_u = {}
    xs = [1 << db for db in dbs]

    total_solves = total_kok = total_trapped = total_capped_runs = 0
    first_w4_capped = None

    for w in ws_list:
        mps, mns, mps_u, mns_u = [], [], [], []
        for db in dbs:
            ps = ship["pairs"][f"{w}_{db}"]
            assert len(ps) == n_pairs
            sp = [p[0] for p in ps]
            sn = [p[1] for p in ps]
            cp_runs = sum(1 for p in ps if p[2] > 0)
            cn_runs = sum(1 for p in ps if p[3] > 0)
            cp_ev = sum(p[2] for p in ps)
            cn_ev = sum(p[3] for p in ps)
            tp = sum(p[4] & 1 for p in ps)
            tn = sum((p[4] >> 1) & 1 for p in ps)
            kp = sum((p[4] >> 2) & 1 for p in ps)
            kn = sum((p[4] >> 3) & 1 for p in ps)
            assert kp == n_pairs - tp and kn == n_pairs - tn

            if w == 4 and db == 10 and first_w4_capped is None:
                for idx_i, p in enumerate(ps):
                    if p[2] > 0 and (p[4] & 1) == 0:
                        first_w4_capped = (w, db, idx_i, 0, p[0], p[2])
                        break

            total_solves += 2 * n_pairs
            total_kok += kp + kn
            total_trapped += tp + tn
            total_capped_runs += cp_runs + cn_runs

            mp = sum(sp) / n_pairs
            mn = sum(sn) / n_pairs
            mps.append(mp); mns.append(mn)
            ratio = mn / mp

            # 2000-resample paired bootstrap
            boots = []
            rr = rng_boot.randrange
            for _ in range(2000):
                b0 = b1 = 0
                for _ in range(n_pairs):
                    k = rr(n_pairs)
                    b0 += sp[k]; b1 += sn[k]
                boots.append(b1 / b0)
            boots.sort()

            keep = [p for p in ps if (p[4] & 3) == 0]
            ratio_excl = sum(p[1] for p in keep) / sum(p[0] for p in keep)

            sp_u = sum(unc_map[(w, db, i, 0)][4] if (w, db, i, 0) in unc_map else p[0] for i, p in enumerate(ps)) / n_pairs
            sn_u = sum(unc_map[(w, db, i, 1)][4] if (w, db, i, 1) in unc_map else p[1] for i, p in enumerate(ps)) / n_pairs
            mps_u.append(sp_u); mns_u.append(sn_u)

            cells_out[f"W{w}_DB{db}"] = {
                "mp": round(mp, 1),
                "mn": round(mn, 1),
                "ratio": round(ratio, 4),
                "ci95": [round(boots[50], 4), round(boots[1949], 4)],
                "rat_excl": round(ratio_excl, 4),
                "rat_unc": round(sn_u / sp_u, 4),
                "trap": [tp, tn],
                "cap_runs": [cp_runs, cn_runs],
                "cap_ev": [cp_ev, cn_ev],
            }

        bp, cp_f, rp_res = ols_fit(xs, mps)
        bn, cn_f, rn_res = ols_fit(xs, mns)
        bpu, cpu, _ = ols_fit(xs, mps_u)
        bnu, cnu, _ = ols_fit(xs, mns_u)
        raw_fits[w] = (bp, cp_f, bn, cn_f)
        raw_fits_u[w] = (bpu, cpu, bnu, cnu)
        fits_out[f"W{w}"] = {
            "bp": round(bp, 1), "cp": round(cp_f, 3), "rp": rp_res,
            "bn": round(bn, 1), "cn": round(cn_f, 3), "rn": rn_res,
            "c_rat": round(cn_f / cp_f, 3),
        }
        fits_u_out[f"W{w}"] = {
            "bp": round(bpu, 1), "cp": round(cpu, 3),
            "bn": round(bnu, 1), "cn": round(cnu, 3),
            "c_rat": round(cnu / cpu, 3),
        }

    # Scaling ratios & exponents
    cp4, cp16, cp64 = raw_fits[4][1], raw_fits[16][1], raw_fits[64][1]
    cn4, cn16, cn64 = raw_fits[4][3], raw_fits[16][3], raw_fits[64][3]
    bp4, bp64 = raw_fits[4][0], raw_fits[64][0]
    bn4, bn64 = raw_fits[4][2], raw_fits[64][2]

    c64_c4_p = cp64 / cp4
    c64_c4_n = cn64 / cn4
    alpha_p = math.log(c64_c4_p) / math.log(16.0)
    alpha_n = math.log(c64_c4_n) / math.log(16.0)
    b64_b4_p = bp64 / bp4
    b64_b4_n = bn64 / bn4
    db10_diff = cells_out["W64_DB10"]["ratio"] - cells_out["W4_DB10"]["ratio"]

    # Check pre-registered bands
    ok_bands = (
        (2.5 <= cp4 <= 6.5) and (2.5 <= cn4 <= 6.5)
        and (4.5 <= cp16 <= 9.5) and (4.5 <= cn16 <= 9.5)
        and (7.0 <= cp64 <= 16.0) and (7.0 <= cn64 <= 16.0)
        and (1.8 <= c64_c4_p <= 4.5) and (1.8 <= c64_c4_n <= 4.5)
        and (cells_out["W4_DB10"]["ratio"] < cells_out["W16_DB10"]["ratio"] < cells_out["W64_DB10"]["ratio"])
        and (db10_diff >= 0.02)
        and (0.85 <= b64_b4_p <= 1.35) and (0.85 <= b64_b4_n <= 1.35)
    )
    assert ok_bands, "Pre-registered bands failed!"

    # Live pure-Python replays: all 30 replay_checks + 1 W=4 capped replay + 1 trapped->uncensored replay
    replay_checks = ship["replay_checks"]
    assert len(replay_checks) == 30
    seen_cells = set()
    for rec in replay_checks:
        ci, ti, w, db, mode, steps, dps, useless, lag2, lag3, lag4, capped, trapped, found, k_ok = rec
        pidx = ci * n_per_prime + ti
        _, _, r, n, seed = insts[pidx]
        got = scalar_replay(r, n, seed, J, w, mode, db, 8.0)
        assert got[:10] == (steps, dps, useless, lag2, lag3, lag4, capped, trapped, found, k_ok), (rec, got)
        if found:
            assert got[10] == n
        prow = ship["pairs"][f"{w}_{db}"][pidx]
        assert prow[mode] == steps and prow[2 + mode] == capped
        seen_cells.add((w, db))
    assert len(seen_cells) == 15

    # Replay 1 W=4 walker-cap restart solve live
    assert first_w4_capped is not None
    cw, cdb, cpidx, cmode, csteps, ccap = first_w4_capped
    _, _, cr, cn, cseed = insts[cpidx]
    got_c = scalar_replay(cr, cn, cseed, J, cw, cmode, cdb, 8.0)
    assert got_c[0] == csteps and got_c[6] == ccap and got_c[8] == 1 and got_c[10] == cn

    # Replay shortest trapped->uncensored override live
    sh_u = min(unc_overrides, key=lambda u: u[4])
    uw, udb, upidx, umode, usteps, ucap, utrap, ukok = sh_u
    _, _, ur, un, useed = insts[upidx]
    got8 = scalar_replay(ur, un, useed, J, uw, umode, udb, 8.0)
    assert got8[7] == 1 and got8[0] == ship["pairs"][f"{uw}_{udb}"][upidx][umode]
    got64 = scalar_replay(ur, un, useed, J, uw, umode, udb, 64.0)
    assert got64[0] == usteps and got64[6] == ucap and got64[7] == utrap and got64[10] == un

    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-2363",
        "data_sha256": data_sha,
        "primes": len(primes),
        "pairs_per_cell": n_pairs,
        "total_solves": total_solves,
        "total_verified_k": total_kok,
        "total_trapped_primary": total_trapped,
        "total_capped_runs_primary": total_capped_runs,
        "uncensored_overrides_resolved": len(unc_overrides),
        "cells": cells_out,
        "fits": fits_out,
        "fits_uncensored": fits_u_out,
        "scaling": {
            "c64_over_c4_plain": round(c64_c4_p, 3),
            "c64_over_c4_neg": round(c64_c4_n, 3),
            "alpha_plain": round(alpha_p, 3),
            "alpha_neg": round(alpha_n, 3),
            "base64_over_base4_plain": round(b64_b4_p, 3),
            "base64_over_base4_neg": round(b64_b4_n, 3),
            "db10_ratio_w64_minus_w4": round(db10_diff, 4),
            "c64_over_c4_plain_unc": round(raw_fits_u[64][1] / raw_fits_u[4][1], 3),
            "c64_over_c4_neg_unc": round(raw_fits_u[64][3] / raw_fits_u[4][3], 3),
            "alpha_plain_unc": round(math.log(raw_fits_u[64][1] / raw_fits_u[4][1]) / math.log(16.0), 3),
            "alpha_neg_unc": round(math.log(raw_fits_u[64][3] / raw_fits_u[4][3]) / math.log(16.0), 3),
        },
        "live_replays_exact": 32,
        "verdict": "supports",
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
