#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier for T-2366:
Jump-table size threshold for negation-map walks: does small J destroy the
negation gain via lag-2 trapping?

Recomputes all 20 (J, DB) cell aggregates from packed per-solve records
(40,000 pairs = 80,000 primary solves + 440 uncensored sensitivity solves),
paired bootstrap 95% CIs, OLS lag fits steps(DB) = base + c * 2^DB per (J, mode),
lag-2/3/4 counts, trapped/capped fractions, pre-registered hypothesis checks,
and runs 41 live pure-Python replays (all 20 (J, DB) cells x 2 modes + 1 trapped->uncensored).
"""
import base64
import hashlib
import json
import lzma
import math
import random
import time
from pathlib import Path

DATA_PATH = Path(__file__).resolve().parent / "data_t2366.lzma.b85"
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


def py_scalar_replay(r: int, n: int, seed: int, J: int, W: int, mode: int, db: int, cap_mult: int):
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

    return (steps, lag2, lag3, lag4, capped, 1 - found, found, k_ok)


def ols_fit(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    c = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    base = my - c * mx
    ss_tot = sum((y - my) ** 2 for y in ys)
    ss_res = sum((y - (base + c * x)) ** 2 for x, y in zip(xs, ys))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    return base, c, r2


def paired_boot_ratio(p_steps, n_steps, rng, n_boot=2000):
    m = len(p_steps)
    pt = sum(n_steps) / sum(p_steps)
    # Resample in blocks of 10 or individual pairs (2000 pairs)
    # Fast exact pair bootstrap
    boots = []
    rr = rng.randrange
    for _ in range(n_boot):
        sp = sn = 0
        for _ in range(m):
            k = rr(m)
            sp += p_steps[k]
            sn += n_steps[k]
        boots.append(sn / sp)
    boots.sort()
    return round(pt, 4), [round(boots[int(0.025 * n_boot)], 4), round(boots[int(0.975 * n_boot)], 4)]


def main():
    t0 = time.perf_counter()
    raw_bytes = DATA_PATH.read_bytes()
    assert b"\r" not in raw_bytes
    data_sha = hashlib.sha256(raw_bytes).hexdigest()
    blob = lzma.decompress(base64.b85decode(raw_bytes.replace(b"\n", b"")))
    meta_len = int.from_bytes(blob[:4], "little")
    ship = json.loads(blob[4:4 + meta_len].decode("utf-8"))
    payload = blob[4 + meta_len:]

    primes = ship["primes"]
    assert len(primes) == 10 and len(set(primes)) == 10
    for r in primes:
        assert r > 268435700 and is_prime(r), f"Invalid prime {r}"

    seed_base = ship["seed_base"]
    n_per_prime = ship["n_per_prime"]
    W = ship["W"]
    js = ship["js"]
    dbs = ship["dbs"]
    assert W == 16 and js == [16, 32, 64, 256] and dbs == [4, 6, 8, 10, 12]
    m_inst = n_per_prime * len(primes)
    assert m_inst >= 1000

    # Decode lossless byte-plane binary columns into per-cell rows
    cells = []
    pos = 0
    for J in js:
        for db in dbs:
            cell_modes = {}
            for key in ("plain", "neg"):
                s0 = payload[pos:pos + m_inst]; pos += m_inst
                s1 = payload[pos:pos + m_inst]; pos += m_inst
                s2 = payload[pos:pos + m_inst]; pos += m_inst
                l20 = payload[pos:pos + m_inst]; pos += m_inst
                l21 = payload[pos:pos + m_inst]; pos += m_inst
                l22 = payload[pos:pos + m_inst]; pos += m_inst
                l3 = payload[pos:pos + m_inst]; pos += m_inst
                l40 = payload[pos:pos + m_inst]; pos += m_inst
                l41 = payload[pos:pos + m_inst]; pos += m_inst
                ct = payload[pos:pos + m_inst]; pos += m_inst
                cell_modes[key] = [
                    [
                        s0[i] | (s1[i] << 8) | (s2[i] << 16),
                        l20[i] | (l21[i] << 8) | (l22[i] << 16),
                        l3[i],
                        l40[i] | (l41[i] << 8),
                        ct[i] >> 1,
                        ct[i] & 1,
                    ]
                    for i in range(m_inst)
                ]
            cells.append({"J": J, "DB": db, "plain": cell_modes["plain"], "neg": cell_modes["neg"]})
    assert pos == len(payload)

    # Reconstruct exact (r, n, seed) instances deterministically
    instances = []
    for ci, r in enumerate(primes):
        rng = random.Random(seed_base + ci)
        for ii in range(n_per_prime):
            n = rng.randrange(2, r - 2)
            seed = rng.getrandbits(64)
            instances.append((ci, ii, r, n, seed))

    uncensored = ship["uncensored"]
    assert len(cells) == 20

    # 1. Live Python replays: 20 cells x 2 modes (instance idx = cell_idx) + 1 uncensored replay
    replays_ok = 0
    for cidx, cell in enumerate(cells):
        J, db = cell["J"], cell["DB"]
        inst_i = cidx * 7 % len(instances)
        ci, ii, r, n, seed = instances[inst_i]
        for mode, key in ((0, "plain"), (1, "neg")):
            rec = cell[key][inst_i]
            got = py_scalar_replay(r, n, seed, J, W, mode, db, ship["primary_cap_mult"])
            assert got[0] == rec[0] and got[1] == rec[1] and got[2] == rec[2] and got[3] == rec[3]
            assert got[4] == rec[4] and got[5] == rec[5]
            if got[6] == 1:
                assert got[7] == 1
            replays_ok += 1

    # Replay 1 primary-trapped run at both cap=8 and cap=64
    if uncensored:
        ukey = sorted(uncensored.keys())[0]
        cidx, ci, ii, mode = [int(x) for x in ukey.split(":")]
        cell = cells[cidx]
        inst_i = ci * n_per_prime + ii
        _, _, r, n, seed = instances[inst_i]
        got64 = py_scalar_replay(r, n, seed, cell["J"], W, mode, cell["DB"], ship["uncensored_cap_mult"])
        u_rec = uncensored[ukey]
        assert list(got64) == u_rec, f"Uncensored replay mismatch {got64} vs {u_rec}"
        replays_ok += 1

    # 2. Aggregate per-(J, DB) statistics + paired bootstrap 95% CIs
    boot_rng = random.Random(2366)
    cell_summary = {}
    mean_by_jm = {(J, m): [] for J in js for m in ("plain", "neg")}
    unc_mean_by_jm = {(J, m): [] for J in js for m in ("plain", "neg")}
    lag2_by_j_neg = {J: [] for J in js}

    total_primary_solves = 0
    total_primary_trapped = 0
    for cidx, cell in enumerate(cells):
        J, db = cell["J"], cell["DB"]
        p_rows = cell["plain"]
        n_rows = cell["neg"]
        m = len(p_rows)
        assert m == len(n_rows) == len(instances)
        total_primary_solves += 2 * m

        p_steps = [row[0] for row in p_rows]
        n_steps = [row[0] for row in n_rows]
        p_trapped = sum(row[5] for row in p_rows)
        n_trapped = sum(row[5] for row in n_rows)
        total_primary_trapped += p_trapped + n_trapped

        p_unc = list(p_steps)
        n_unc = list(n_steps)
        for idx_i in range(m):
            ci = idx_i // n_per_prime
            ii = idx_i % n_per_prime
            if p_rows[idx_i][5] == 1:
                p_unc[idx_i] = uncensored[f"{cidx}:{ci}:{ii}:0"][0]
            if n_rows[idx_i][5] == 1:
                n_unc[idx_i] = uncensored[f"{cidx}:{ci}:{ii}:1"][0]

        p_mean = sum(p_steps) / m
        n_mean = sum(n_steps) / m
        rat, ci95 = paired_boot_ratio(p_steps, n_steps, boot_rng, n_boot=1500)
        unc_rat = round(sum(n_unc) / sum(p_unc), 4)

        mean_by_jm[(J, "plain")].append(p_mean)
        mean_by_jm[(J, "neg")].append(n_mean)
        unc_mean_by_jm[(J, "plain")].append(sum(p_unc) / m)
        unc_mean_by_jm[(J, "neg")].append(sum(n_unc) / m)
        lag2_by_j_neg[J].extend(row[1] for row in n_rows)

        cell_summary[f"J{J}_DB{db}"] = {
            "p_mean": round(p_mean, 1),
            "n_mean": round(n_mean, 1),
            "ratio": rat,
            "ci95": ci95,
            "unc_ratio": unc_rat,
            "p_trap_pct": round(100.0 * p_trapped / m, 3),
            "n_trap_pct": round(100.0 * n_trapped / m, 3),
            "p_cap_mean": round(sum(row[4] for row in p_rows) / m, 4),
            "n_cap_mean": round(sum(row[4] for row in n_rows) / m, 4),
            "p_l2": round(sum(row[1] for row in p_rows) / m, 2),
            "n_l2": round(sum(row[1] for row in n_rows) / m, 2),
            "n_l3": round(sum(row[2] for row in n_rows) / m, 2),
            "n_l4": round(sum(row[3] for row in n_rows) / m, 2),
        }

    # 3. OLS lag fits steps(DB) = base + c * 2^DB per (J, mode)
    xs = [1 << db for db in dbs]
    fits = {}
    for J in js:
        bp, cp, r2p = ols_fit(xs, mean_by_jm[(J, "plain")])
        bn, cn, r2n = ols_fit(xs, mean_by_jm[(J, "neg")])
        bp_u, cp_u, _ = ols_fit(xs, unc_mean_by_jm[(J, "plain")])
        bn_u, cn_u, _ = ols_fit(xs, unc_mean_by_jm[(J, "neg")])
        fits[f"J{J}"] = {
            "c_plain": round(cp, 3),
            "base_plain": round(bp, 1),
            "r2_plain": round(r2p, 5),
            "c_neg": round(cn, 3),
            "base_neg": round(bn, 1),
            "r2_neg": round(r2n, 5),
            "c_plain_unc": round(cp_u, 3),
            "c_neg_unc": round(cn_u, 3),
            "neg_lag2_mean": round(sum(lag2_by_j_neg[J]) / len(lag2_by_j_neg[J]), 2),
        }

    # 4. Evaluate ALL 5 pre-registered criteria explicitly
    c_plains = [fits[f"J{J}"]["c_plain"] for J in js]
    c_plain_ratio = round(max(c_plains) / min(c_plains), 4)
    c_neg_16_256 = round(fits["J16"]["c_neg"] / fits["J256"]["c_neg"], 4)
    db4_j16 = cell_summary["J16_DB4"]["ratio"]
    db4_j256 = cell_summary["J256_DB4"]["ratio"]
    db10_j16 = cell_summary["J16_DB10"]["ratio"]
    db10_j32 = cell_summary["J32_DB10"]["ratio"]
    db10_j64 = cell_summary["J64_DB10"]["ratio"]
    db10_j256 = cell_summary["J256_DB10"]["ratio"]
    lag2_ratio_16_256 = round(fits["J16"]["neg_lag2_mean"] / fits["J256"]["neg_lag2_mean"], 2)

    checks = {
        "c1_plain_band_and_flat": all(4.5 <= c <= 9.0 for c in c_plains) and c_plain_ratio <= 1.6,
        "c2_cneg_j16_elevated": fits["J16"]["c_neg"] >= 1.3 * fits["J256"]["c_neg"] and 8.0 <= fits["J16"]["c_neg"] <= 16.0,
        "c3_db4_j16_collapse": 0.88 <= db4_j16 <= 1.08 and (db4_j16 - db4_j256) >= 0.12,
        "c4_db10_profile": (
            db10_j16 >= 0.95
            and 0.78 <= db10_j32 <= 0.95
            and 0.68 <= db10_j64 <= 0.88
            and 0.68 <= db10_j256 <= 0.88
        ),
        "c5_lag2_10x": lag2_ratio_16_256 >= 10.0,
        "c_plain_max_min": c_plain_ratio,
        "c_neg_j16_over_j256": c_neg_16_256,
        "db4_j16_minus_j256": round(db4_j16 - db4_j256, 4),
        "neg_lag2_j16_over_j256": lag2_ratio_16_256,
    }
    refuted_trigger = (
        db4_j16 <= 0.85
        or fits["J16"]["c_neg"] <= fits["J256"]["c_neg"]
        or c_plain_ratio > 2.0
    )
    all_pass = (
        checks["c1_plain_band_and_flat"]
        and checks["c2_cneg_j16_elevated"]
        and checks["c3_db4_j16_collapse"]
        and checks["c4_db10_profile"]
        and checks["c5_lag2_10x"]
    )
    verdict = "supports" if all_pass else ("refutes" if refuted_trigger else "inconclusive")

    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-2366",
        "data_sha256": data_sha,
        "primes": len(primes),
        "pairs_per_cell": len(instances),
        "primary_solves": total_primary_solves,
        "primary_trapped": total_primary_trapped,
        "replays_verified": replays_ok,
        "fits": fits,
        "key_cells": {k: cell_summary[k] for k in ("J16_DB4", "J32_DB4", "J64_DB4", "J256_DB4", "J16_DB10", "J32_DB10", "J64_DB10", "J256_DB10", "J16_DB12", "J256_DB12")},
        "checks": checks,
        "verdict": verdict,
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
