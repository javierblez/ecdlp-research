#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier for T-2357:
Width scaling of DP-lag dilution (28-bit S-02961 -> 32-bit DB sweep).
Recomputes all cell statistics, paired-bootstrap 95% CIs, matched-point deltas,
OLS lag fits, uncensored sensitivity, and performs live pure-Python replays
across all 10 primes and all 5 DB levels (plus 1 trapped->uncensored replay).
"""
import base64
import hashlib
import json
import lzma
import math
import random
import time
from pathlib import Path

DATA_PATH = Path(__file__).resolve().parent / "data_t2357.lzma.b85"
M64 = (1 << 64) - 1
S02961_RATIO = {4: 0.7110, 6: 0.7210, 8: 0.7395, 10: 0.7810, 12: 0.8104}
S02961_BASE = {"plain": 22033.0, "neg": 16014.2}
S02961_C = {"plain": 6.591, "neg": 5.817}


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
    assert b"\r" not in raw_bytes, "CR bytes in data file"
    data_sha = hashlib.sha256(raw_bytes).hexdigest()
    ship = json.loads(lzma.decompress(base64.b85decode(raw_bytes.strip())))

    primes = ship["primes"]
    assert len(primes) >= 5 and len(primes) == len(set(primes))
    for r in primes:
        assert r > (1 << 32) and is_prime(r), f"Invalid prime {r}"

    seed_base = ship["seed_base"]
    n_per_prime = ship["n_per_prime"]
    J = ship["J"]
    W = ship["W"]
    dbs = ship["dbs"]
    assert J == 256 and W == 16 and dbs == [6, 8, 10, 12, 14]
    n_pairs = len(primes) * n_per_prime
    assert n_pairs >= 1000

    # Reconstruct deterministic instances
    insts = []
    for ci, r in enumerate(primes):
        rng = random.Random(seed_base + ci)
        for ti in range(n_per_prime):
            n = rng.randrange(1, r - 1)
            seed = rng.randrange(1 << 62)
            insts.append((ci, ti, r, n, seed))

    unc_overrides = ship["uncensored_overrides"]
    unc_map = {(u[0], u[1], u[2]): u for u in unc_overrides}

    rng_boot = random.Random(2357)
    means_p, means_n = {}, {}
    means_p_unc, means_n_unc = {}, {}
    per_db_out = {}
    max_abs_diff = 0.0
    total_solves = 0
    total_trapped = 0
    total_capped = 0
    total_kok = 0

    for db in dbs:
        ps = ship["pairs"][str(db)]
        assert len(ps) == n_pairs
        sp_list = [p[0] for p in ps]
        sn_list = [p[1] for p in ps]
        tp = sum(p[2] for p in ps)
        tn = sum(p[3] for p in ps)
        cp = sum(p[4] for p in ps)
        cn = sum(p[5] for p in ps)
        kp = sum(p[6] for p in ps)
        kn = sum(p[7] for p in ps)
        assert kp == n_pairs - tp and kn == n_pairs - tn, f"k_ok mismatch at DB={db}"

        total_solves += 2 * n_pairs
        total_trapped += tp + tn
        total_capped += cp + cn
        total_kok += kp + kn

        mp = sum(sp_list) / n_pairs
        mn = sum(sn_list) / n_pairs
        means_p[db] = mp
        means_n[db] = mn
        ratio = mn / mp

        # Paired bootstrap (2000 resamples)
        boots = []
        rr = rng_boot.randrange
        for _ in range(2000):
            b0 = b1 = 0
            for _ in range(n_pairs):
                k = rr(n_pairs)
                b0 += sp_list[k]
                b1 += sn_list[k]
            boots.append(b1 / b0)
        boots.sort()
        ci_lo, ci_hi = boots[50], boots[1949]

        keep = [p for p in ps if not p[2] and not p[3]]
        ratio_excl = sum(p[1] for p in keep) / sum(p[0] for p in keep)

        # Uncensored sensitivity
        sp_u = sum(unc_map[(db, i, 0)][3] if (db, i, 0) in unc_map else p[0] for i, p in enumerate(ps)) / n_pairs
        sn_u = sum(unc_map[(db, i, 1)][3] if (db, i, 1) in unc_map else p[1] for i, p in enumerate(ps)) / n_pairs
        means_p_unc[db] = sp_u
        means_n_unc[db] = sn_u

        r28 = S02961_RATIO[db - 2]
        diff = ratio - r28
        max_abs_diff = max(max_abs_diff, abs(diff))

        per_db_out[f"DB{db}"] = {
            "mean_plain": round(mp, 1),
            "mean_neg": round(mn, 1),
            "ratio": round(ratio, 4),
            "ci95": [round(ci_lo, 4), round(ci_hi, 4)],
            "ratio_28b_matched": r28,
            "diff_vs_28b": round(diff, 4),
            "ratio_excl_trapped": round(ratio_excl, 4),
            "ratio_uncensored": round(sn_u / sp_u, 4),
            "trapped_plain": tp,
            "trapped_neg": tn,
            "capped_plain": cp,
            "capped_neg": cn,
            "kok_plain": kp,
            "kok_neg": kn,
        }

    xs = [1 << db for db in dbs]
    bp, cp_fit, rp_res = ols_fit(xs, [means_p[db] for db in dbs])
    bn, cn_fit, rn_res = ols_fit(xs, [means_n[db] for db in dbs])
    c_ratio = round(cn_fit / cp_fit, 3)

    bp_u, cp_u, _ = ols_fit(xs, [means_p_unc[db] for db in dbs])
    bn_u, cn_u, _ = ols_fit(xs, [means_n_unc[db] for db in dbs])
    c_ratio_u = round(cn_u / cp_u, 3)

    # Check uncensored overrides all solved cleanly
    assert sum(u[5] for u in unc_overrides) == 0, "Uncensored trapped > 0"
    assert all(u[6] == 1 for u in unc_overrides), "Uncensored k_ok != 1"

    # Evaluate pre-registered hypothesis bands
    band_matched_ok = max_abs_diff <= 0.035
    band_db6_ok = per_db_out["DB6"]["ratio"] <= 0.74
    band_db14_ok = per_db_out["DB14"]["ratio"] >= 0.78
    band_c_ok = (4.0 <= cp_fit <= 12.0) and (4.0 <= cn_fit <= 12.0) and (0.7 <= c_ratio <= 1.3)
    refute_triggered = (max_abs_diff > 0.05) or (per_db_out["DB14"]["ci95"][1] < 0.75)
    assert band_matched_ok and band_db6_ok and band_db14_ok and band_c_ok and not refute_triggered
    verdict = "supports"

    # Live pure-Python replay of all 20 shipped replay_checks (all 10 primes x all 5 DBs x both modes)
    replay_checks = ship["replay_checks"]
    assert len(replay_checks) == 20
    replayed_primes = set()
    replayed_dbs = set()
    for rec in replay_checks:
        ci, ti, db, mode, steps, dps, useless, lag2, lag3, lag4, capped, trapped, found, k_ok = rec
        pidx = ci * n_per_prime + ti
        _, _, r, n, seed = insts[pidx]
        got = scalar_replay(r, n, seed, J, W, mode, db, 8.0)
        assert got[:10] == (steps, dps, useless, lag2, lag3, lag4, capped, trapped, found, k_ok), (rec, got)
        if found:
            assert got[10] == n
        # Also verify consistency with packed pair table
        prow = ship["pairs"][str(db)][pidx]
        assert prow[mode] == steps and prow[2 + mode] == trapped and prow[4 + mode] == capped and prow[6 + mode] == k_ok
        replayed_primes.add(ci)
        replayed_dbs.add(db)
    assert len(replayed_primes) == len(primes) and replayed_dbs == set(dbs)

    # Also replay the shortest trapped->uncensored override live in pure Python
    shortest_u = min(unc_overrides, key=lambda u: u[3])
    u_db, u_pidx, u_mode, u_steps, u_cap, u_trap, u_kok = shortest_u
    _, _, ur, un, useed = insts[u_pidx]
    got8 = scalar_replay(ur, un, useed, J, W, u_mode, u_db, 8.0)
    assert got8[7] == 1 and got8[8] == 0 and got8[0] == ship["pairs"][str(u_db)][u_pidx][u_mode]
    got64 = scalar_replay(ur, un, useed, J, W, u_mode, u_db, 64.0)
    assert got64[0] == u_steps and got64[6] == u_cap and got64[7] == u_trap and got64[9] == u_kok and got64[10] == un

    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-2357",
        "data_sha256": data_sha,
        "primes": len(primes),
        "pairs_per_db": n_pairs,
        "total_solves": total_solves,
        "total_verified_k": total_kok,
        "total_trapped_primary": total_trapped,
        "total_capped_primary": total_capped,
        "uncensored_overrides_resolved": len(unc_overrides),
        "per_db": per_db_out,
        "max_abs_diff_vs_28b": round(max_abs_diff, 4),
        "plain_fit": {"base": round(bp, 1), "c": round(cp_fit, 3), "resid": rp_res, "base_ratio_vs_28b": round(bp / S02961_BASE["plain"], 3)},
        "neg_fit": {"base": round(bn, 1), "c": round(cn_fit, 3), "resid": rn_res, "base_ratio_vs_28b": round(bn / S02961_BASE["neg"], 3)},
        "c_ratio": c_ratio,
        "uncensored_fit": {"base_plain": round(bp_u, 1), "c_plain": round(cp_u, 3), "base_neg": round(bn_u, 1), "c_neg": round(cn_u, 3), "c_ratio": c_ratio_u},
        "live_replays_exact": len(replay_checks),
        "live_trapped_override_verified": [u_db, u_pidx, u_mode, got8[0], u_steps],
        "verdict": verdict,
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
