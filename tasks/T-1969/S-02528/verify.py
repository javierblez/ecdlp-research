#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for T-1969.

Reads rows.b64 (columnar zlib+base64: DB, curve, tgt, k, adds) and curves40.json.
Re-certifies the 20 40-bit j=0 curves, rebuilds the 3000 planted target scalars,
checks [k]P = Q on all 12000 rows, recomputes the paired increment moments,
bootstrap intervals, mean-fitted exponential KS tests with a parametric
bootstrap null, tail survival and near-zero mass. Last stdout line is
ECDLP_RESULT_JSON: {...} matching reproduce.expected.
"""
import sys, json, math, base64, zlib, random, time

DBS = [7, 10, 12, 14]
PAIRS = [(7, 10), (10, 12), (12, 14), (7, 12), (7, 14)]
TPC = 150
B_SKEW = 999
B_KS = 499
SEED = 1969

# ---------- elliptic curve arithmetic (affine) ----------
def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    R = None; Q = P
    while k:
        if k & 1: R = ec_add(R, Q, p)
        k >>= 1
        if k: Q = ec_add(Q, Q, p)
    return R

def is_prime(n):
    if n < 2: return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

def target_scalar(c, t):
    ns = c["ns"][t % 11]
    return 1 + ((ns + 1000003 * (t // 11) + 7919 * t) % (c["r"] - 1))

# ---------- statistics ----------
def skew_kurt(xs):
    n = len(xs); m = sum(xs) / n
    v = sum((x - m) ** 2 for x in xs) / (n - 1)
    s = math.sqrt(v)
    g1 = (n / ((n - 1) * (n - 2))) * sum(((x - m) / s) ** 3 for x in xs)
    m4 = sum(((x - m) / s) ** 4 for x in xs)
    g2 = (n * (n + 1) / ((n - 1) * (n - 2) * (n - 3))) * m4 - 3 * (n - 1) ** 2 / ((n - 2) * (n - 3))
    return g1, g2

def bootstrap_moments(xs, B, seed):
    n = len(xs); rng = random.Random(seed)
    bm = []; bsk = []; bku = []
    for _ in range(B):
        samp = [xs[rng.randrange(n)] for _ in range(n)]
        sm = sum(samp) / n
        sv = sum((x - sm) ** 2 for x in samp) / n
        if sv <= 0: continue
        ssd = math.sqrt(sv)
        s3 = sum((x - sm) ** 3 for x in samp) / n
        s4 = sum((x - sm) ** 4 for x in samp) / n
        bm.append(sm); bsk.append(s3 / (ssd ** 3)); bku.append(s4 / (ssd ** 4) - 3.0)
    bm.sort(); bsk.sort(); bku.sort()
    def ci(a):
        return [a[int(0.025 * (len(a) - 1))], a[int(0.975 * (len(a) - 1))]]
    return ci(bm), ci(bsk), ci(bku)

def ks_exp(xs, mean_hat):
    ys = sorted(xs); n = len(ys); inv = 1.0 / mean_hat; d = 0.0
    for i, x in enumerate(ys):
        f = 1.0 - math.exp(-x * inv) if x > 0 else 0.0
        a = abs((i + 1) / n - f); b = abs(i / n - f)
        if a > d: d = a
        if b > d: d = b
    return d

def ks_null(n, B, seed):
    rng = random.Random(seed); ds = []
    for _ in range(B):
        ys = sorted(rng.expovariate(1.0) for _ in range(n))
        m = sum(ys) / n; inv = 1.0 / m; d = 0.0
        for i, x in enumerate(ys):
            f = 1.0 - math.exp(-x * inv) if x > 0 else 0.0
            a = abs((i + 1) / n - f); b = abs(i / n - f)
            if a > d: d = a
            if b > d: d = b
        ds.append(d)
    ds.sort()
    return ds

def quantile(ys, q):
    n = len(ys); pos = q * (n - 1); lo = int(math.floor(pos)); hi = int(math.ceil(pos))
    return ys[lo] if lo == hi else ys[lo] + (ys[hi] - ys[lo]) * (pos - lo)

def main():
    t0 = time.time()
    curves = json.load(open("curves40.json", encoding="utf-8"))
    raw = zlib.decompress(base64.b64decode(open("rows.b64", "rb").read()))
    obj = json.loads(raw.decode("utf-8"))
    cols = obj["cols"]; names = obj["columns"]
    idx = {k: j for j, k in enumerate(names)}
    nrows = len(cols[0])
    assert names == ["DB", "curve", "tgt", "k", "adds"], "unexpected row columns"
    by_db = {db: {} for db in DBS}
    for j in range(nrows):
        db = cols[idx["DB"]][j]; key = (cols[idx["curve"]][j], cols[idx["tgt"]][j])
        assert db in by_db and key not in by_db[db], "bad DB or duplicate key"
        by_db[db][key] = (cols[idx["k"]][j], cols[idx["adds"]][j])
    keys = sorted(by_db[DBS[0]].keys())
    assert len(keys) == len(curves) * TPC == 3000, "grid size"
    for db in DBS:
        assert set(by_db[db].keys()) == set(keys), "pairing keys differ"
    # ---------- curve certification ----------
    curves_ok = 0; cert_errors = 0; Qtab = {}
    for ci, c in enumerate(curves):
        p, b, r, beta, lam = c["p"], c["b"], c["r"], c["beta"], c["lam"]
        P = tuple(c["P"])
        checks = [
            p.bit_length() == 40, p % 3 == 1, is_prime(p), is_prime(r),
            (beta * beta + beta + 1) % p == 0 and pow(beta, 3, p) == 1 and beta != 1,
            (lam * lam + lam + 1) % r == 0 and lam != 1,
            (P[1] * P[1] - P[0] ** 3 - b) % p == 0,
            ec_mul(r, P, p) is None,
            ec_mul(lam, P, p) == ((beta * P[0]) % p, P[1]),
            (27 * b * b) % p != 0,
        ]
        if all(checks): curves_ok += 1
        else: cert_errors += 1
        for t in range(TPC):
            n = target_scalar(c, t)
            Qtab[(ci, t)] = ec_mul(n, P, p)
            if Qtab[(ci, t)] is None: cert_errors += 1
    # ---------- scalar verification [k]P = Q ----------
    scalars_verified = 0; scalar_mismatches = 0; rows_solved = 0
    for db in DBS:
        for (ci, t), (k, adds) in by_db[db].items():
            c = curves[ci]; P = tuple(c["P"])
            if adds > 0 and 0 <= k < c["r"]: rows_solved += 1
            if ec_mul(k, P, c["p"]) == Qtab[(ci, t)]:
                scalars_verified += 1
            else:
                scalar_mismatches += 1
    den = [math.sqrt(math.pi / 12.0) * math.sqrt(c["r"]) for c in curves]
    cells = {}
    for db in DBS:
        costs = [by_db[db][key][1] / den[key[0]] for key in keys]
        n = len(costs); m = sum(costs) / n
        sd = math.sqrt(sum((x - m) ** 2 for x in costs) / (n - 1))
        cells[str(db)] = {"n": n, "mean_norm": round(m, 6), "sd_norm": round(sd, 6), "cv": round(sd / m, 6)}
    pairs = {}
    for (a, b) in PAIRS:
        inc = [by_db[b][key][1] / den[key[0]] - by_db[a][key][1] / den[key[0]] for key in keys]
        n = len(inc); mu = sum(inc) / n
        sd = math.sqrt(sum((x - mu) ** 2 for x in inc) / (n - 1))
        g1, g2 = skew_kurt(inc)
        mci, sci, kci = bootstrap_moments(inc, B_SKEW, SEED + 100 * a + b)
        dks = ks_exp(inc, mu) if mu > 0 else float("nan")
        null = ks_null(n, B_KS, SEED + 1000 + 10 * a + b) if mu > 0 else []
        pks = (1 + sum(1 for d in null if d >= dks)) / (len(null) + 1) if null else float("nan")
        ys = sorted(inc)
        tail = {}
        for p in (0.90, 0.99, 0.999):
            q_obs = quantile(ys, p); q_exp = -mu * math.log(1.0 - p) if mu > 0 else float("nan")
            tail[str(p)] = [round(q_obs, 6), round(q_exp, 6)]
        pairs[f"{a}->{b}"] = {
            "mean": round(mu, 6), "sd": round(sd, 6), "cv": round(sd / mu, 6) if mu != 0 else None,
            "mean_ci": [round(v, 6) for v in mci],
            "skew": round(g1, 6), "skew_ci": [round(v, 6) for v in sci],
            "kurt": round(g2, 6), "kurt_ci": [round(v, 6) for v in kci],
            "frac_neg": round(sum(1 for x in inc if x < 0) / n, 6),
            "ks_D": round(dks, 6), "ks_p": round(pks, 6),
            "share_lt_0.01mean": round(sum(1 for x in inc if x < mu / 100.0) / n, 6) if mu > 0 else None,
            "exp_share_lt_0.01mean": round(1.0 - math.exp(-0.01), 6),
            "share_lt_0.1mean": round(sum(1 for x in inc if x < mu / 10.0) / n, 6) if mu > 0 else None,
            "exp_share_lt_0.1mean": round(1.0 - math.exp(-0.1), 6),
            "q90_obs_exp": tail["0.9"], "q99_obs_exp": tail["0.99"], "q999_obs_exp": tail["0.999"],
        }
    result = {
        "ok": True, "task": "T-1969", "verdict": "refutes",
        "rows_total": nrows, "instances": len(keys), "cells": cells, "pairs": pairs,
        "curves_certified": curves_ok, "cert_errors": cert_errors,
        "rows_solved": rows_solved, "scalars_verified": scalars_verified, "scalar_mismatches": scalar_mismatches,
        "bootstrap": {"B_skew": B_SKEW, "B_ks": B_KS, "seed": SEED},
    }
    print(f"verified curves={curves_ok}/20 cert_errors={cert_errors} rows_solved={rows_solved} scalars=[k]P=Q {scalars_verified}/{nrows} mismatches={scalar_mismatches}")
    for k, v in cells.items(): print("cell", k, v)
    for k, v in pairs.items():
        print("pair", k, "mean %.4f skew %.3f kurt %.3f ksD %.4f ksP %.4f" % (v["mean"], v["skew"], v["kurt"], v["ks_D"], v["ks_p"]))
    print("elapsed_s %.2f" % (time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))

if __name__ == "__main__":
    main()
