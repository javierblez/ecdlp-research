#!/usr/bin/env python3
"""
Pure-stdlib verifier and statistical analyzer for T-2153.
Recomputes:
  - Curve certification for all 60 frozen curves from curves_2099.txt
  - Unpacking and SHA-256 verification of rows_solved_2153.lzma.b85
  - Per-cell binomial MLE fits (logistic, log-logistic, Gompertz, Richards)
  - Curve-cluster parametric-bootstrap GOF p-values (200 reps/cell)
  - Curve-cluster bootstrap 95% CIs for Richards nu, b, x0 (250 reps/cell)
  - AIC differences vs logistic/log-logistic and Gompertz
  - Comparison of X^2_obs and p at 4x seeds (n=1600/u) vs S-02728 1x seeds (n=400/u)
  - Pre-stated verdict rule (>=6/8 supports, <=3/8 refutes, 4-5 inconclusive)
    plus deduplicated distinct-cell sensitivity (4 distinct cells).

Runtime: well under 120 s on pure Python 3.12 stdlib.
"""
import base64
import hashlib
import json
import lzma
import math
import os
import random
import struct
import sys
import time

XS = [-4.0, -2.0, -1.0, 0.0, 1.0, 2.0]
U_VALS = [0.0625, 0.25, 0.5, 1.0, 2.0, 4.0]
CELLS = [
    (24, 16, 4),
    (24, 16, 8),
    (24, 16, 16),
    (28, 16, 1),
    (32, 4, 1),
    (32, 16, 4),
    (32, 16, 8),
    (32, 16, 16),
]
# Frozen 1x seed baseline from verified S-02728/T-2099 (n=400 per u)
BASELINE_1X = {
    (24, 16, 4):  {"chi2": 13.7995, "p": 0.05785, "nu": 11.3048, "daic_log": -12.927, "ks": [400, 400, 397, 361, 303, 219]},
    (24, 16, 8):  {"chi2": 13.7995, "p": 0.05785, "nu": 11.3048, "daic_log": -12.927, "ks": [400, 400, 397, 361, 303, 219]},
    (24, 16, 16): {"chi2": 13.7995, "p": 0.05785, "nu": 11.3048, "daic_log": -12.927, "ks": [400, 400, 397, 361, 303, 219]},
    (28, 16, 1):  {"chi2": 27.7077, "p": 0.08264, "nu": 17.4211, "daic_log": -29.467, "ks": [400, 400, 400, 395, 307, 217]},
    (32, 4, 1):   {"chi2": 9.5734,  "p": 0.09091, "nu": 4.1112,  "daic_log": -8.661,  "ks": [400, 400, 400, 379, 284, 148]},
    (32, 16, 4):  {"chi2": 7.8951,  "p": 0.11570, "nu": 4.9902,  "daic_log": -6.245,  "ks": [400, 400, 394, 373, 296, 206]},
    (32, 16, 8):  {"chi2": 7.8951,  "p": 0.11570, "nu": 4.9902,  "daic_log": -6.245,  "ks": [400, 400, 394, 373, 296, 206]},
    (32, 16, 16): {"chi2": 7.8951,  "p": 0.11570, "nu": 4.9902,  "daic_log": -6.245,  "ks": [400, 400, 394, 373, 296, 206]},
}
N_CURVES = 20
N_SEEDS = 80
N_U = 6
N_PER_U = N_CURVES * N_SEEDS
N_ROWS = len(CELLS) * N_CURVES * N_U * N_SEEDS  # 76800
B_GOF = 200
B_CI = 250


def is_prime_det(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 != y2 or y1 == 0:
            return None
        l = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        l = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (l * l - x1 - x2) % p
    y3 = (l * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    res = None
    add = P
    while k > 0:
        if k & 1:
            res = ec_add(res, add, p)
        k >>= 1
        if k > 0:
            add = ec_add(add, add, p)
    return res


def certify_curves(path):
    ok = 0
    total = 0
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            t = line.strip()
            if not t or t.startswith("#"):
                continue
            k, cidx, p, b, r, px, py = map(int, t.split())
            total += 1
            assert is_prime_det(p), f"p not prime: {p}"
            assert is_prime_det(r), f"r not prime: {r}"
            assert (py * py - (px * px * px + b)) % p == 0, f"P not on curve k={k} c={cidx}"
            assert ec_mul(r, (px, py), p) is None, f"rP != O k={k} c={cidx}"
            ok += 1
    assert ok == 60 and total == 60, f"Expected 60 curves, got {ok}/{total}"
    return ok


def clamp_p(p):
    if p < 1e-12:
        return 1e-12
    if p > 1.0 - 1e-12:
        return 1.0 - 1e-12
    return p


def p_logistic(x, b, x0):
    z = b * (x - x0)
    if z > 40.0:
        return 1e-17
    if z < -40.0:
        return 1.0 - 1e-17
    return 1.0 / (1.0 + math.exp(z))


def p_gompertz(x, b, x0):
    z = b * (x - x0)
    if z > 4.0:
        return 1e-17
    if z < -40.0:
        return 1.0 - 1e-17
    return math.exp(-math.exp(z))


def p_richards(x, b, x0, nu):
    if nu < 1e-4:
        return p_gompertz(x, b, x0)
    z = b * (x - x0)
    if z > 40.0:
        lz = -z / nu - math.log(nu) / nu
        return math.exp(lz) if lz > -40.0 else 1e-17
    if z < -40.0:
        return 1.0 - 1e-17
    val = 1.0 + nu * math.exp(z)
    if val <= 0.0:
        return 1e-17
    return math.exp(-math.log(val) / nu)


def binom_nll(ks, ns, ps):
    nll = 0.0
    for k, n, pv in zip(ks, ns, ps):
        q = clamp_p(pv)
        if k > 0:
            nll -= k * math.log(q)
        if n > k:
            nll -= (n - k) * math.log(1.0 - q)
    return nll


def nelder_mead(fn, x0, step=0.25, max_iter=350, tol=1e-7):
    n = len(x0)
    simplex = [list(x0)]
    for i in range(n):
        v = list(x0)
        v[i] += step if v[i] == 0 else step * max(0.25, abs(v[i]))
        simplex.append(v)
    fvals = [fn(v) for v in simplex]

    for _ in range(max_iter):
        order = sorted(range(n + 1), key=lambda i: fvals[i])
        simplex = [simplex[i] for i in order]
        fvals = [fvals[i] for i in order]
        if abs(fvals[-1] - fvals[0]) < tol:
            break
        centroid = [sum(simplex[i][j] for i in range(n)) / n for j in range(n)]
        xr = [centroid[j] + (centroid[j] - simplex[-1][j]) for j in range(n)]
        fr = fn(xr)
        if fvals[0] <= fr < fvals[-2]:
            simplex[-1] = xr
            fvals[-1] = fr
        elif fr < fvals[0]:
            xe = [centroid[j] + 2.0 * (xr[j] - centroid[j]) for j in range(n)]
            fe = fn(xe)
            if fe < fr:
                simplex[-1] = xe
                fvals[-1] = fe
            else:
                simplex[-1] = xr
                fvals[-1] = fr
        else:
            xc = [centroid[j] + 0.5 * (simplex[-1][j] - centroid[j]) for j in range(n)]
            fc = fn(xc)
            if fc < fvals[-1]:
                simplex[-1] = xc
                fvals[-1] = fc
            else:
                for i in range(1, n + 1):
                    simplex[i] = [simplex[0][j] + 0.5 * (simplex[i][j] - simplex[0][j]) for j in range(n)]
                    fvals[i] = fn(simplex[i])
    return simplex[0], fvals[0]


def fit_logistic(ks, ns, warm=None):
    def obj(th):
        logb, x0 = th
        if logb < -4.0 or logb > 4.0 or x0 < -6.0 or x0 > 6.0:
            return 1e18
        b = math.exp(logb)
        return binom_nll(ks, ns, [p_logistic(x, b, x0) for x in XS])

    starts = [warm] if warm is not None else [(0.4, 1.5), (0.8, 0.8), (0.2, 2.0)]
    best_th, best_f = None, 1e18
    for st in starts:
        th, fv = nelder_mead(obj, st, step=0.2 if warm is not None else 0.35, max_iter=300 if warm is not None else 500)
        if fv < best_f:
            best_th, best_f = th, fv
    b = math.exp(best_th[0])
    x0 = best_th[1]
    ps = [p_logistic(x, b, x0) for x in XS]
    return {"b": b, "x0": x0, "nll": best_f, "aic": 2.0 * best_f + 4.0, "ps": ps, "raw": best_th}


def fit_gompertz(ks, ns):
    def obj(th):
        logb, x0 = th
        if logb < -4.0 or logb > 4.0 or x0 < -6.0 or x0 > 6.0:
            return 1e18
        b = math.exp(logb)
        return binom_nll(ks, ns, [p_gompertz(x, b, x0) for x in XS])

    best_th, best_f = None, 1e18
    for st in [(0.3, 1.8), (0.6, 1.0), (0.1, 2.2)]:
        th, fv = nelder_mead(obj, st, step=0.35, max_iter=500)
        if fv < best_f:
            best_th, best_f = th, fv
    b = math.exp(best_th[0])
    x0 = best_th[1]
    ps = [p_gompertz(x, b, x0) for x in XS]
    return {"b": b, "x0": x0, "nll": best_f, "aic": 2.0 * best_f + 4.0, "ps": ps}


def fit_richards(ks, ns, warm=None):
    def obj(th):
        logb, x0, lognu = th
        if logb < -4.0 or logb > 4.0 or x0 < -6.0 or x0 > 6.0 or lognu < -6.0 or lognu > 6.0:
            return 1e18
        b = math.exp(logb)
        nu = math.exp(lognu)
        return binom_nll(ks, ns, [p_richards(x, b, x0, nu) for x in XS])

    starts = [warm] if warm is not None else [(0.8, 0.8, 1.5), (1.1, 0.6, 2.2), (0.5, 1.2, 0.7), (1.3, 0.3, 2.8)]
    best_th, best_f = None, 1e18
    for st in starts:
        th, fv = nelder_mead(obj, st, step=0.22 if warm is not None else 0.4, max_iter=360 if warm is not None else 700)
        if fv < best_f:
            best_th, best_f = th, fv
    b = math.exp(best_th[0])
    x0 = best_th[1]
    nu = math.exp(best_th[2])
    ps = [p_richards(x, b, x0, nu) for x in XS]
    return {"b": b, "x0": x0, "nu": nu, "nll": best_f, "aic": 2.0 * best_f + 6.0, "ps": ps, "raw": best_th}


def pearson_chi2(ks, ns, ps):
    chi2 = 0.0
    for k, n, pv in zip(ks, ns, ps):
        q = clamp_p(pv)
        exp_k = n * q
        var = n * q * (1.0 - q)
        if var < 1e-9:
            var = 1e-9
        chi2 += (k - exp_k) ** 2 / var
    return chi2


def sim_binomial(rng, n, p):
    if p <= 0.0:
        return 0
    if p >= 1.0:
        return n
    # Exact small-n or extreme-p via Bernoulli/Poisson-like, else fast sum
    c = 0
    for _ in range(n):
        if rng.random() < p:
            c += 1
    return c


def unpack_packed(path):
    with open(path, "r", encoding="utf-8") as f:
        b85 = "".join(f.read().split())
    comp = base64.b85decode(b85.encode("ascii"))
    sha = hashlib.sha256(b85.encode("ascii")).hexdigest()
    raw = lzma.decompress(comp)
    magic, nrows = struct.unpack_from("<8sQ", raw, 0)
    assert magic == b"T2153B01", f"Bad magic: {magic}"
    assert nrows == N_ROWS, f"Bad nrows: {nrows}"
    bits = raw[16:]
    assert len(bits) == (N_ROWS + 7) // 8
    # Reconstruct per-cell per-curve per-u solved counts: shape [8][20][6]
    counts = [[[0] * N_U for _ in range(N_CURVES)] for _ in range(len(CELLS))]
    idx = 0
    total_solved = 0
    for ci in range(len(CELLS)):
        for cidx in range(N_CURVES):
            for ri in range(N_U):
                cnt = 0
                for _si in range(N_SEEDS):
                    byte = bits[idx >> 3]
                    if (byte >> (idx & 7)) & 1:
                        cnt += 1
                    idx += 1
                counts[ci][cidx][ri] = cnt
                total_solved += cnt
    return counts, total_solved, len(b85), sha


def main():
    t0 = time.monotonic()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    curves_path = os.path.join(base_dir, "curves_2099.txt")
    packed_path = os.path.join(base_dir, "rows_solved_2153.lzma.b85")
    meta_path = os.path.join(base_dir, "meta2153.json")

    n_curves_ok = certify_curves(curves_path)
    counts, total_solved, packed_bytes, packed_sha = unpack_packed(packed_path)
    if os.path.exists(meta_path):
        with open(meta_path, "r", encoding="utf-8") as f:
            meta = json.load(f)
        assert meta["packed"]["sha256"] == packed_sha, "Packed SHA mismatch!"

    ns = [N_PER_U] * N_U
    cell_results = []
    n_log_rej = 0
    n_rich_acc = 0
    n_nu_ci_gt1 = 0
    n_rich_beats_log = 0
    n_rich_beats_gomp = 0

    for ci, (k, J, T) in enumerate(CELLS):
        ks = [sum(counts[ci][cidx][ri] for cidx in range(N_CURVES)) for ri in range(N_U)]
        rates = [round(v / N_PER_U, 6) for v in ks]
        log_fit = fit_logistic(ks, ns)
        gomp_fit = fit_gompertz(ks, ns)
        rich_fit = fit_richards(ks, ns)

        chi2_log = pearson_chi2(ks, ns, log_fit["ps"])
        chi2_rich = pearson_chi2(ks, ns, rich_fit["ps"])

        # Parametric cluster-aware bootstrap GOF over 20 curves
        rng_gof = random.Random(20262153 + ci * 100)
        ge_log = 0
        ge_rich = 0
        for _ in range(B_GOF):
            ks_l = [0] * N_U
            ks_r = [0] * N_U
            for ri in range(N_U):
                pl = log_fit["ps"][ri]
                pr = rich_fit["ps"][ri]
                # Sum of 20 independent Binomial(80, p) curve draws
                for _cv in range(N_CURVES):
                    ks_l[ri] += sim_binomial(rng_gof, N_SEEDS, pl)
                    ks_r[ri] += sim_binomial(rng_gof, N_SEEDS, pr)
            fl = fit_logistic(ks_l, ns, warm=log_fit["raw"])
            if pearson_chi2(ks_l, ns, fl["ps"]) >= chi2_log:
                ge_log += 1
            fr = fit_richards(ks_r, ns, warm=rich_fit["raw"])
            if pearson_chi2(ks_r, ns, fr["ps"]) >= chi2_rich:
                ge_rich += 1

        p_log = (1 + ge_log) / (B_GOF + 1)
        p_rich = (1 + ge_rich) / (B_GOF + 1)

        # Curve-cluster bootstrap 95% CIs for Richards
        rng_ci = random.Random(20263153 + ci * 100)
        nus, bs, x0s = [], [], []
        for _ in range(B_CI):
            pick = [rng_ci.randrange(N_CURVES) for _ in range(N_CURVES)]
            ks_b = [sum(counts[ci][cidx][ri] for cidx in pick) for ri in range(N_U)]
            fb = fit_richards(ks_b, ns, warm=rich_fit["raw"])
            nus.append(fb["nu"])
            bs.append(fb["b"])
            x0s.append(fb["x0"])
        nus.sort()
        bs.sort()
        x0s.sort()
        lo_i = int(0.025 * (len(nus) - 1))
        hi_i = int(0.975 * (len(nus) - 1))
        ci_nu = [round(nus[lo_i], 4), round(nus[hi_i], 4)]

        daic_log = rich_fit["aic"] - log_fit["aic"]
        daic_gomp = rich_fit["aic"] - gomp_fit["aic"]
        log_rej = p_log < 0.05
        rich_acc = (p_rich >= 0.05) or (daic_log <= -10.0)
        if log_rej:
            n_log_rej += 1
        if rich_acc:
            n_rich_acc += 1
        if rich_fit["nu"] > 1.0 and ci_nu[0] > 1.0:
            n_nu_ci_gt1 += 1
        if daic_log < 0.0:
            n_rich_beats_log += 1
        if daic_gomp < 0.0:
            n_rich_beats_gomp += 1

        b1 = BASELINE_1X[(k, J, T)]
        cell_results.append({
            "cell": [k, J, T],
            "ks": ks,
            "rates": rates,
            "chi2_log_4x": round(chi2_log, 4),
            "p_log_4x": round(p_log, 5),
            "chi2_log_1x": b1["chi2"],
            "p_log_1x": b1["p"],
            "log_rej_4x": log_rej,
            "chi2_rich_4x": round(chi2_rich, 4),
            "p_rich_4x": round(p_rich, 5),
            "rich_acc_4x": rich_acc,
            "nu": round(rich_fit["nu"], 4),
            "ci_nu": ci_nu,
            "nu_1x": b1["nu"],
            "daic_log": round(daic_log, 3),
            "daic_gomp": round(daic_gomp, 3),
        })

    # Distinct realizations (deduplicating exact ks triples)
    seen_ks = {}
    for cr in cell_results:
        key = tuple(cr["ks"])
        if key not in seen_ks:
            seen_ks[key] = cr
    distinct_cells = list(seen_ks.values())
    distinct_rej = sum(1 for cr in distinct_cells if cr["log_rej_4x"])

    if n_log_rej >= 6:
        verdict = "supports"
    elif n_log_rej <= 3:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    elapsed = round(time.monotonic() - t0, 2)
    out = {
        "ok": True,
        "task": "T-2153",
        "verdict": verdict,
        "curves_certified": n_curves_ok,
        "rows": N_ROWS,
        "solved_verified": total_solved,
        "packed_bytes": packed_bytes,
        "packed_sha256": packed_sha,
        "b_gof": B_GOF,
        "b_ci": B_CI,
        "log_rejected_4x": n_log_rej,
        "log_total": len(CELLS),
        "distinct_log_rejected_4x": distinct_rej,
        "distinct_total": len(distinct_cells),
        "rich_acceptable_4x": n_rich_acc,
        "nu_ci_gt1_4x": n_nu_ci_gt1,
        "rich_beats_log": n_rich_beats_log,
        "rich_beats_gomp": n_rich_beats_gomp,
        "cells": cell_results,
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
