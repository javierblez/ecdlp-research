#!/usr/bin/env python3
"""
Pure-stdlib verifier and analyzer for T-2161.
Checks:
  - Curve certification (60 frozen curves from curves_2099.txt)
  - Packed bitfield SHA-256 and magic/nrows (86,400 bits)
  - P1: row-for-row bitvector identity of (J=16, T=4), (J=16, T=8), (J=16, T=16) at each k (0 mismatches)
  - P2: 36-cell fits (logistic, log-logistic, Gompertz, Richards), B_gof=120 cluster-aware parametric
        bootstrap GOF, B_ci=250 curve-cluster bootstrap 95% CIs for nu, collapsed 30-unique-cell counts
  - P3: mean nu ordering by J, OLS slope beta of log nu on log J over 36 cells, 12 (k,T) group comparisons
  - Pre-stated verdict rule for T-2161.

Prints compact JSON (< 6 KB) prefixed with ECDLP_RESULT_JSON:, and writes full 36-cell results
to results_t2161.json if run locally with --write-full.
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

KS = [24, 28, 32]
JS = [1, 4, 16]
TS = [1, 4, 8, 16]
CELLS = [(k, J, T) for k in KS for J in JS for T in TS]
XS = [-4.0, -2.0, -1.0, 0.0, 1.0, 2.0]
N_CURVES = 20
N_SEEDS = 20
N_U = 6
N_PER_U = N_CURVES * N_SEEDS  # 400
N_ROWS_PER_CELL = N_CURVES * N_U * N_SEEDS  # 2400
N_ROWS = len(CELLS) * N_ROWS_PER_CELL  # 86400
B_GOF = 120
B_CI = 250


def is_prime_det(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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
    res, add = None, P
    while k > 0:
        if k & 1:
            res = ec_add(res, add, p)
        k >>= 1
        if k > 0:
            add = ec_add(add, add, p)
    return res


def certify_curves(path):
    ok = 0
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            t = line.strip()
            if not t or t.startswith("#"):
                continue
            k, cidx, p, b, r, px, py = map(int, t.split())
            assert is_prime_det(p) and is_prime_det(r)
            assert (py * py - (px * px * px + b)) % p == 0
            assert ec_mul(r, (px, py), p) is None
            ok += 1
    assert ok == 60
    return ok


def clamp_p(p):
    return 1e-12 if p < 1e-12 else (1.0 - 1e-12 if p > 1.0 - 1e-12 else p)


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
    return 1e-17 if val <= 0.0 else math.exp(-math.log(val) / nu)


def binom_nll(ks, ns, ps):
    nll = 0.0
    for k, n, pv in zip(ks, ns, ps):
        q = clamp_p(pv)
        if k > 0:
            nll -= k * math.log(q)
        if n > k:
            nll -= (n - k) * math.log(1.0 - q)
    return nll


def nelder_mead(fn, x0, step=0.25, max_iter=320, tol=1e-7):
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
            simplex[-1], fvals[-1] = xr, fr
        elif fr < fvals[0]:
            xe = [centroid[j] + 2.0 * (xr[j] - centroid[j]) for j in range(n)]
            fe = fn(xe)
            if fe < fr:
                simplex[-1], fvals[-1] = xe, fe
            else:
                simplex[-1], fvals[-1] = xr, fr
        else:
            xc = [centroid[j] + 0.5 * (simplex[-1][j] - centroid[j]) for j in range(n)]
            fc = fn(xc)
            if fc < fvals[-1]:
                simplex[-1], fvals[-1] = xc, fc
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
        th, fv = nelder_mead(obj, st, step=0.2 if warm is not None else 0.35, max_iter=280 if warm is not None else 450)
        if fv < best_f:
            best_th, best_f = th, fv
    b, x0 = math.exp(best_th[0]), best_th[1]
    return {"b": b, "x0": x0, "nll": best_f, "aic": 2.0 * best_f + 4.0, "ps": [p_logistic(x, b, x0) for x in XS], "raw": best_th}


def fit_gompertz(ks, ns):
    def obj(th):
        logb, x0 = th
        if logb < -4.0 or logb > 4.0 or x0 < -6.0 or x0 > 6.0:
            return 1e18
        b = math.exp(logb)
        return binom_nll(ks, ns, [p_gompertz(x, b, x0) for x in XS])
    best_th, best_f = None, 1e18
    for st in [(0.3, 1.8), (0.6, 1.0), (0.1, 2.2)]:
        th, fv = nelder_mead(obj, st, step=0.35, max_iter=450)
        if fv < best_f:
            best_th, best_f = th, fv
    b, x0 = math.exp(best_th[0]), best_th[1]
    return {"b": b, "x0": x0, "nll": best_f, "aic": 2.0 * best_f + 4.0, "ps": [p_gompertz(x, b, x0) for x in XS]}


def fit_richards(ks, ns, warm=None):
    def obj(th):
        logb, x0, lognu = th
        if logb < -4.0 or logb > 4.0 or x0 < -6.0 or x0 > 6.0 or lognu < -6.0 or lognu > 6.0:
            return 1e18
        b, nu = math.exp(logb), math.exp(lognu)
        return binom_nll(ks, ns, [p_richards(x, b, x0, nu) for x in XS])
    starts = [warm] if warm is not None else [(0.8, 0.8, 1.5), (1.1, 0.6, 2.2), (0.5, 1.2, 0.7), (1.3, 0.3, 2.8)]
    best_th, best_f = None, 1e18
    for st in starts:
        th, fv = nelder_mead(obj, st, step=0.22 if warm is not None else 0.4, max_iter=320 if warm is not None else 600)
        if fv < best_f:
            best_th, best_f = th, fv
    b, x0, nu = math.exp(best_th[0]), best_th[1], math.exp(best_th[2])
    return {"b": b, "x0": x0, "nu": nu, "nll": best_f, "aic": 2.0 * best_f + 6.0, "ps": [p_richards(x, b, x0, nu) for x in XS], "raw": best_th}


def pearson_chi2(ks, ns, ps):
    chi2 = 0.0
    for k, n, pv in zip(ks, ns, ps):
        q = clamp_p(pv)
        var = max(n * q * (1.0 - q), 1e-9)
        chi2 += (k - n * q) ** 2 / var
    return chi2


def sim_binomial(rng, n, p):
    if p <= 0.0:
        return 0
    if p >= 1.0:
        return n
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
    assert magic == b"T2161B01" and nrows == N_ROWS
    bits = raw[16:]
    assert len(bits) == (N_ROWS + 7) // 8
    # Unpack full flat bitvector for exact P1 row-for-row comparison
    flat = [((bits[i >> 3] >> (i & 7)) & 1) for i in range(N_ROWS)]
    counts = [[[0] * N_U for _ in range(N_CURVES)] for _ in range(len(CELLS))]
    idx = 0
    total_solved = 0
    for ci in range(len(CELLS)):
        for cidx in range(N_CURVES):
            for ri in range(N_U):
                cnt = sum(flat[idx:idx + N_SEEDS])
                idx += N_SEEDS
                counts[ci][cidx][ri] = cnt
                total_solved += cnt
    return flat, counts, total_solved, len(b85), sha


def main():
    t0 = time.monotonic()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    curves_path = os.path.join(base_dir, "curves_2099.txt")
    packed_path = os.path.join(base_dir, "rows_solved_2161.lzma.b85")
    meta_path = os.path.join(base_dir, "meta2161.json")

    n_curves_ok = certify_curves(curves_path)
    flat, counts, total_solved, packed_bytes, packed_sha = unpack_packed(packed_path)
    if os.path.exists(meta_path):
        meta = json.load(open(meta_path, "r", encoding="utf-8"))
        assert meta["packed"]["sha256"] == packed_sha

    cell_to_idx = {c: i for i, c in enumerate(CELLS)}

    # P1: row-for-row bitvector identity of (k, 16, 4), (k, 16, 8), (k, 16, 16)
    p1_mismatches_4_8 = 0
    p1_mismatches_4_16 = 0
    p1_detail = {}
    for k in KS:
        i4 = cell_to_idx[(k, 16, 4)]
        i8 = cell_to_idx[(k, 16, 8)]
        i16 = cell_to_idx[(k, 16, 16)]
        s4 = flat[i4 * N_ROWS_PER_CELL:(i4 + 1) * N_ROWS_PER_CELL]
        s8 = flat[i8 * N_ROWS_PER_CELL:(i8 + 1) * N_ROWS_PER_CELL]
        s16 = flat[i16 * N_ROWS_PER_CELL:(i16 + 1) * N_ROWS_PER_CELL]
        m48 = sum(1 for a, b in zip(s4, s8) if a != b)
        m416 = sum(1 for a, b in zip(s4, s16) if a != b)
        p1_mismatches_4_8 += m48
        p1_mismatches_4_16 += m416
        p1_detail[str(k)] = {"m4_8": m48, "m4_16": m416}
    p1_pass = (p1_mismatches_4_8 == 0 and p1_mismatches_4_16 == 0)

    ns = [N_PER_U] * N_U
    cell_results = []
    # Fit all 36 cells
    for ci, (k, J, T) in enumerate(CELLS):
        ks = [sum(counts[ci][cidx][ri] for cidx in range(N_CURVES)) for ri in range(N_U)]
        lf = fit_logistic(ks, ns)
        gf = fit_gompertz(ks, ns)
        rf = fit_richards(ks, ns)
        chi2_l = pearson_chi2(ks, ns, lf["ps"])
        chi2_r = pearson_chi2(ks, ns, rf["ps"])

        rng_gof = random.Random(20262161 + ci * 100)
        ge_l = ge_r = 0
        for _ in range(B_GOF):
            ks_l = [0] * N_U
            ks_r = [0] * N_U
            for ri in range(N_U):
                pl, pr = lf["ps"][ri], rf["ps"][ri]
                for _cv in range(N_CURVES):
                    ks_l[ri] += sim_binomial(rng_gof, N_SEEDS, pl)
                    ks_r[ri] += sim_binomial(rng_gof, N_SEEDS, pr)
            fl = fit_logistic(ks_l, ns, warm=lf["raw"])
            if pearson_chi2(ks_l, ns, fl["ps"]) >= chi2_l:
                ge_l += 1
            fr = fit_richards(ks_r, ns, warm=rf["raw"])
            if pearson_chi2(ks_r, ns, fr["ps"]) >= chi2_r:
                ge_r += 1
        p_l = (1 + ge_l) / (B_GOF + 1)
        p_r = (1 + ge_r) / (B_GOF + 1)

        rng_ci = random.Random(20263161 + ci * 100)
        nus = []
        for _ in range(B_CI):
            pick = [rng_ci.randrange(N_CURVES) for _ in range(N_CURVES)]
            ks_b = [sum(counts[ci][cidx][ri] for cidx in pick) for ri in range(N_U)]
            nus.append(fit_richards(ks_b, ns, warm=rf["raw"])["nu"])
        nus.sort()
        ci_nu = [round(nus[int(0.025 * (len(nus) - 1))], 4), round(nus[int(0.975 * (len(nus) - 1))], 4)]

        daic_log = rf["aic"] - lf["aic"]
        daic_gomp = rf["aic"] - gf["aic"]
        cell_results.append({
            "k": k, "J": J, "T": T, "ks": ks,
            "chi2_log": round(chi2_l, 4), "p_log": round(p_l, 5), "log_rej": p_l < 0.05,
            "chi2_rich": round(chi2_r, 4), "p_rich": round(p_r, 5),
            "rich_acc": (p_r >= 0.05) or (daic_log <= -10.0),
            "nu": round(rf["nu"], 4), "ci_nu": ci_nu, "nu_ci_gt1": (rf["nu"] > 1.0 and ci_nu[0] > 1.0),
            "b": round(rf["b"], 4), "x0": round(rf["x0"], 4),
            "daic_log": round(daic_log, 3), "daic_gomp": round(daic_gomp, 3),
            "aic_log": round(lf["aic"], 3), "aic_rich": round(rf["aic"], 3), "aic_gomp": round(gf["aic"], 3),
            "rich_beats_log": daic_log < 0.0, "rich_beats_gomp": daic_gomp < 0.0,
        })

    # P2: collapse the 3 duplicate triples (k, 16, 4/8/16) -> keep T=4 representative (30 unique cells)
    collapsed = [cr for cr in cell_results if not (cr["J"] == 16 and cr["T"] in (8, 16))]
    assert len(collapsed) == 30
    c_log_rej = sum(1 for cr in collapsed if cr["log_rej"])
    c_rich_acc = sum(1 for cr in collapsed if cr["rich_acc"])
    c_nu_ci_gt1 = sum(1 for cr in collapsed if cr["nu_ci_gt1"])
    c_rich_beats_log = sum(1 for cr in collapsed if cr["rich_beats_log"])
    c_rich_beats_gomp = sum(1 for cr in collapsed if cr["rich_beats_gomp"])
    all_log_rej = sum(1 for cr in cell_results if cr["log_rej"])
    all_rich_acc = sum(1 for cr in cell_results if cr["rich_acc"])
    all_nu_ci_gt1 = sum(1 for cr in cell_results if cr["nu_ci_gt1"])
    p2_pass = (c_log_rej >= 24 and c_rich_acc >= 29 and c_nu_ci_gt1 >= 28)

    # P3: J-scaling across all 36 cells
    mean_nu_by_J = {}
    for J in JS:
        vals = [cr["nu"] for cr in cell_results if cr["J"] == J]
        mean_nu_by_J[str(J)] = round(sum(vals) / len(vals), 4)
    ordering_ok = (mean_nu_by_J["16"] > mean_nu_by_J["4"] > mean_nu_by_J["1"])

    xs_j = [math.log(cr["J"]) for cr in cell_results]
    ys_nu = [math.log(cr["nu"]) for cr in cell_results]
    mx = sum(xs_j) / len(xs_j)
    my = sum(ys_nu) / len(ys_nu)
    sxx = sum((x - mx) ** 2 for x in xs_j)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs_j, ys_nu))
    beta = sxy / sxx
    alpha = my - beta * mx
    ss_res = sum((y - (alpha + beta * x)) ** 2 for x, y in zip(xs_j, ys_nu))
    ss_tot = sum((y - my) ** 2 for y in ys_nu)
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 0.0
    prefactor = math.exp(alpha)

    nu_map = {(cr["k"], cr["J"], cr["T"]): cr["nu"] for cr in cell_results}
    g16_gt_4 = sum(1 for k in KS for T in TS if nu_map[(k, 16, T)] > nu_map[(k, 4, T)])
    g16_gt_1 = sum(1 for k in KS for T in TS if nu_map[(k, 16, T)] > nu_map[(k, 1, T)])
    g4_gt_1 = sum(1 for k in KS for T in TS if nu_map[(k, 4, T)] > nu_map[(k, 1, T)])
    beta_ok = (0.15 <= beta <= 0.45)
    p3_pass = (ordering_ok and beta_ok and g16_gt_4 >= 9)

    if p1_pass and p2_pass and p3_pass:
        verdict = "supports"
    elif (not p1_pass) or (not p2_pass) or (not ordering_ok) or (not beta_ok) or (g16_gt_4 <= 6):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    if "--write-full" in sys.argv:
        full_path = os.path.join(base_dir, "results_t2161.json")
        with open(full_path, "w", encoding="utf-8") as f:
            json.dump({
                "task": "T-2161",
                "verdict": verdict,
                "p1": {"pass": p1_pass, "mismatches_4_8": p1_mismatches_4_8, "mismatches_4_16": p1_mismatches_4_16, "by_k": p1_detail},
                "p2": {
                    "pass": p2_pass,
                    "collapsed_30": {"log_rej": c_log_rej, "rich_acc": c_rich_acc, "nu_ci_gt1": c_nu_ci_gt1, "rich_beats_log": c_rich_beats_log, "rich_beats_gomp": c_rich_beats_gomp},
                    "all_36": {"log_rej": all_log_rej, "rich_acc": all_rich_acc, "nu_ci_gt1": all_nu_ci_gt1},
                },
                "p3": {
                    "pass": p3_pass, "mean_nu_by_J": mean_nu_by_J, "ordering_ok": ordering_ok,
                    "beta": round(beta, 4), "r2": round(r2, 4), "prefactor": round(prefactor, 4),
                    "g16_gt_4": g16_gt_4, "g16_gt_1": g16_gt_1, "g4_gt_1": g4_gt_1,
                },
                "cells": cell_results,
            }, f, indent=2)

    elapsed = round(time.monotonic() - t0, 2)
    out = {
        "ok": True,
        "task": "T-2161",
        "verdict": verdict,
        "curves_certified": n_curves_ok,
        "rows": N_ROWS,
        "solved_verified": total_solved,
        "packed_bytes": packed_bytes,
        "packed_sha256": packed_sha,
        "p1_pass": p1_pass,
        "p1_mismatches_4_8": p1_mismatches_4_8,
        "p1_mismatches_4_16": p1_mismatches_4_16,
        "p2_pass": p2_pass,
        "c30_log_rej": c_log_rej,
        "c30_rich_acc": c_rich_acc,
        "c30_nu_ci_gt1": c_nu_ci_gt1,
        "c30_rich_beats_log": c_rich_beats_log,
        "c30_rich_beats_gomp": c_rich_beats_gomp,
        "all36_log_rej": all_log_rej,
        "all36_rich_acc": all_rich_acc,
        "all36_nu_ci_gt1": all_nu_ci_gt1,
        "p3_pass": p3_pass,
        "mean_nu_by_J": mean_nu_by_J,
        "ordering_ok": ordering_ok,
        "beta": round(beta, 4),
        "r2": round(r2, 4),
        "prefactor": round(prefactor, 4),
        "g16_gt_4": g16_gt_4,
        "g16_gt_1": g16_gt_1,
        "g4_gt_1": g4_gt_1,
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
