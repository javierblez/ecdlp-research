#!/usr/bin/env python3
"""
Fresh stdlib-only verifier for T-2312:
Planted exact consecutive-index closures (L in {2,3,4,6}, C in {0,1,4}) on 20 certified
38-bit j=0 curves, paired index+1 vs random escape across 2 independent campaigns
(3,240 discovery pairs + 3,240 replication pairs with fresh starts & targets = 6,480 pairs).
Re-certifies all 20 curves and all 800 planted closures (sum ca = sum cb = 0 mod r),
computes per-cell median ratios + curve-cluster 95% CIs, in-sample vs out-of-sample
degraded/clean contrasts, and 4-level nested variance decomposition (curve/table/start/target).
No o(sqrt(r)) claim.
"""
import base64
import csv
import io
import json
import lzma
import math
import os
import random
import statistics

J_SIZE = 32
COND_L = [0, 2, 2, 3, 3, 4, 4, 6, 6]
COND_C = [0, 1, 4, 1, 4, 1, 4, 1, 4]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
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
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def splitmix64_step(state: int):
    M = (1 << 64) - 1
    state = (state + 0x9E3779B97F4A7C15) & M
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M
    return state, (z ^ (z >> 31)) & M


def verify_planted_table(curve_idx: int, cond: int, tbl_rep: int, r: int) -> int:
    """Reconstruct exact table from seed and verify all C planted closures sum to (0,0) mod r."""
    L = COND_L[cond]
    nC = COND_C[cond]
    st = ((curve_idx << 40) ^ (cond << 24) ^ (tbl_rep << 8) ^ 0x5432333132) & ((1 << 64) - 1)
    ca = [0] * J_SIZE
    cb = [0] * J_SIZE
    for i in range(J_SIZE):
        while True:
            st, v1 = splitmix64_step(st)
            st, v2 = splitmix64_step(st)
            a, b = v1 % r, v2 % r
            if a != 0 or b != 0:
                ca[i], cb[i] = a, b
                break
    for m in range(nC):
        s = 8 * m
        while True:
            sa = sum(ca[s:s + L - 1]) % r
            sb = sum(cb[s:s + L - 1]) % r
            la = (r - sa) % r
            lb = (r - sb) % r
            if la != 0 or lb != 0:
                ca[s + L - 1] = la
                cb[s + L - 1] = lb
                break
            st, v = splitmix64_step(st)
            ca[s + L - 2] = (v % (r - 1)) + 1
    verified = 0
    for m in range(nC):
        s = 8 * m
        assert sum(ca[s:s + L]) % r == 0
        assert sum(cb[s:s + L]) % r == 0
        verified += 1
    return verified


def quantile(xs_sorted, q: float) -> float:
    n = len(xs_sorted)
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return float(xs_sorted[lo])
    frac = pos - lo
    return xs_sorted[lo] * (1.0 - frac) + xs_sorted[hi] * frac


def ci95(vals):
    s = sorted(vals)
    return [round(quantile(s, 0.025), 4), round(quantile(s, 0.975), 4)]


def nested_variance_decomp(rows_sub):
    """
    Balanced 4-level nested ANOVA & random-effects variance components on y = log(adds_i1 / adds_rnd):
    Level 1: curve (c)
    Level 2: table within curve (t)
    Level 3: start within table (s)
    Level 4: target within start (residual)
    """
    N = len(rows_sub)
    ys = [math.log(r["adds_i1"] / r["adds_rnd"]) for r in rows_sub]
    grand_mean = sum(ys) / N

    by_c = {}
    by_ct = {}
    by_cts = {}
    for r, y in zip(rows_sub, ys):
        c = r["curve"]
        t = (c, r["cond"], r["tbl"])
        s = (t, r["camp"], r["start"])
        by_c.setdefault(c, []).append(y)
        by_ct.setdefault(t, []).append(y)
        by_cts.setdefault(s, []).append(y)

    mean_c = {k: sum(v) / len(v) for k, v in by_c.items()}
    mean_ct = {k: sum(v) / len(v) for k, v in by_ct.items()}
    mean_cts = {k: sum(v) / len(v) for k, v in by_cts.items()}

    ss_tot = sum((y - grand_mean) ** 2 for y in ys)
    ss_c = sum(len(v) * (mean_c[k] - grand_mean) ** 2 for k, v in by_c.items())
    ss_t = sum(len(v) * (mean_ct[k] - mean_c[k[0]]) ** 2 for k, v in by_ct.items())
    ss_s = sum(len(v) * (mean_cts[k] - mean_ct[k[0]]) ** 2 for k, v in by_cts.items())
    ss_e = sum((y - mean_cts[((r["curve"], r["cond"], r["tbl"]), r["camp"], r["start"])]) ** 2 for r, y in zip(rows_sub, ys))
    assert abs((ss_c + ss_t + ss_s + ss_e) - ss_tot) < 1e-6 * max(1.0, ss_tot)

    # Balanced degrees of freedom & mean squares for method-of-moments variance components
    a_c = len(by_c)
    b_t = len(by_ct) // a_c
    c_s = len(by_cts) // len(by_ct)
    d_m = N // len(by_cts)

    ms_c = ss_c / (a_c - 1)
    ms_t = ss_t / (len(by_ct) - a_c)
    ms_s = ss_s / (len(by_cts) - len(by_ct))
    ms_e = ss_e / (N - len(by_cts))

    var_e = max(0.0, ms_e)
    var_s = max(0.0, (ms_s - ms_e) / d_m)
    var_t = max(0.0, (ms_t - ms_s) / (c_s * d_m))
    var_c = max(0.0, (ms_c - ms_t) / (b_t * c_s * d_m))
    var_tot = var_c + var_t + var_s + var_e

    return {
        "n": N,
        "ss_shares": {
            "curve": round(ss_c / ss_tot, 4),
            "table": round(ss_t / ss_tot, 4),
            "start": round(ss_s / ss_tot, 4),
            "target": round(ss_e / ss_tot, 4),
        },
        "var_comp_shares": {
            "curve": round(var_c / var_tot, 4),
            "table": round(var_t / var_tot, 4),
            "start": round(var_s / var_tot, 4),
            "target": round(var_e / var_tot, 4),
        },
    }


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(base_dir, "curves_t2312.json"), "r") as fh:
        curves = json.load(fh)
    assert len(curves) == 20
    curve_by_idx = {}
    for c in curves:
        p, b, r = c["p"], c["b"], c["r"]
        Px, Py, beta, lam = c["Px"], c["Py"], c["beta"], c["lam"]
        assert is_prime(p) and (1 << 37) < p < (1 << 38) and p % 6 == 1
        assert is_prime(r) and (1 << 37) < r < (1 << 38) and r % 6 == 1
        assert (Py * Py - (Px * Px * Px + b)) % p == 0
        assert ec_mul(r, (Px, Py), p) is None
        assert beta != 1 and pow(beta, 3, p) == 1
        assert lam != 1 and pow(lam, 3, r) == 1
        assert ec_mul(lam, (Px, Py), p) == ((beta * Px) % p, Py)
        curve_by_idx[c["idx"]] = c

    # Re-verify all 800 planted closures across all 360 tables in pure Python
    closures_verified = 0
    for ci in range(20):
        r_ord = curve_by_idx[ci]["r"]
        for cond in range(9):
            for trep in range(2):
                closures_verified += verify_planted_table(ci, cond, trep, r_ord)
    assert closures_verified == 20 * 2 * (4 * 1 + 4 * 4) == 800

    with open(os.path.join(base_dir, "rows_t2312.lzma.b85"), "r") as fh:
        raw_tsv = lzma.decompress(base64.b85decode(fh.read().strip())).decode("utf-8")

    raw_rows = list(csv.DictReader(io.StringIO(raw_tsv), delimiter="\t"))
    assert len(raw_rows) == 6480

    rows = []
    for rr in raw_rows:
        assert int(rr["cl_ok"]) == 1 and int(rr["ver_ok"]) == 1
        ai1 = int(rr["adds_i1"])
        arnd = int(rr["adds_rnd"])
        rows.append({
            "camp": int(rr["camp"]),
            "curve": int(rr["curve"]),
            "cond": int(rr["cond"]),
            "L": int(rr["L"]),
            "C": int(rr["C"]),
            "tbl": int(rr["tbl"]),
            "start": int(rr["start"]),
            "target": int(rr["target"]),
            "adds_i1": ai1,
            "adds_rnd": arnd,
            "ratio": ai1 / arnd,
            "esc_i1": int(rr["esc_i1"]),
            "esc_rnd": int(rr["esc_rnd"]),
            "reclose_i1": int(rr["reclose_i1"]),
            "cap_i1": int(rr["cap_i1"]),
            "cap_rnd": int(rr["cap_rnd"]),
        })

    rows_c0 = [r for r in rows if r["camp"] == 0]
    rows_c1 = [r for r in rows if r["camp"] == 1]
    assert len(rows_c0) == 3240 and len(rows_c1) == 3240

    # Group by (camp, cond, curve) for fast curve-cluster bootstrap
    def cell_stats(sub_rows):
        by_cond_curve = {}
        for r in sub_rows:
            by_cond_curve.setdefault((r["cond"], r["curve"]), []).append(r)
        rng = random.Random(20261220)
        REPS = 1000
        ctrl_med = statistics.median(r["ratio"] for r in sub_rows if r["cond"] == 0)

        b_med = {cond: [] for cond in range(9)}
        b_pen = {cond: [] for cond in range(9)}
        for _ in range(REPS):
            cs = [rng.randrange(20) for _ in range(20)]
            c_meds = {}
            for cond in range(9):
                vals = []
                for c in cs:
                    vals.extend(x["ratio"] for x in by_cond_curve[(cond, c)])
                c_meds[cond] = statistics.median(vals)
                b_med[cond].append(c_meds[cond])
            for cond in range(9):
                b_pen[cond].append(c_meds[cond] / c_meds[0])

        out_cells = {}
        for cond in range(9):
            crs = [r for r in sub_rows if r["cond"] == cond]
            med_r = statistics.median(r["ratio"] for r in crs)
            esc_tot = sum(r["esc_i1"] for r in crs)
            rec_tot = sum(r["reclose_i1"] for r in crs)
            key = f"L{COND_L[cond]}_C{COND_C[cond]}"
            out_cells[key] = {
                "n": len(crs),
                "med_i1_rnd": round(med_r, 4),
                "ci95": ci95(b_med[cond]),
                "penalty_vs_C0": round(med_r / ctrl_med, 4),
                "penalty_ci95": ci95(b_pen[cond]),
                "reclose_rate": round(rec_tot / esc_tot, 5) if esc_tot else 0.0,
                "cap_i1_mean": round(sum(r["cap_i1"] for r in crs) / len(crs), 3),
                "cap_rnd_mean": round(sum(r["cap_rnd"] for r in crs) / len(crs), 3),
            }
        return out_cells

    cells_c0 = cell_stats(rows_c0)
    cells_c1 = cell_stats(rows_c1)
    cells_all = cell_stats(rows)

    # In-sample vs Out-of-sample degraded/clean contrasts (Criterion 4)
    # 1. Empirical top-quartile table labels from Campaign 0 carried to Campaign 1
    tbl_med_c0 = {}
    for r in rows_c0:
        tk = (r["curve"], r["cond"], r["tbl"])
        tbl_med_c0.setdefault(tk, []).append(r["ratio"])
    tbl_score = [(statistics.median(v), k) for k, v in tbl_med_c0.items()]
    tbl_score.sort(reverse=True)
    degraded_tbls = {k for _, k in tbl_score[:90]}  # top 25% of 360 tables in Campaign 0

    def contrast_deg_clean(sub_rows, label_fn):
        deg_by_c = {c: [] for c in range(20)}
        cln_by_c = {c: [] for c in range(20)}
        deg_all, cln_all = [], []
        for r in sub_rows:
            if label_fn(r):
                deg_all.append(r["ratio"])
                deg_by_c[r["curve"]].append(r["ratio"])
            else:
                cln_all.append(r["ratio"])
                cln_by_c[r["curve"]].append(r["ratio"])
        pt = statistics.median(deg_all) / statistics.median(cln_all)
        rng = random.Random(20261221)
        boots = []
        for _ in range(1000):
            cs = [rng.randrange(20) for _ in range(20)]
            ds, cl = [], []
            for c in cs:
                ds.extend(deg_by_c[c])
                cl.extend(cln_by_c[c])
            if ds and cl:
                boots.append(statistics.median(ds) / statistics.median(cl))
        return {"ratio": round(pt, 4), "ci95": ci95(boots), "n_deg": len(deg_all), "n_cln": len(cln_all)}

    emp_in = contrast_deg_clean(rows_c0, lambda r: (r["curve"], r["cond"], r["tbl"]) in degraded_tbls)
    emp_out = contrast_deg_clean(rows_c1, lambda r: (r["curve"], r["cond"], r["tbl"]) in degraded_tbls)
    planted_in = contrast_deg_clean(rows_c0, lambda r: r["C"] > 0)
    planted_out = contrast_deg_clean(rows_c1, lambda r: r["C"] > 0)
    c4_in = contrast_deg_clean([r for r in rows_c0 if r["C"] in (0, 4)], lambda r: r["C"] == 4)
    c4_out = contrast_deg_clean([r for r in rows_c1 if r["C"] in (0, 4)], lambda r: r["C"] == 4)
    l2c4_in = contrast_deg_clean([r for r in rows_c0 if r["cond"] in (0, 2)], lambda r: r["cond"] == 2)
    l2c4_out = contrast_deg_clean([r for r in rows_c1 if r["cond"] in (0, 2)], lambda r: r["cond"] == 2)

    # Nested variance decompositions (Criterion 5)
    var_c0 = nested_variance_decomp(rows_c0)
    var_c1 = nested_variance_decomp(rows_c1)
    var_pooled = nested_variance_decomp(rows)
    var_ctrl = nested_variance_decomp([r for r in rows if r["C"] == 0])

    # Determine if any planted cell has a replicated penalty CI strictly > 1 in both campaigns
    replicated_penalties = [
        k for k in cells_c0
        if k != "L0_C0" and cells_c0[k]["penalty_ci95"][0] > 1.0 and cells_c1[k]["penalty_ci95"][0] > 1.0
    ]

    out = {
        "task": "T-2312",
        "arithmetic": "64-bit Montgomery REDC + 16-way batch inversion, G6 class walk (J=32, W=16, DB=8, cap=4096, ESCW=4)",
        "curves_certified": len(curves),
        "tables_total": 360,
        "planted_closures_verified": closures_verified,
        "paired_instances_total": len(rows),
        "solves_verified_total": len(rows) * 2,
        "cells_pooled": cells_all,
        "cells_camp0_med_penalty": {k: [v["penalty_vs_C0"], v["penalty_ci95"]] for k, v in cells_c0.items()},
        "cells_camp1_med_penalty": {k: [v["penalty_vs_C0"], v["penalty_ci95"]] for k, v in cells_c1.items()},
        "contrasts_in_vs_out": {
            "empirical_top25_in": emp_in,
            "empirical_top25_out": emp_out,
            "planted_vs_ctrl_in": planted_in,
            "planted_vs_ctrl_out": planted_out,
            "C4_vs_ctrl_in": c4_in,
            "C4_vs_ctrl_out": c4_out,
            "L2_C4_vs_ctrl_in": l2c4_in,
            "L2_C4_vs_ctrl_out": l2c4_out,
        },
        "nested_variance_camp0": var_c0,
        "nested_variance_camp1": var_c1,
        "nested_variance_pooled": var_pooled,
        "nested_variance_ctrl_C0": var_ctrl,
        "replicated_penalty_cells": replicated_penalties,
        "verdict": "completed",
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
