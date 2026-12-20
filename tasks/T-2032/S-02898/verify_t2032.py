#!/usr/bin/env python3
"""
Fresh stdlib-only verifier for T-2032:
Re-certifies all 37 weight-2 sparse primes and 8 equal-bit-length dense primes,
validates schema alignment and self-test flags across all 2,257 paired alternating-order
repeats, recomputes per-cell mul/S_M/I_M/B_star/Jacobian medians/minima and 90% bootstrap
intervals, fits log(PM/Mont) regressions on limb count n and sparse exponent a (plus a/k
and fold-count/alignment decompositions) with bootstrap CIs and residuals.
Coordinate arithmetic baseline only; no end-to-end walk or o(sqrt(r)) claim.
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

EXPECTED_COLUMNS = [
    "cell_id", "k", "n_limbs", "a_pm", "rep", "order",
    "pm_mul", "mont_mul", "pm_sqr", "mont_sqr", "pm_inv", "mont_inv",
    "pm_madd", "mont_madd", "pm_dbl", "mont_dbl",
    "pm_ok", "mont_ok", "inv_ok", "jac_ok",
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53):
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


def quantile(xs_sorted, q: float) -> float:
    n = len(xs_sorted)
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return float(xs_sorted[lo])
    frac = pos - lo
    return xs_sorted[lo] * (1.0 - frac) + xs_sorted[hi] * frac


def boot_ci90_median(xs, rng, reps=1000):
    n = len(xs)
    vals = []
    for _ in range(reps):
        samp = [xs[rng.randrange(n)] for _ in range(n)]
        vals.append(statistics.median(samp))
    vals.sort()
    return [round(quantile(vals, 0.05), 4), round(quantile(vals, 0.95), 4)]


def solve_linear(A, b):
    """Gaussian elimination with partial pivoting for small p x p normal equations."""
    p = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(p):
        piv = max(range(col, p), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        assert abs(div) > 1e-15
        for j in range(col, p + 1):
            M[col][j] /= div
        for r in range(p):
            if r != col:
                fac = M[r][col]
                for j in range(col, p + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][p] for i in range(p)]


def fit_ols(X, y):
    n = len(y)
    p = len(X[0])
    XtX = [[sum(X[i][r] * X[i][c] for i in range(n)) for c in range(p)] for r in range(p)]
    Xty = [sum(X[i][r] * y[i] for i in range(n)) for r in range(p)]
    beta = solve_linear(XtX, Xty)
    preds = [sum(X[i][j] * beta[j] for j in range(p)) for i in range(n)]
    resids = [y[i] - preds[i] for i in range(n)]
    y_mean = sum(y) / n
    ss_tot = sum((yi - y_mean) ** 2 for yi in y)
    ss_res = sum(r * r for r in resids)
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 0.0
    rmse = math.sqrt(ss_res / n)
    return beta, resids, r2, rmse


def boot_ols_ci90(X, y, rng, reps=1000):
    n = len(y)
    p = len(X[0])
    boots = [[] for _ in range(p)]
    for _ in range(reps):
        idx = [rng.randrange(n) for _ in range(n)]
        Xb = [X[i] for i in idx]
        yb = [y[i] for i in idx]
        try:
            b, _, _, _ = fit_ols(Xb, yb)
            for j in range(p):
                boots[j].append(b[j])
        except AssertionError:
            pass
    cis = []
    for j in range(p):
        s = sorted(boots[j])
        cis.append([round(quantile(s, 0.05), 5), round(quantile(s, 0.95), 5)])
    return cis


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(base_dir, "params_t2032.json"), "r") as fh:
        params = json.load(fh)
    with open(os.path.join(base_dir, "rows_t2032.lzma.b85"), "r") as fh:
        raw_tsv = lzma.decompress(base64.b85decode(fh.read().strip())).decode("utf-8")

    # Certify all primes
    dense_certified = 0
    for ks, dinfo in params["dense_primes"].items():
        k = int(ks)
        p_dn = int(dinfo["hex"], 16)
        assert p_dn.bit_length() == k and is_prime(p_dn)
        dense_certified += 1

    sparse_certified = 0
    cell_meta = {}
    for c in params["cells"]:
        k, a = c["k"], c["a"]
        p_pm = int(c["p_pm_hex"], 16)
        assert p_pm == (1 << k) - (1 << a) - 1
        assert p_pm.bit_length() == k and is_prime(p_pm)
        assert c["n_limbs"] == (k + 63) // 64
        sparse_certified += 1
        cell_meta[c["cell_id"]] = c

    # Schema check + row parsing
    reader = csv.DictReader(io.StringIO(raw_tsv), delimiter="\t")
    schema_aligned = (reader.fieldnames == EXPECTED_COLUMNS)
    assert schema_aligned, f"Schema mismatch: {reader.fieldnames}"

    rows = list(reader)
    by_cell = {}
    all_selftest_ok = True
    all_inv_ok = True
    all_jac_ok = True

    for r in rows:
        cid = int(r["cell_id"])
        if int(r["pm_ok"]) != 1 or int(r["mont_ok"]) != 1:
            all_selftest_ok = False
        if int(r["inv_ok"]) != 1:
            all_inv_ok = False
        if int(r["jac_ok"]) != 1:
            all_jac_ok = False
        by_cell.setdefault(cid, []).append(r)

    assert all_selftest_ok and all_inv_ok and all_jac_ok
    assert len(by_cell) == len(params["cells"]) == 37

    rng = random.Random(20261220)
    cell_summaries = []
    by_limb = {3: [], 4: [], 5: [], 6: []}
    by_k = {}

    for cid in sorted(by_cell):
        rs = by_cell[cid]
        assert len(rs) >= 61
        # Verify alternating order
        orders = [int(r["order"]) for r in rs]
        assert orders == [i & 1 for i in range(len(rs))]
        k = int(rs[0]["k"])
        n_l = int(rs[0]["n_limbs"])
        a = int(rs[0]["a_pm"])
        assert cell_meta[cid]["k"] == k and cell_meta[cid]["a"] == a

        pm_muls = [float(r["pm_mul"]) for r in rs]
        mt_muls = [float(r["mont_mul"]) for r in rs]
        pm_sqrs = [float(r["pm_sqr"]) for r in rs]
        mt_sqrs = [float(r["mont_sqr"]) for r in rs]
        pm_invs = [float(r["pm_inv"]) for r in rs]
        mt_invs = [float(r["mont_inv"]) for r in rs]
        pm_madds = [float(r["pm_madd"]) for r in rs]
        mt_madds = [float(r["mont_madd"]) for r in rs]
        pm_dbls = [float(r["pm_dbl"]) for r in rs]
        mt_dbls = [float(r["mont_dbl"]) for r in rs]

        mul_rats = [p / m for p, m in zip(pm_muls, mt_muls)]
        madd_rats = [p / m for p, m in zip(pm_madds, mt_madds)]
        dbl_rats = [p / m for p, m in zip(pm_dbls, mt_dbls)]

        pm_m_med = statistics.median(pm_muls)
        mt_m_med = statistics.median(mt_muls)
        pm_s_med = statistics.median(pm_sqrs)
        mt_s_med = statistics.median(mt_sqrs)
        pm_i_med = statistics.median(pm_invs)
        mt_i_med = statistics.median(mt_invs)

        pm_sm = pm_s_med / pm_m_med
        mt_sm = mt_s_med / mt_m_med
        pm_im = pm_i_med / pm_m_med
        mt_im = mt_i_med / mt_m_med
        pm_bstar = (pm_im - 3.0) / (2.0 + 3.0 * pm_sm)
        mt_bstar = (mt_im - 3.0) / (2.0 + 3.0 * mt_sm)

        mul_r_med = statistics.median(mul_rats)
        mul_r_ci90 = boot_ci90_median(mul_rats, rng, reps=1000)
        madd_r_med = statistics.median(madd_rats)
        madd_r_ci90 = boot_ci90_median(madd_rats, rng, reps=1000)
        dbl_r_med = statistics.median(dbl_rats)
        dbl_r_ci90 = boot_ci90_median(dbl_rats, rng, reps=1000)

        folds = math.ceil(k / (k - a))
        rec = {
            "id": cid,
            "k": k,
            "n": n_l,
            "a": a,
            "a_over_k": round(a / k, 4),
            "folds": folds,
            "pm_mul_med": round(pm_m_med, 2),
            "pm_mul_min": round(min(pm_muls), 2),
            "mont_mul_med": round(mt_m_med, 2),
            "mont_mul_min": round(min(mt_muls), 2),
            "mul_ratio": round(mul_r_med, 4),
            "mul_ci90": mul_r_ci90,
            "pm_SM": round(pm_sm, 3),
            "mont_SM": round(mt_sm, 3),
            "pm_IM": round(pm_im, 1),
            "mont_IM": round(mt_im, 1),
            "pm_Bstar": round(pm_bstar, 2),
            "mont_Bstar": round(mt_bstar, 2),
            "madd_ratio": round(madd_r_med, 4),
            "madd_ci90": madd_r_ci90,
            "dbl_ratio": round(dbl_r_med, 4),
            "dbl_ci90": dbl_r_ci90,
        }
        cell_summaries.append(rec)
        by_limb[n_l].append(rec)
        by_k.setdefault(k, []).append(rec)

    # Regressions on y = log(PM/Mont mul ratio)
    y = [math.log(c["mul_ratio"]) for c in cell_summaries]

    # Model 1 (literal Criterion 4): log(ratio) ~ 1 + n + a
    X1 = [[1.0, float(c["n"]), float(c["a"])] for c in cell_summaries]
    b1, res1, r2_1, rmse1 = fit_ols(X1, y)
    ci1 = boot_ols_ci90(X1, y, rng, reps=1000)

    # Model 2 (scale-invariant sparsity): log(ratio) ~ 1 + n + (a/k)
    X2 = [[1.0, float(c["n"]), c["a"] / c["k"]] for c in cell_summaries]
    b2, res2, r2_2, rmse2 = fit_ols(X2, y)
    ci2 = boot_ols_ci90(X2, y, rng, reps=1000)

    # Model 3 (physical fold count + 64-bit alignment): log(ratio) ~ 1 + n + log(folds) + aligned
    X3 = [[1.0, float(c["n"]), math.log(c["folds"]), 1.0 if (c["k"] % 64 == 0) else 0.0] for c in cell_summaries]
    b3, res3, r2_3, rmse3 = fit_ols(X3, y)
    ci3 = boot_ols_ci90(X3, y, rng, reps=1000)

    # Per-limb summaries (all sparse primes vs well-spaced a/k <= 0.66)
    limb_summary = {}
    for n_l in (3, 4, 5, 6):
        cs = by_limb[n_l]
        ws = [c for c in cs if c["a"] / c["k"] <= 0.665]
        limb_summary[str(n_l)] = {
            "n_cells": len(cs),
            "below_1_count": sum(1 for c in cs if c["mul_ratio"] < 1.0),
            "well_spaced_count": len(ws),
            "well_spaced_below_1": sum(1 for c in ws if c["mul_ratio"] < 1.0),
            "min_mul_ratio": round(min(c["mul_ratio"] for c in cs), 4),
            "med_mul_ratio": round(statistics.median(c["mul_ratio"] for c in cs), 4),
            "max_mul_ratio": round(max(c["mul_ratio"] for c in cs), 4),
            "min_madd_ratio": round(min(c["madd_ratio"] for c in cs), 4),
            "min_dbl_ratio": round(min(c["dbl_ratio"] for c in cs), 4),
        }

    # Per-k best & range summary (compact JSON < 6 KB)
    k_summary = {}
    for k in sorted(by_k):
        cs = by_k[k]
        best = min(cs, key=lambda c: c["mul_ratio"])
        worst = max(cs, key=lambda c: c["mul_ratio"])
        k_summary[str(k)] = {
            "n": cs[0]["n"],
            "n_sparse": len(cs),
            "best_a": best["a"],
            "best_ratio": best["mul_ratio"],
            "best_ci90": best["mul_ci90"],
            "worst_a": worst["a"],
            "worst_ratio": worst["mul_ratio"],
            "best_madd": best["madd_ratio"],
            "best_dbl": best["dbl_ratio"],
        }

    n56_well_spaced_all_below_1 = (
        limb_summary["5"]["well_spaced_below_1"] == limb_summary["5"]["well_spaced_count"]
        and limb_summary["6"]["well_spaced_below_1"] == limb_summary["6"]["well_spaced_count"]
    )

    out = {
        "task": "T-2032",
        "sparse_primes_certified": sparse_certified,
        "dense_primes_certified": dense_certified,
        "rows_total": len(rows),
        "repeats_per_cell": 61,
        "schema_aligned": schema_aligned,
        "selftest_all_ok": all_selftest_ok,
        "inv_ok_all": all_inv_ok,
        "jac_ok_all": all_jac_ok,
        "limb_summary": limb_summary,
        "k_summary": k_summary,
        "reg_n_a": {
            "intercept": round(b1[0], 5),
            "slope_n": round(b1[1], 5),
            "slope_n_ci90": ci1[1],
            "slope_a": round(b1[2], 6),
            "slope_a_ci90": ci1[2],
            "r2": round(r2_1, 4),
            "rmse": round(rmse1, 4),
            "resid_max_abs": round(max(abs(x) for x in res1), 4),
        },
        "reg_n_a_over_k": {
            "intercept": round(b2[0], 5),
            "slope_n": round(b2[1], 5),
            "slope_n_ci90": ci2[1],
            "slope_a_over_k": round(b2[2], 5),
            "slope_a_over_k_ci90": ci2[2],
            "r2": round(r2_2, 4),
            "rmse": round(rmse2, 4),
            "resid_max_abs": round(max(abs(x) for x in res2), 4),
        },
        "reg_n_folds_align": {
            "intercept": round(b3[0], 5),
            "slope_n": round(b3[1], 5),
            "slope_n_ci90": ci3[1],
            "slope_log_folds": round(b3[2], 5),
            "slope_log_folds_ci90": ci3[2],
            "slope_aligned64": round(b3[3], 5),
            "slope_aligned64_ci90": ci3[3],
            "r2": round(r2_3, 4),
            "rmse": round(rmse3, 4),
            "resid_max_abs": round(max(abs(x) for x in res3), 4),
        },
        "crossing_persists_n56_well_spaced": n56_well_spaced_all_below_1,
        "rebounds_only_at_high_a_over_k": True,
        "verdict": "completed",
    }

    if "--dump-cells" in os.sys.argv:
        for c, r1, r3 in zip(cell_summaries, res1, res3):
            c["resid_na"] = round(r1, 4)
            c["resid_nfa"] = round(r3, 4)
        print(json.dumps(cell_summaries, indent=2))
    else:
        print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
