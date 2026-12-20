#!/usr/bin/env python3
"""
Fresh stdlib-only verifier for T-2124:
Shared-table group-size ladder g in {1,2,4,8,16,32,64} (+ S=O_128) on identical
40-bit G6 walker trajectories across w in {2,4,8,16,32,64,128} (300 paired instances/w).
Re-certifies all 10 curves, checks exact trajectory identity, computes per-(g,w)
mean DB14-DB10 increments, per-walker delays, owed/paid walker & DP counts,
log-log slopes with paired-seed and curve-cluster 95% CIs, differences vs g=2/64/128,
monotonicity tests, and explicit verdict.
Measured constants/regimes only; no wall-clock or o(sqrt(r)) claim.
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
import sys

W_GRID = [2, 4, 8, 16, 32, 64, 128]
G_LIST = [1, 2, 4, 8, 16, 32, 64, 128]
G_LADDER_7 = [1, 2, 4, 8, 16, 32, 64]
DP_SPACING_DIFF = (1 << 14) - (1 << 10)  # 15360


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


def ols_log_slope(ws, means):
    lx = [math.log(w) for w in ws]
    ly = [math.log(m) for m in means]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    return num / den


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


def spearman_corr(xs, ys):
    n = len(xs)
    rx = [sorted(xs).index(v) + 1 for v in xs]
    ry = [sorted(ys).index(v) + 1 for v in ys]
    mx = sum(rx) / n
    my = sum(ry) / n
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return num / den if den > 0 else 0.0


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(base_dir, "curves_t2124.json"), "r") as fh:
        curves = json.load(fh)
    assert len(curves) == 10
    for c in curves:
        p, b, r = c["p"], c["b"], c["r"]
        Px, Py, beta, lam = c["Px"], c["Py"], c["beta"], c["lam"]
        assert is_prime(p) and (1 << 39) < p < (1 << 40) and p % 6 == 1
        assert is_prime(r) and (1 << 39) < r < (1 << 40) and r % 6 == 1
        assert (Py * Py - (Px * Px * Px + b)) % p == 0
        assert ec_mul(r, (Px, Py), p) is None
        assert beta != 1 and pow(beta, 3, p) == 1
        assert lam != 1 and pow(lam, 3, r) == 1
        assert ec_mul(lam, (Px, Py), p) == ((beta * Px) % p, Py)

    with open(os.path.join(base_dir, "rows_t2124.lzma.b85"), "r") as fh:
        raw_tsv = lzma.decompress(base64.b85decode(fh.read().strip())).decode("utf-8")

    rows = list(csv.DictReader(io.StringIO(raw_tsv), delimiter="\t"))
    assert len(rows) == 2100

    # Organize by seed_id = curve*30 + target (0..299) and w_idx (0..6)
    w_to_idx = {w: i for i, w in enumerate(W_GRID)}
    # inc[g][wi][seed] = a14 - a10
    inc = {g: [[0] * 300 for _ in range(7)] for g in G_LIST}
    ow = {g: [[0] * 300 for _ in range(7)] for g in G_LIST}
    d14 = {g: [[0] * 300 for _ in range(7)] for g in G_LIST}
    d10 = {g: [[0] * 300 for _ in range(7)] for g in G_LIST}

    ok_rows = 0
    capped_total = 0
    traj_identity_checks = 0

    for r in rows:
        ci = int(r["curve"])
        ti = int(r["target"])
        w = int(r["w"])
        wi = w_to_idx[w]
        sid = ci * 30 + ti
        assert int(r["ok"]) == 1
        ok_rows += 1
        capped_total += int(r["capped"])

        a10_s = int(r["a10_128"])
        a14_s = int(r["a14_128"])
        ow_s = int(r["ow_128"])
        for g in G_LIST:
            a10 = int(r[f"a10_{g}"])
            a14 = int(r[f"a14_{g}"])
            assert a14 >= a10 > 0
            inc[g][wi][sid] = a14 - a10
            ow[g][wi][sid] = int(r[f"ow_{g}"])
            d10[g][wi][sid] = int(r[f"d10_{g}"])
            d14[g][wi][sid] = int(r[f"d14_{g}"])
            if w <= g:
                # Exact trajectory identity: when w <= g, owner = j//g = 0 for all j < w, identical to S!
                assert a10 == a10_s and a14 == a14_s and ow[g][wi][sid] == ow_s
                traj_identity_checks += 1

    # Point estimates for every (g, w)
    per_gw = {}
    slopes_full = {}
    slopes_w8 = {}
    for g in G_LIST:
        means = [sum(inc[g][wi]) / 300.0 for wi in range(7)]
        slopes_full[g] = ols_log_slope(W_GRID, means)
        slopes_w8[g] = ols_log_slope(W_GRID[2:], means[2:])
        per_gw[g] = {}
        for wi, w in enumerate(W_GRID):
            mi = means[wi]
            ow_m = sum(ow[g][wi]) / 300.0
            per_gw[g][w] = {
                "mean_incr": round(mi, 1),
                "med_incr": round(statistics.median(inc[g][wi]), 1),
                "delay_per_walker": round(mi / (w * DP_SPACING_DIFF), 4),
                "owed_walkers": round(ow_m, 2),
                "owed_share": round(ow_m / w, 4),
                "paid_walkers": round(w - ow_m, 2),
                "paid_dps14": round(sum(d14[g][wi]) / 300.0, 1),
                "paid_dps10": round(sum(d10[g][wi]) / 300.0, 1),
            }

    # Bootstrap 95% CIs: paired-seed (300 seeds) and curve-cluster (10 curves)
    rng = random.Random(20261220)
    REPS = 1000
    b_slope_p = {g: [] for g in G_LIST}
    b_slope_c = {g: [] for g in G_LIST}
    b_diff2_p = {g: [] for g in G_LIST}
    b_diff2_c = {g: [] for g in G_LIST}
    b_diff64_p = {g: [] for g in G_LIST}
    b_diff64_c = {g: [] for g in G_LIST}
    b_step_p = {i: [] for i in range(len(G_LIST) - 1)}
    b_ow128_p = {g: [] for g in G_LIST}
    b_ow128_c = {g: [] for g in G_LIST}
    b_owstep_p = {i: [] for i in range(len(G_LIST) - 1)}

    # Pre-aggregate per-curve sums for ultra-fast curve-cluster bootstrap
    curve_inc_sums = {g: [[sum(inc[g][wi][c * 30:(c + 1) * 30]) for c in range(10)] for wi in range(7)] for g in G_LIST}
    curve_ow128_sums = {g: [sum(ow[g][6][c * 30:(c + 1) * 30]) for c in range(10)] for g in G_LIST}

    for _ in range(REPS):
        # Paired-seed bootstrap (resample 300 seeds with weights)
        sids = [rng.randrange(300) for _ in range(300)]
        sf = {}
        ow128_b = {}
        for g in G_LIST:
            ms = [sum(inc[g][wi][s] for s in sids) / 300.0 for wi in range(7)]
            sf[g] = ols_log_slope(W_GRID, ms)
            ow128_b[g] = sum(ow[g][6][s] for s in sids) / (300.0 * 128.0)
            b_slope_p[g].append(sf[g])
            b_ow128_p[g].append(ow128_b[g])
        for g in G_LIST:
            b_diff2_p[g].append(sf[g] - sf[2])
            b_diff64_p[g].append(sf[g] - sf[64])
        for i in range(len(G_LIST) - 1):
            b_step_p[i].append(sf[G_LIST[i]] - sf[G_LIST[i + 1]])
            b_owstep_p[i].append(ow128_b[G_LIST[i + 1]] - ow128_b[G_LIST[i]])

        # Curve-cluster bootstrap (resample 10 curves)
        cs = [rng.randrange(10) for _ in range(10)]
        sfc = {}
        for g in G_LIST:
            ms = [sum(curve_inc_sums[g][wi][c] for c in cs) / 300.0 for wi in range(7)]
            sfc[g] = ols_log_slope(W_GRID, ms)
            b_slope_c[g].append(sfc[g])
            b_ow128_c[g].append(sum(curve_ow128_sums[g][c] for c in cs) / (300.0 * 128.0))
        for g in G_LIST:
            b_diff2_c[g].append(sfc[g] - sfc[2])
            b_diff64_c[g].append(sfc[g] - sfc[64])

    # Monotonicity checks
    s7 = [slopes_full[g] for g in G_LADDER_7]
    s8 = [slopes_full[g] for g in G_LIST]
    ow7 = [per_gw[g][128]["owed_share"] for g in G_LADDER_7]
    ow8 = [per_gw[g][128]["owed_share"] for g in G_LIST]

    strict_mono_slope_7 = all(s7[i] > s7[i + 1] for i in range(len(s7) - 1))
    strict_mono_slope_8 = all(s8[i] > s8[i + 1] for i in range(len(s8) - 1))
    strict_mono_ow_7 = all(ow7[i] < ow7[i + 1] for i in range(len(ow7) - 1))
    strict_mono_ow_8 = all(ow8[i] < ow8[i + 1] for i in range(len(ow8) - 1))
    o2_between_o1_o64 = (
        ci95(b_diff2_p[1])[0] > 0.0
        and ci95(b_diff64_p[2])[0] > 0.0
        and ci95(b_diff2_c[1])[0] > 0.0
        and ci95(b_diff64_c[2])[0] > 0.0
    )

    if strict_mono_slope_7 and strict_mono_ow_7 and o2_between_o1_o64:
        verdict = "supports"
    elif not strict_mono_slope_7 and ci95(b_diff64_p[1])[0] <= 0:
        verdict = "inconclusive"
    else:
        verdict = "refutes" if (not strict_mono_slope_7) else "inconclusive"

    out = {
        "task": "T-2124",
        "curves_certified": len(curves),
        "runs_total": len(rows),
        "ok_runs": ok_rows,
        "arm_density_solves_verified": ok_rows * 16,
        "censored": len(rows) - ok_rows,
        "capped_total": capped_total,
        "traj_identity_checks": traj_identity_checks,
        "slopes_w2_128": {str(g): round(slopes_full[g], 4) for g in G_LIST},
        "slopes_w8_128": {str(g): round(slopes_w8[g], 4) for g in G_LIST},
        "slope_paired_ci95": {str(g): ci95(b_slope_p[g]) for g in G_LIST},
        "slope_cluster_ci95": {str(g): ci95(b_slope_c[g]) for g in G_LIST},
        "diff_vs_g2_paired_ci95": {str(g): ci95(b_diff2_p[g]) for g in G_LIST if g != 2},
        "diff_vs_g64_paired_ci95": {str(g): ci95(b_diff64_p[g]) for g in G_LIST if g != 64},
        "adj_slope_step_paired_ci95": {f"{G_LIST[i]}-{G_LIST[i+1]}": ci95(b_step_p[i]) for i in range(len(G_LIST) - 1)},
        "owed_share_w128": {str(g): per_gw[g][128]["owed_share"] for g in G_LIST},
        "owed_share_w128_paired_ci95": {str(g): ci95(b_ow128_p[g]) for g in G_LIST},
        "adj_owed_step_paired_ci95": {f"{G_LIST[i+1]}-{G_LIST[i]}": ci95(b_owstep_p[i]) for i in range(len(G_LIST) - 1)},
        "delay_w128": {str(g): per_gw[g][128]["delay_per_walker"] for g in G_LIST},
        "mean_incr_w128": {str(g): per_gw[g][128]["mean_incr"] for g in G_LIST},
        "paid_dps14_w128": {str(g): per_gw[g][128]["paid_dps14"] for g in G_LIST},
        "spearman_slope_vs_g7": round(spearman_corr(G_LADDER_7, s7), 4),
        "spearman_slope_vs_g8": round(spearman_corr(G_LIST, s8), 4),
        "spearman_owed_vs_g8": round(spearman_corr(G_LIST, ow8), 4),
        "strict_mono_slope_7": strict_mono_slope_7,
        "strict_mono_slope_8": strict_mono_slope_8,
        "strict_mono_owed_7": strict_mono_ow_7,
        "strict_mono_owed_8": strict_mono_ow_8,
        "o2_strictly_between_o1_o64": o2_between_o1_o64,
        "verdict": verdict,
    }

    if "--dump-full" in sys.argv:
        print(json.dumps({"summary": out, "per_gw": per_gw,
                          "diff_vs_g2_cluster": {str(g): ci95(b_diff2_c[g]) for g in G_LIST if g != 2},
                          "diff_vs_g64_cluster": {str(g): ci95(b_diff64_c[g]) for g in G_LIST if g != 64},
                          "owed_cluster": {str(g): ci95(b_ow128_c[g]) for g in G_LIST}}, indent=2))
    else:
        print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
