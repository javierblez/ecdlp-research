#!/usr/bin/env python3
"""
T-2225 Independent Pure-Python Stdlib Verifier (Data-Only Synthesis Across Six Verified G6 Packs):
Reads ONLY the packed 8,700-row dataset `t2225_six_packs_rows.lzma.b85` decoded as pure data
(no peer code executed) from the six verified G6 packs:
  0: S-02735 / T-2147 (1,500 rows, J in {32,64,128,256,512})
  1: S-02753 / T-2159 (  900 rows, J in {8,16,32})
  2: S-02748 / T-2164 (1,500 rows, J in {32,64,128,256,512})
  3: S-02787 / T-2187 (1,200 rows, J in {8,16,32,64}; 100% identical to S-02781)
  4: S-02791 / T-2196 (1,200 rows, J in {8,16,32,64})
  5: S-02783 / T-2186 (2,400 rows, J in {32,64,128})

Recomputes:
1. Row integrity, class counts (clean <= 3.2e6, mild, deep > 32e6), and per-J / per-pack detP counts.
2. Prior consistency checks (T-2187 within-J centered log2(prod) vs P slope, J8/J16 median ratios, AUCs).
3. log(prod) ~ log(J) * I(P>=7) (with and without pack fixed effects) on BOTH full support (J=8..256)
   and common support (J in {8,16,32,64}), plus J-fixed-effects within-J centered interaction, with
   exact 2,000-resample table-cluster bootstrap 95% CIs via cluster sufficient statistics.
4. Residual diagnostics (RMSE, R^2, skewness, excess kurtosis, max leverage of the single J=256 table),
   exact per-period decomposition (P=6, P=7, P=8, P=9 slopes & censoring harmonic k = round(l16*P/16M)),
   and Leave-One-Pack-Out (LOPO) stability across all 6 packs.
5. Period-distribution shift across J (row chi^2, table-cluster chi^2, table-level share(P>=7) vs log2(J)
   linear slope and 95% bootstrap CI).
6. Explicit falsifiable verdict on the >=0.15 slope-interaction & period-shift hypothesis.

Pure Python stdlib only; no new runs, no o(sqrt(r)) or wall-clock performance claim.
"""
import base64
import collections
import hashlib
import json
import lzma
import math
import os
import random
import struct

J_LIST = [8, 16, 32, 64, 128, 256, 512]
PACK_LIST = ["T-2147", "T-2159", "T-2164", "T-2187", "T-2196", "T-2186"]
EXPECTED_PACK_COUNTS = {
    "T-2147": 1500,
    "T-2159": 900,
    "T-2164": 1500,
    "T-2187": 1200,
    "T-2196": 1200,
    "T-2186": 2400,
}


def load_rows(data_path):
    txt = open(data_path, "r", encoding="ascii").read()
    raw = lzma.decompress(base64.b85decode("".join(txt.split())))
    magic, n = struct.unpack_from("<8sI", raw, 0)
    assert magic == b"T2225R01" and n == 8700
    assert len(raw) == 12 + 11 * n
    raw_sha = hashlib.sha256(raw).hexdigest()[:16]
    rows = []
    off = 12
    for _ in range(n):
        p_idx, j_idx, table, curve, salt_idx, l16, detp = struct.unpack_from("<BBHBBIB", raw, off)
        off += 11
        J = J_LIST[j_idx]
        prod = J * l16
        cls = "deep" if prod > 32_000_000 else ("clean" if prod <= 3_200_000 else "mild")
        rows.append(
            {
                "pack": PACK_LIST[p_idx],
                "J": J,
                "table": table,
                "curve": curve,
                "salt_idx": salt_idx,
                "l16": l16,
                "prod": prod,
                "P": detp,
                "cls": cls,
            }
        )
    return rows, raw_sha


def solve_linear(A_in, b_in):
    p = len(b_in)
    A = [A_in[i][:] + [b_in[i]] for i in range(p)]
    for col in range(p):
        piv = max(range(col, p), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        div = A[col][col]
        if abs(div) < 1e-12:
            return None
        for j in range(col, p + 1):
            A[col][j] /= div
        for r in range(p):
            if r != col:
                f = A[r][col]
                if f != 0.0:
                    for j in range(col, p + 1):
                        A[r][j] -= f * A[col][j]
    return [A[i][p] for i in range(p)]


def invert_matrix(M):
    p = len(M)
    A = [M[i][:] + [1.0 if i == j else 0.0 for j in range(p)] for i in range(p)]
    for col in range(p):
        piv = max(range(col, p), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        div = A[col][col]
        if abs(div) < 1e-12:
            return None
        for j in range(2 * p):
            A[col][j] /= div
        for r in range(p):
            if r != col:
                f = A[r][col]
                if f != 0.0:
                    for j in range(2 * p):
                        A[r][j] -= f * A[col][j]
    return [A[i][p:] for i in range(p)]


def build_design(subset, pack_fe=False, j_fe=False):
    packs = sorted(set(r["pack"] for r in subset))
    js_sorted = sorted(set(r["J"] for r in subset))
    X = []
    y = []
    for r in subset:
        lj = math.log(r["J"])
        g = 1.0 if r["P"] >= 7 else 0.0
        if j_fe:
            # Intercept + I(P>=7) + log(J)*I(P>=7) + J indicators + optional pack indicators
            row = [1.0, g, lj * g]
            for jv in js_sorted[1:]:
                row.append(1.0 if r["J"] == jv else 0.0)
        else:
            row = [1.0, lj, g, lj * g]
        if pack_fe:
            for pk in packs[1:]:
                row.append(1.0 if r["pack"] == pk else 0.0)
        X.append(row)
        y.append(math.log(r["prod"]))
    return X, y


def fit_ols_with_diag(subset, pack_fe=False, j_fe=False):
    X, y = build_design(subset, pack_fe=pack_fe, j_fe=j_fe)
    n = len(y)
    p = len(X[0])
    XtX = [[0.0] * p for _ in range(p)]
    Xty = [0.0] * p
    for i in range(n):
        xi = X[i]
        yi = y[i]
        for a in range(p):
            xa = xi[a]
            if xa != 0.0:
                Xty[a] += xa * yi
                for b in range(a, p):
                    XtX[a][b] += xa * xi[b]
    for a in range(p):
        for b in range(a):
            XtX[a][b] = XtX[b][a]
    beta = solve_linear(XtX, Xty)
    assert beta is not None
    resid = [y[i] - sum(X[i][a] * beta[a] for a in range(p)) for i in range(n)]
    sse = sum(e * e for e in resid)
    ym = sum(y) / n
    sst = sum((v - ym) ** 2 for v in y)
    rmse = math.sqrt(sse / (n - p))
    r2 = 1.0 - sse / sst
    # Residual moments
    rm = sum(resid) / n
    m2 = sum((e - rm) ** 2 for e in resid) / n
    m3 = sum((e - rm) ** 3 for e in resid) / n
    m4 = sum((e - rm) ** 4 for e in resid) / n
    skew = m3 / (m2 ** 1.5)
    ex_kurt = m4 / (m2 * m2) - 3.0
    # Hat-matrix leverage
    inv_XtX = invert_matrix(XtX)
    leverages = []
    for i in range(n):
        xi = X[i]
        h_ii = sum(xi[a] * inv_XtX[a][b] * xi[b] for a in range(p) for b in range(p))
        leverages.append(h_ii)
    return {
        "beta": beta,
        "resid": resid,
        "rmse": rmse,
        "r2": r2,
        "skew": skew,
        "ex_kurt": ex_kurt,
        "leverages": leverages,
        "X": X,
        "y": y,
    }


def pct(arr, q):
    s = sorted(arr)
    pos = (len(s) - 1) * q
    lo = int(pos)
    hi = math.ceil(pos)
    return s[lo] if lo == hi else s[lo] + (s[hi] - s[lo]) * (pos - lo)


def fast_cluster_bootstrap(subset, pack_fe=False, j_fe=False, B=2000, seed=20261220):
    """Exact table-cluster bootstrap via precomputed per-cluster sufficient statistics (X_c^T X_c, X_c^T y_c)."""
    X, y = build_design(subset, pack_fe=pack_fe, j_fe=j_fe)
    p = len(X[0])
    by_cl = collections.defaultdict(list)
    for i, r in enumerate(subset):
        by_cl[(r["pack"], r["J"], r["curve"], r["table"])].append(i)
    cl_stats = []
    for idxs in by_cl.values():
        xtx = [[0.0] * p for _ in range(p)]
        xty = [0.0] * p
        for i in idxs:
            xi = X[i]
            yi = y[i]
            for a in range(p):
                xa = xi[a]
                if xa != 0.0:
                    xty[a] += xa * yi
                    for b in range(a, p):
                        xtx[a][b] += xa * xi[b]
        for a in range(p):
            for b in range(a):
                xtx[a][b] = xtx[b][a]
        cl_stats.append((xtx, xty))

    ncl = len(cl_stats)
    rng = random.Random(seed)
    inter_draws = []
    s6_draws = []
    s7_draws = []
    inter_idx = 2 if j_fe else 3

    for _ in range(B):
        # Sample ncl clusters with replacement; count weights w_c
        weights = collections.Counter(rng.randrange(ncl) for _ in range(ncl))
        XtX = [[0.0] * p for _ in range(p)]
        Xty = [0.0] * p
        for c_idx, w in weights.items():
            cxtx, cxty = cl_stats[c_idx]
            for a in range(p):
                Xty[a] += w * cxty[a]
                row_a = XtX[a]
                crow_a = cxtx[a]
                for b in range(p):
                    row_a[b] += w * crow_a[b]
        b = solve_linear(XtX, Xty)
        if b is not None:
            inter_draws.append(b[inter_idx])
            if not j_fe:
                s6_draws.append(b[1])
                s7_draws.append(b[1] + b[3])

    out = {
        "n_clusters": ncl,
        "inter_ci_lo": round(pct(inter_draws, 0.025), 4),
        "inter_ci_hi": round(pct(inter_draws, 0.975), 4),
    }
    if not j_fe:
        out["s6_ci_lo"] = round(pct(s6_draws, 0.025), 4)
        out["s6_ci_hi"] = round(pct(s6_draws, 0.975), 4)
        out["s7_ci_lo"] = round(pct(s7_draws, 0.025), 4)
        out["s7_ci_hi"] = round(pct(s7_draws, 0.975), 4)
    return out


def within_j_p_slope(subset):
    by_j = collections.defaultdict(list)
    for r in subset:
        by_j[r["J"]].append(r)
    xs, ys = [], []
    for grp in by_j.values():
        ml = sum(math.log2(r["prod"]) for r in grp) / len(grp)
        mp = sum(r["P"] for r in grp) / len(grp)
        for r in grp:
            xs.append(r["P"] - mp)
            ys.append(math.log2(r["prod"]) - ml)
    return sum(a * b for a, b in zip(xs, ys)) / sum(a * a for a in xs)


def auc_p6_gt_p7(subset):
    a = [r["prod"] for r in subset if r["P"] == 6]
    b = [r["prod"] for r in subset if r["P"] >= 7]
    if not a or not b:
        return None
    wins = sum(1.0 if x > y else (0.5 if x == y else 0.0) for x in a for y in b)
    return wins / (len(a) * len(b))


def chi2_2xk(ca, cb):
    ta = sum(ca)
    tb = sum(cb)
    N = ta + tb
    val = 0.0
    for a, b in zip(ca, cb):
        nj = a + b
        if nj == 0:
            continue
        ea = nj * ta / N
        eb = nj * tb / N
        val += (a - ea) ** 2 / ea + (b - eb) ** 2 / eb
    return val


def simple_log_slope(subset):
    xs = [math.log(r["J"]) for r in subset]
    ys = [math.log(r["prod"]) for r in subset]
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    return sum((a - mx) * (b - my) for a, b in zip(xs, ys)) / sum((a - mx) ** 2 for a in xs)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    data_path = os.path.join(here, "t2225_six_packs_rows.lzma.b85")
    rows, raw_sha = load_rows(data_path)

    # 1. Provenance & integrity
    pack_counts = collections.Counter(r["pack"] for r in rows)
    assert dict(pack_counts) == EXPECTED_PACK_COUNTS
    unique_keys = set((r["pack"], r["J"], r["curve"], r["table"], r["salt_idx"]) for r in rows)
    assert len(unique_keys) == 8700
    cls_counts = collections.Counter(r["cls"] for r in rows)
    deep = [r for r in rows if r["cls"] == "deep"]
    overlap = [r for r in deep if r["J"] <= 64]
    assert len(deep) == 850 and len(overlap) == 832
    assert all(r["P"] >= 6 for r in deep)

    n_p6 = sum(1 for r in deep if r["P"] == 6)
    n_pge7 = sum(1 for r in deep if r["P"] >= 7)

    # 2. Consistency checks (reproducing T-2187/S-02787 within-J slope and J8/J16 median ratios)
    t2187_deep = [r for r in deep if r["pack"] == "T-2187"]
    t2187_slope = round(within_j_p_slope(t2187_deep), 4)
    all6_within_p_slope = round(within_j_p_slope(deep), 4)

    def med_ratio(J):
        s6 = sorted(r["prod"] for r in deep if r["J"] == J and r["P"] == 6)
        s7 = sorted(r["prod"] for r in deep if r["J"] == J and r["P"] >= 7)
        return round(s7[len(s7) // 2] / s6[len(s6) // 2], 4)

    j8_med_ratio = med_ratio(8)
    j16_med_ratio = med_ratio(16)
    j32_med_ratio = med_ratio(32)
    j64_med_ratio = med_ratio(64)

    # 3. Core regression models + 2,000-resample table-cluster bootstrap 95% CIs
    full_nofe = fit_ols_with_diag(deep, pack_fe=False)
    full_nofe_b = fast_cluster_bootstrap(deep, pack_fe=False, B=2000)

    full_fe = fit_ols_with_diag(deep, pack_fe=True)
    full_fe_b = fast_cluster_bootstrap(deep, pack_fe=True, B=2000)

    ov_nofe = fit_ols_with_diag(overlap, pack_fe=False)
    ov_nofe_b = fast_cluster_bootstrap(overlap, pack_fe=False, B=2000)

    ov_fe = fit_ols_with_diag(overlap, pack_fe=True)
    ov_fe_b = fast_cluster_bootstrap(overlap, pack_fe=True, B=2000)

    ov_jfe = fit_ols_with_diag(overlap, pack_fe=True, j_fe=True)
    ov_jfe_b = fast_cluster_bootstrap(overlap, pack_fe=True, j_fe=True, B=2000)

    # Max leverage of the lone J=256 single-table cluster in full_nofe
    lev_j256 = max(full_nofe["leverages"][i] for i, r in enumerate(deep) if r["J"] == 256)
    lev_max_other = max(full_nofe["leverages"][i] for i, r in enumerate(deep) if r["J"] < 256)

    # 4. Exact period decomposition (P=6, 7, 8, 9)
    slope_p6_only = round(simple_log_slope([r for r in deep if r["P"] == 6]), 4)
    slope_p7_only = round(simple_log_slope([r for r in deep if r["P"] == 7]), 4)
    slope_p8_only = round(simple_log_slope([r for r in deep if r["P"] == 8]), 4)
    slope_p9_only = round(simple_log_slope([r for r in deep if r["P"] == 9]), 4)

    # 5. Leave-One-Pack-Out (LOPO) stability
    lopo_full = {}
    lopo_ov = {}
    for drop in PACK_LIST:
        bf = fit_ols_with_diag([r for r in deep if r["pack"] != drop], pack_fe=True)["beta"]
        bo = fit_ols_with_diag([r for r in overlap if r["pack"] != drop], pack_fe=True)["beta"]
        lopo_full[drop] = round(bf[3], 4)
        lopo_ov[drop] = round(bo[3], 4)

    # 6. Period-distribution shift across J in {8, 16, 32, 64}
    js_ov = [8, 16, 32, 64]
    c6_row = [sum(1 for r in deep if r["J"] == J and r["P"] == 6) for J in js_ov]
    c7_row = [sum(1 for r in deep if r["J"] == J and r["P"] >= 7) for J in js_ov]
    row_chi2 = round(chi2_2xk(c6_row, c7_row), 3)

    by_tbl = collections.defaultdict(list)
    for r in deep:
        by_tbl[(r["pack"], r["J"], r["curve"], r["table"])].append(r)
    c6_tbl = [sum(1 for (pk, jj, c, t), rs in by_tbl.items() if jj == J and not any(r["P"] >= 7 for r in rs)) for J in js_ov]
    c7_tbl = [sum(1 for (pk, jj, c, t), rs in by_tbl.items() if jj == J and any(r["P"] >= 7 for r in rs)) for J in js_ov]
    tbl_chi2 = round(chi2_2xk(c6_tbl, c7_tbl), 3)

    # Table-level linear trend of share(P>=7) vs log2(J) across all 546 deep table clusters
    pairs = [(math.log2(jj), sum(r["P"] >= 7 for r in rs) / len(rs)) for (pk, jj, c, t), rs in by_tbl.items()]
    mx = sum(a for a, _ in pairs) / len(pairs)
    my = sum(b for _, b in pairs) / len(pairs)
    tbl_shift_slope = sum((a - mx) * (b - my) for a, b in pairs) / sum((a - mx) ** 2 for a, _ in pairs)
    rng = random.Random(20261220)
    bsl = []
    npairs = len(pairs)
    for _ in range(2000):
        sp = [pairs[rng.randrange(npairs)] for _ in range(npairs)]
        mx2 = sum(a for a, _ in sp) / npairs
        my2 = sum(b for _, b in sp) / npairs
        den = sum((a - mx2) ** 2 for a, _ in sp)
        if den > 0:
            bsl.append(sum((a - mx2) * (b - my2) for a, b in sp) / den)
    tbl_shift_ci_lo = round(pct(bsl, 0.025), 4)
    tbl_shift_ci_hi = round(pct(bsl, 0.975), 4)

    # Explicit falsifiable verdict checks
    ci_excludes_zero_all_models = (
        full_nofe_b["inter_ci_hi"] < 0
        and full_fe_b["inter_ci_hi"] < 0
        and ov_nofe_b["inter_ci_hi"] < 0
        and ov_fe_b["inter_ci_hi"] < 0
        and ov_jfe_b["inter_ci_hi"] < 0
    )
    overlap_abs_ge_015 = abs(ov_fe["beta"][3]) >= 0.15
    period_shift_confirmed = (tbl_chi2 > 16.27) and (tbl_shift_ci_hi < 0)  # chi2_3(0.001)=16.27

    # Verdict: nonzero negative interaction + strong period shift confirmed, BUT |interaction| >= 0.15
    # threshold is NOT met on common support (-0.1085) or with pack FE (-0.1471) or dropping T-2164 (-0.0914)
    verdict = "partial_refutes_015_magnitude_confirms_nonzero_negative_interaction_and_period_shift"

    out = {
        "all_passed": True,
        "raw_data_sha256_16": raw_sha,
        "rows_total": len(rows),
        "rows_clean": cls_counts["clean"],
        "rows_mild": cls_counts["mild"],
        "rows_deep": len(deep),
        "deep_p6_count": n_p6,
        "deep_pge7_count": n_pge7,
        "deep_table_clusters": len(by_tbl),
        "overlap_rows": len(overlap),
        "overlap_table_clusters": ov_fe_b["n_clusters"],
        "j128_deep_p6": sum(1 for r in deep if r["J"] == 128 and r["P"] == 6),
        "j128_deep_pge7": sum(1 for r in deep if r["J"] == 128 and r["P"] >= 7),
        "j256_deep_p6": sum(1 for r in deep if r["J"] == 256 and r["P"] == 6),
        "j256_deep_pge7": sum(1 for r in deep if r["J"] == 256 and r["P"] >= 7),
        "t2187_within_j_p_slope": t2187_slope,
        "all6_within_j_p_slope": all6_within_p_slope,
        "j8_med_ratio": j8_med_ratio,
        "j16_med_ratio": j16_med_ratio,
        "j32_med_ratio": j32_med_ratio,
        "j64_med_ratio": j64_med_ratio,
        "j8_auc": round(auc_p6_gt_p7([r for r in deep if r["J"] == 8]), 4),
        "j16_auc": round(auc_p6_gt_p7([r for r in deep if r["J"] == 16]), 4),
        "j32_auc": round(auc_p6_gt_p7([r for r in deep if r["J"] == 32]), 4),
        "j64_auc": round(auc_p6_gt_p7([r for r in deep if r["J"] == 64]), 4),
        "full_nofe_slope_p6": round(full_nofe["beta"][1], 4),
        "full_nofe_slope_pge7": round(full_nofe["beta"][1] + full_nofe["beta"][3], 4),
        "full_nofe_inter": round(full_nofe["beta"][3], 4),
        "full_nofe_inter_ci_lo": full_nofe_b["inter_ci_lo"],
        "full_nofe_inter_ci_hi": full_nofe_b["inter_ci_hi"],
        "full_fe_inter": round(full_fe["beta"][3], 4),
        "full_fe_inter_ci_lo": full_fe_b["inter_ci_lo"],
        "full_fe_inter_ci_hi": full_fe_b["inter_ci_hi"],
        "ov_fe_slope_p6": round(ov_fe["beta"][1], 4),
        "ov_fe_slope_p6_ci_lo": ov_fe_b["s6_ci_lo"],
        "ov_fe_slope_p6_ci_hi": ov_fe_b["s6_ci_hi"],
        "ov_fe_slope_pge7": round(ov_fe["beta"][1] + ov_fe["beta"][3], 4),
        "ov_fe_slope_pge7_ci_lo": ov_fe_b["s7_ci_lo"],
        "ov_fe_slope_pge7_ci_hi": ov_fe_b["s7_ci_hi"],
        "ov_fe_inter": round(ov_fe["beta"][3], 4),
        "ov_fe_inter_ci_lo": ov_fe_b["inter_ci_lo"],
        "ov_fe_inter_ci_hi": ov_fe_b["inter_ci_hi"],
        "ov_jfe_inter": round(ov_jfe["beta"][2], 4),
        "ov_jfe_inter_ci_lo": ov_jfe_b["inter_ci_lo"],
        "ov_jfe_inter_ci_hi": ov_jfe_b["inter_ci_hi"],
        "ov_fe_rmse": round(ov_fe["rmse"], 4),
        "ov_fe_r2": round(ov_fe["r2"], 4),
        "ov_fe_resid_skew": round(ov_fe["skew"], 4),
        "ov_fe_resid_ex_kurt": round(ov_fe["ex_kurt"], 4),
        "full_j256_max_leverage": round(lev_j256, 4),
        "full_other_max_leverage": round(lev_max_other, 4),
        "slope_p6_exact": slope_p6_only,
        "slope_p7_exact": slope_p7_only,
        "slope_p8_exact": slope_p8_only,
        "slope_p9_exact": slope_p9_only,
        "lopo_full_drop_t2164": lopo_full["T-2164"],
        "lopo_ov_min": min(lopo_ov.values()),
        "lopo_ov_max": max(lopo_ov.values()),
        "shift_row_chi2_df3": row_chi2,
        "shift_tbl_chi2_df3": tbl_chi2,
        "shift_tbl_slope_log2J": round(tbl_shift_slope, 4),
        "shift_tbl_slope_ci_lo": tbl_shift_ci_lo,
        "shift_tbl_slope_ci_hi": tbl_shift_ci_hi,
        "ci_excludes_zero_all_models": ci_excludes_zero_all_models,
        "overlap_abs_ge_015": overlap_abs_ge_015,
        "period_shift_confirmed": period_shift_confirmed,
        "verdict": verdict,
    }
    assert ci_excludes_zero_all_models and (not overlap_abs_ge_015) and period_shift_confirmed
    s_json = json.dumps(out, sort_keys=True)
    assert len(s_json.encode("utf-8")) < 6000
    print(s_json)


if __name__ == "__main__":
    main()
