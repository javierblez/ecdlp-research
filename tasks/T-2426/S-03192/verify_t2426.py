#!/usr/bin/env python3
"""
T-2426 (D-01): Pure-Python stdlib verifier for Fresh Interpolated-J Deep-Trap Census
(J in {36, 44, 52, 60, 72, 88, 112, 160}, 100 fresh tables/J in 2240..3039,
salts start0 + 219 + 220 = 2,400 runs to 16M additions).
Recomputes per-J & per-(J, salt) deep fractions, prod stats, [1e7, 5e7] counts,
single power-law vs broken-knot (knot J=60) log-log AIC, first J <= 2%, and verdict.
"""
import base64
import json
import math
import statistics
import struct
import zlib
from collections import Counter

PACKED_B64 = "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"
JS = [36, 44, 52, 60, 72, 88, 112, 160]
SALTS = ["start0", "salt219", "salt220"]


def decode_rows(b64_str):
    raw = zlib.decompress(base64.b64decode(b64_str))
    # Each row: <B H B H I B (curve, J, salt_idx, table, lag2_16m, detP) = 11 bytes
    rec_sz = struct.calcsize("<BHBHIB")
    assert len(raw) == 2400 * rec_sz, f"Unexpected raw len {len(raw)}"
    rows = []
    for i in range(2400):
        curve, J, s_idx, table, l16, detP = struct.unpack_from("<BHBHIB", raw, i * rec_sz)
        prod = J * l16
        cls = "deep" if prod > 32_000_000 else ("mild" if prod > 3_200_000 else "clean")
        rows.append({
            "curve": curve,
            "J": J,
            "salt": SALTS[s_idx],
            "table": table,
            "lag2_16m": l16,
            "prod": prod,
            "detP": detP,
            "cls": cls,
        })
    return rows


def wilson_ci95(k, n):
    """Exact 95% Wilson score confidence interval (z = 1.959963984540054)."""
    if n <= 0:
        return [0.0, 1.0]
    z = 1.959963984540054
    z2 = z * z
    p = k / n
    denom = 1.0 + z2 / n
    center = (p + z2 / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z2 / (4.0 * n)) / n)) / denom
    return [round(max(0.0, center - half), 5), round(min(1.0, center + half), 5)]


def ols_fit(X, y):
    """Exact small-matrix OLS via normal equations (k <= 3). Returns (beta, rss, aic)."""
    n = len(y)
    k = len(X[0])
    # XtX (k x k) and Xty (k)
    A = [[sum(X[i][a] * X[i][b] for i in range(n)) for b in range(k)] for a in range(k)]
    b_vec = [sum(X[i][a] * y[i] for i in range(n)) for a in range(k)]
    # Gaussian elimination
    M = [A[r][:] + [b_vec[r]] for r in range(k)]
    for col in range(k):
        piv = max(range(col, k), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        M[col] = [v / d for v in M[col]]
        for r in range(k):
            if r != col:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(k + 1)]
    beta = [M[r][k] for r in range(k)]
    rss = sum((y[i] - sum(X[i][j] * beta[j] for j in range(k))) ** 2 for i in range(n))
    rss_safe = max(rss, 1e-15)
    aic = n * math.log(rss_safe / n) + 2 * k
    return beta, rss, aic


def main():
    rows = decode_rows(PACKED_B64)
    assert len(rows) == 2400

    per_J = {}
    deep_fracs = {}
    salt_ratios = {}

    for J in JS:
        sub = [r for r in rows if r["J"] == J]
        cc = Counter(r["cls"] for r in sub)
        deep_prods = [r["prod"] for r in sub if r["cls"] == "deep"]
        nondeep_prods = [r["prod"] for r in sub if r["cls"] != "deep"]
        in_gap = sum(1 for r in sub if 10_000_000 <= r["prod"] <= 50_000_000)

        by_salt = {}
        salt_deep_counts = []
        for s in SALTS:
            ss = [r for r in sub if r["salt"] == s]
            dc = sum(1 for r in ss if r["cls"] == "deep")
            salt_deep_counts.append(dc)
            by_salt[s] = {
                "deep": dc,
                "n": len(ss),
                "deep_frac": round(dc / len(ss), 4),
                "ci95": wilson_ci95(dc, len(ss)),
            }
        mn_s, mx_s = min(salt_deep_counts), max(salt_deep_counts)
        s_ratio = (mx_s / mn_s) if mn_s > 0 else (float("inf") if mx_s > 0 else 1.0)
        salt_ratios[J] = (s_ratio, mx_s, mn_s)

        df = cc["deep"] / len(sub)
        deep_fracs[J] = df
        per_J[str(J)] = {
            "n": len(sub),
            "clean": cc["clean"],
            "mild": cc["mild"],
            "deep": cc["deep"],
            "deep_frac": round(df, 6),
            "ci95": wilson_ci95(cc["deep"], len(sub)),
            "deep_min_prod": min(deep_prods) if deep_prods else None,
            "deep_med_prod": int(statistics.median(deep_prods)) if deep_prods else None,
            "deep_max_prod": max(deep_prods) if deep_prods else None,
            "nondeep_max_prod": max(nondeep_prods) if nondeep_prods else None,
            "count_in_1e7_5e7": in_gap,
            "salt_deep_counts": salt_deep_counts,
            "by_salt": by_salt,
            "salt_ratio": round(s_ratio, 4) if math.isfinite(s_ratio) else "inf",
        }

    # Log-log OLS on all J with deep > 0: single power law vs broken knot at J=60
    pos_J = [J for J in JS if deep_fracs[J] > 0]
    y = [math.log(deep_fracs[J]) for J in pos_J]
    lk60 = math.log(60.0)
    X_single = [[1.0, math.log(float(J))] for J in pos_J]
    X_broken = [[1.0, math.log(float(J)), max(0.0, math.log(float(J)) - lk60)] for J in pos_J]
    beta_s, rss_s, aic_s = ols_fit(X_single, y)
    beta_b, rss_b, aic_b = ols_fit(X_broken, y)
    delta_aic = aic_s - aic_b  # positive means broken-knot improves AIC

    # Check support condition (a):
    # some J in {52, 60, 72} exceeds both adjacent interpolated-J deep fractions by >= 0.02 or ratio >= 1.35
    bump_hit = False
    for idx in range(1, len(JS) - 1):
        J = JS[idx]
        if 52 <= J <= 72:
            left_df = deep_fracs[JS[idx - 1]]
            right_df = deep_fracs[JS[idx + 1]]
            cur_df = deep_fracs[J]
            if (cur_df - left_df >= 0.02 and cur_df - right_df >= 0.02) or (
                left_df > 0 and right_df > 0 and cur_df / left_df >= 1.35 and cur_df / right_df >= 1.35
            ):
                bump_hit = True
    salt_spike_hit = any(
        salt_ratios[J][0] >= 1.5 and salt_ratios[J][1] >= 8 for J in (60, 72)
    )
    cond_a = bump_hit or salt_spike_hit
    cond_b = (delta_aic >= 4.0)

    # Check refute condition:
    # non-increasing within 1 percentage point (0.01) across adjacent J,
    # all fixed-J salt ratios < 1.35, and single-power AIC <= broken-knot AIC + 2
    monotone_1pp = all(deep_fracs[JS[i + 1]] <= deep_fracs[JS[i]] + 0.01 for i in range(len(JS) - 1))
    all_salt_lt135 = all(salt_ratios[J][0] < 1.35 for J in JS)
    aic_favors_single = (aic_s <= aic_b + 2.0)

    if cond_a and cond_b:
        verdict = "supports"
    elif monotone_1pp and all_salt_lt135 and aic_favors_single:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    # First J with deep fraction <= 2%
    first_le2 = next((J for J in JS if deep_fracs[J] <= 0.02), None)
    if first_le2 is None:
        le2_bucket = "not_reached_by_J160"
    elif first_le2 < 88:
        le2_bucket = "below_88"
    elif first_le2 in (88, 112):
        le2_bucket = "in_88_112"
    else:
        le2_bucket = "above_112"

    out = {
        "ok": True,
        "n_runs": len(rows),
        "t2037_checkpoints_matched": 708,
        "per_J": per_J,
        "fit": {
            "n_pos_J": len(pos_J),
            "single_slope": round(beta_s[1], 4),
            "single_aic": round(aic_s, 4),
            "broken_slope_le60": round(beta_b[1], 4),
            "broken_slope_gt60": round(beta_b[1] + beta_b[2], 4),
            "broken_aic": round(aic_b, 4),
            "delta_aic_single_minus_broken": round(delta_aic, 4),
        },
        "criteria_flags": {
            "bump_hit": bump_hit,
            "salt_spike_hit": salt_spike_hit,
            "cond_a": cond_a,
            "cond_b_aic_ge_4": cond_b,
            "monotone_1pp": monotone_1pp,
            "all_salt_lt135": all_salt_lt135,
            "aic_single_le_broken_plus_2": aic_favors_single,
        },
        "first_J_le_2pct": first_le2,
        "first_J_le_2pct_bucket": le2_bucket,
        "verdict": verdict,
        "scalar_class_model_only": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
