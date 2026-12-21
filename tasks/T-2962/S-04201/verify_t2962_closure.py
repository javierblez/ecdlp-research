#!/usr/bin/env python3
"""T-2962 closure synthesis verifier (pure stdlib, no peer code is executed).

Input: t2962_synth_pack.b64, the 3,000-row scalar-class G6 grid of the verified T-2962
submissions (annotation pack of S-04094; its first eight fields are the rows of S-03664 and
S-04084). This script decodes the data, recomputes the pre-registered statistics with fresh
code, applies the pre-registered rule unchanged, and then evaluates the entry-time reduction
of its band conjunct and an exact trend test for the P6_(1,2) share.

Pack layout: zlib(base64(text)); 20 curve headers of 32 bytes ("<QQQQ": p, b, r, lam);
3,000 rows of 22 bytes ("<BBHBIIIBI": ci, J, table, salt_idx, lag2_8m, lag2_16m, esc_16m,
detP, det_step).
"""
import base64
import hashlib
import json
import math
import struct
import sys
import time
import zlib

T = 16_000_000
JS = (16, 24, 36, 48, 60, 64, 72, 80, 96, 112)
SYNTH_SHA = "17ec2f27038a7685ab8ebbb1ec7475624da7423d8c46358246028a16e61d8561"
ROWS18_SHA = "3e0365034f821c69266d7b15fb4db8c0b258f0cdc454da204e2d5016cab4d243"
LO, HI = 3.8, 5.1          # pre-registered dmin22/J band, in millions of steps per unit J
Z = 1.959963984540054


def wilson(k, n):
    if n == 0:
        return [0.0, 1.0]
    p = k / n
    den = 1.0 + Z * Z / n
    mid = (p + Z * Z / (2.0 * n)) / den
    half = Z * math.sqrt((p * (1.0 - p) + Z * Z / (4.0 * n)) / n) / den
    return [round(max(0.0, mid - half), 4), round(min(1.0, mid + half), 4)]


def solve(a, b):
    """Solve a small square system by Gaussian elimination with partial pivoting."""
    n = len(b)
    m = [row[:] + [b[i]] for i, row in enumerate(a)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(m[r][c]))
        m[c], m[piv] = m[piv], m[c]
        pv = m[c][c]
        for j in range(c, n + 1):
            m[c][j] /= pv
        for r in range(n):
            if r != c and m[r][c]:
                f = m[r][c]
                for j in range(c, n + 1):
                    m[r][j] -= f * m[c][j]
    return [m[i][n] for i in range(n)]


def ols(xcols, y):
    k = len(xcols)
    n = len(y)
    a = [[sum(xcols[c][i] * xcols[d][i] for i in range(n)) for d in range(k)] for c in range(k)]
    b = [sum(xcols[c][i] * y[i] for i in range(n)) for c in range(k)]
    beta = solve(a, b)
    sse = sum((y[i] - sum(beta[c] * xcols[c][i] for c in range(k))) ** 2 for i in range(n))
    return beta, sse, n * math.log(max(sse / n, 1e-18)) + 2 * k


def fit_models(pts):
    """pts: list of (J, dmin). Models of log(dmin) on x = log(J): linear, knot at 64, step at 64."""
    x = [math.log(j) for j, _ in pts]
    y = [math.log(d) for _, d in pts]
    one = [1.0] * len(x)
    lk = math.log(64.0)
    b_lin, sse_lin, aic_lin = ols([one, x], y)
    _, sse_knot, aic_knot = ols([one, x, [max(0.0, v - lk) for v in x]], y)
    b_step, sse_step, aic_step = ols([one, x, [1.0 if j > 64 else 0.0 for j, _ in pts]], y)
    return {
        "slope": round(b_lin[1], 4), "sse_lin": round(sse_lin, 6), "sse_knot64": round(sse_knot, 6),
        "knot64_daic": round(aic_lin - aic_knot, 3), "sse_step64": round(sse_step, 6),
        "step64_daic": round(aic_lin - aic_step, 3), "step64_coef": round(b_step[2], 4),
    }


def exact_trend(ns, ks, js):
    """Exact conditional test of a trend in the P6_(1,2) share.

    Null: within every J the (1,2) label is exchangeable among the P6 traps, so conditional on
    the per-J totals n_J and the total count K the statistic S = sum_J J * k_J follows the
    multivariate hypergeometric law. The law is computed by exact integer convolution.
    Small S means the (1,2) traps sit at small J (share decays with J).
    """
    K = sum(ks)
    width = K * max(js) // 4 + 1          # all J are multiples of 4
    dp = [[0] * width for _ in range(K + 1)]
    reach = [-1] * (K + 1)                 # largest s with a nonzero cell, per count
    dp[0][0] = 1
    reach[0] = 0
    for n, j in zip(ns, js):
        nd = [[0] * width for _ in range(K + 1)]
        nreach = [-1] * (K + 1)
        shift_unit = j // 4
        for c in range(K + 1):
            if reach[c] < 0:
                continue
            row = dp[c]
            top = min(n, K - c)
            for k in range(top + 1):
                w = math.comb(n, k)
                shift = shift_unit * k
                if shift >= width:
                    break
                tgt = nd[c + k]
                lim = min(reach[c] + 1, width - shift)
                for s in range(lim):
                    v = row[s]
                    if v:
                        tgt[s + shift] += w * v
                if lim - 1 + shift > nreach[c + k]:
                    nreach[c + k] = lim - 1 + shift
        dp, reach = nd, nreach
    last = dp[K]
    total = sum(last)
    s_obs = sum(j * k for j, k in zip(js, ks)) // 4
    le = sum(last[: s_obs + 1])
    ge = sum(last[s_obs:])
    return {"K": K, "allocations": total, "p_le": le / total, "p_ge": ge / total,
            "two_sided": min(1.0, 2.0 * min(le / total, ge / total))}


def main():
    t0 = time.perf_counter()
    text = open("t2962_synth_pack.b64").read().strip()
    assert hashlib.sha256(text.encode()).hexdigest() == SYNTH_SHA, "pack digest mismatch"
    raw = zlib.decompress(base64.b64decode(text))
    curves = [struct.unpack_from("<QQQQ", raw, 32 * i) for i in range(20)]
    assert len(curves) == 20 and len(raw) == 640 + 22 * 3000
    rows = []
    pos = 640
    while pos < len(raw):
        rows.append(struct.unpack_from("<BBHBIIIBI", raw, pos))
        pos += 22
    assert len(rows) == 3000 and pos == len(raw)
    keys = set()
    for ci, j, table, sidx, l8, l16, e16, dp, tau in rows:
        assert 0 <= ci < 20 and j in JS and sidx in (0, 1, 2) and 0 <= dp <= 128
        ji = JS.index(j)
        assert 10000 + 100 * ji <= table < 10000 + 100 * (ji + 1)
        assert (table - (10000 + 100 * ji)) // 5 == ci
        assert 0 <= tau <= T and 0 <= l8 <= l16 <= T
        k = (ci, j, table, sidx)
        assert k not in keys
        keys.add(k)
    # Provenance: the first eight fields re-packed as 18-byte rows reproduce the decompressed
    # payload of the S-03664 and S-04084 packs (same grid, bit for bit).
    r18 = bytearray(raw[:640])
    for r in rows:
        r18 += struct.pack("<BBHBIIIB", *r[:8])
    rows18_sha = hashlib.sha256(r18).hexdigest()
    assert rows18_sha == ROWS18_SHA

    # Pre-registered classification.
    def cls(r):
        dl = r[5] - r[4]
        if r[7] == 6 and 1_200_000 <= dl <= 1_450_000:
            return "12"
        if r[7] == 6 and 2_500_000 <= dl <= 2_800_000:
            return "22"
        if r[7] == 6 and dl >= 500_000:
            return "6x"
        return None

    by_j = {}
    pts22, pts_pool = [], []
    resid22, resid12, mismatch = [], [], 0
    mismatch_rows = []
    for j in JS:
        jr = [r for r in rows if r[1] == j]
        p12 = [r for r in jr if cls(r) == "12"]
        p22 = [r for r in jr if cls(r) == "22"]
        p6 = [r for r in jr if cls(r) is not None]
        oth = sum(1 for r in jr if r[7] != 6 and r[5] - r[4] >= 500_000)
        d22 = sorted(r[5] / 1e6 for r in p22)
        taus = sorted(r[8] for r in p22)
        for r in p22:
            resid22.append(r[5] - (T - r[8]) / 3.0)
            if (r[5] <= 5_100_000) != (r[8] >= 700_000):
                mismatch += 1
                mismatch_rows.append((r[1], r[5], r[8]))
        for r in p12:
            resid12.append(r[5] - (T - r[8]) / 6.0)
        tot = len(p12) + len(p22)
        max_tau = taus[-1] if taus else None
        entry_form = (T - max_tau) / 3e6 if taus else None
        d12 = [r[5] / 1e6 for r in p12]
        if d22:
            pts22.append((j, min(d22) * j))
        if p6:
            pts_pool.append((j, min(r[5] * j / 1e6 for r in p6)))
        pool_src = None
        if d12 and d22:
            pool_src = "12" if min(d12) < min(d22) else "22"
        by_j[j] = {
            "n12": len(p12), "n22": len(p22), "oth": oth,
            "p12": round(len(p12) / tot, 4) if tot else None,
            "p12_ci": wilson(len(p12), tot) if tot else None,
            "dmin22_j": round(min(r[5] * j / 1e6 for r in p22) / j, 4) if d22 else None,
            "med22_j": round(d22[len(d22) // 2], 4) if d22 else None,
            "dmin_p6_j": round(min(r[5] * j / 1e6 for r in p6) / j, 4) if p6 else None,
            "dmin12_j": round(min(d12), 4) if d12 else None,
            "pooled_min_source": pool_src,
            "tau_min": taus[0] if taus else None,
            "tau_med": taus[len(taus) // 2] if taus else None,
            "tau_max": max_tau,
            "entry_form": round(entry_form, 4) if taus else None,
            "band_ok": (LO <= min(d22) <= HI) if d22 else True,
            "upper_fail_is_early_entry": (max_tau < 700_000) if taus and min(d22) > HI else None,
        }

    m22 = fit_models(pts22)
    mpool = fit_models(pts_pool)

    # Pre-registered P6_(1,2) monotonicity as coded by the verified verifiers: three pooled bins.
    n12 = {j: by_j[j]["n12"] for j in JS}
    n22 = {j: by_j[j]["n22"] for j in JS}
    b16 = n12[16] / (n12[16] + n22[16])
    mid = (n12[36] + n12[48]) / (n12[36] + n12[48] + n22[36] + n22[48])
    hi = sum(n12[j] for j in (64, 72, 80, 96, 112)) / sum(n12[j] + n22[j] for j in (64, 72, 80, 96, 112))
    binned_mono = b16 > mid > hi
    shares = [by_j[j]["p12"] for j in JS]
    inversions = [JS[i] for i in range(len(JS) - 1) if shares[i + 1] > shares[i]]
    no_p12 = [j for j in JS if by_j[j]["n12"] + by_j[j]["n22"] > 0 and by_j[j]["n12"] == 0]
    # Pooled P=6 minimum equals the P6_(1,2) minimum whenever a P6_(1,2) trap exists and
    # switches to the P6_(2,2) minimum at the first J without one (sample extinction).
    pooled_is_12 = all(by_j[j]["pooled_min_source"] == "12" for j in JS if by_j[j]["n12"] > 0)
    max_d12 = max((by_j[j]["dmin12_j"] for j in JS if by_j[j]["dmin12_j"] is not None))
    min_d22 = min(by_j[j]["dmin22_j"] for j in JS)
    tj = [j for j in JS if n12[j] + n22[j] > 0]
    trend = exact_trend([n12[j] + n22[j] for j in tj], [n12[j] for j in tj], tj)

    # Pre-registered rule, unchanged.
    slope_ok = 0.90 <= m22["slope"] <= 1.10
    knot_ok = m22["knot64_daic"] < 4.0
    band_fail = [j for j in JS if not by_j[j]["band_ok"]]
    refute = m22["step64_daic"] >= 4.0
    if slope_ok and not band_fail and knot_ok and binned_mono:
        pre = "supports"
    elif refute:
        pre = "refutes"
    else:
        pre = "inconclusive"

    # Entry-time reduction of the band: with lag2_16m = (T - tau)/3 (P6_(2,2)), the band
    # LO <= dmin22/J <= HI is exactly  T - 3e6*HI <= max tau_J <= T - 3e6*LO.
    tau_lo, tau_hi = T - 3_000_000 * HI, T - 3_000_000 * LO
    early_only = all(by_j[j]["upper_fail_is_early_entry"] for j in band_fail)
    lower_ok = all(by_j[j]["dmin22_j"] >= LO for j in JS)
    max_res22 = max(abs(v) for v in resid22)
    res22_sorted = sorted(resid22)

    # Structural bound on the pre-registered slope. With y_i = x_i + e_i (x = log J,
    # e = log(dmin/J)), slope = 1 + sum_{i<j}(x_i - x_j)(e_i - e_j) / (n sum (x_i - xbar)^2),
    # so |slope - 1| <= (max e - min e) * sum_{i<j}|x_i - x_j| / (n sum (x_i - xbar)^2).
    xs = [math.log(j) for j, _ in pts22]
    es = [math.log(d / j) for j, d in pts22]
    n = len(xs)
    xbar = sum(xs) / n
    sxx = sum((v - xbar) ** 2 for v in xs)
    pair = sum((xs[i] - xs[l]) * (es[i] - es[l]) for i in range(n) for l in range(i + 1, n))
    slope_from_identity = 1.0 + pair / (n * sxx)
    coef = sum(abs(xs[i] - xs[l]) for i in range(n) for l in range(i + 1, n)) / (n * sxx)
    re = max(es) - min(es)
    halfwidth = round(re * coef, 4)

    hyp = "supports" if (slope_ok and knot_ok and not refute and trend["p_le"] < 0.01 and early_only
                         and lower_ok and pooled_is_12 and max_d12 < min_d22) else "inconclusive"

    out = {
        "ok": True, "task": "T-2962", "rows": len(rows),
        "pack_sha256": SYNTH_SHA[:16], "rows18_sha256": rows18_sha[:16],
        "unclass_p6": sum(1 for r in rows if cls(r) == "6x"),
        "pre_registered_verdict": pre,
        "band_fail_j": band_fail, "band_fail_all_early_entry": early_only,
        "p6_22_fit": m22, "p6_pool_fit": mpool,
        "p12_share": {"binned_16_36to48_64to112": [round(b16, 4), round(mid, 4), round(hi, 4)],
                      "binned_mono": binned_mono, "per_j": shares, "per_j_strict_inversions": inversions,
                      "exact_trend_p_le": round(trend["p_le"], 6), "exact_trend_two_sided": round(trend["two_sided"], 6)},
        "identity22_resid": {"max_abs": round(max_res22, 1), "min": round(res22_sorted[0], 1), "med": round(res22_sorted[len(res22_sorted) // 2], 1),
                             "max": round(res22_sorted[-1], 1), "n": len(resid22)},
        "identity12_max_abs_resid": round(max(abs(v) for v in resid12), 1),
        "rowwise_band_vs_tau_mismatch": mismatch,
        "rowwise_mismatch_max_tau_distance": max((abs(t - 700_000) for _, _, t in mismatch_rows), default=0),
        "pooled_cliff": {"j_without_p12": no_p12, "first_j_without_p12": min(no_p12) if no_p12 else None,
                         "pooled_min_is_p12_whenever_present": pooled_is_12,
                         "max_dmin12_j": round(max_d12, 4), "min_dmin22_j": round(min_d22, 4),
                         "channels_separated": max_d12 < min_d22},
        "band_as_tau_window": [int(tau_lo), int(tau_hi)],
        "slope22": m22["slope"], "knot64_daic22": m22["knot64_daic"], "step64_daic22": m22["step64_daic"],
        "trend_p_le": round(trend["p_le"], 6), "identity22_max_abs_resid": round(max_res22, 1),
        "structural_slope_halfwidth": halfwidth,
        "structural_slope_window": [round(1 - halfwidth, 4), round(1 + halfwidth, 4)],
        "slope_from_identity": round(slope_from_identity, 4),
        "hypothesis_verdict": hyp,
        "verify_s": round(time.perf_counter() - t0, 3),
    }
    print(json.dumps(by_j), file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
