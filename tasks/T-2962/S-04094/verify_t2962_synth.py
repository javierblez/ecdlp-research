#!/usr/bin/env python3
"""Stdlib verifier for the T-2962 synthesis: fits, band, and entry-time ceiling."""
import base64
import hashlib
import json
import math
import struct
import time
import zlib

JS = (16, 24, 36, 48, 60, 64, 72, 80, 96, 112)
MR = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
T = 16_000_000
THETA = 5_100_000


def is_prime(n):
    if n < 2:
        return False
    for p in MR:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def solve_linear(A, b):
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= pv
        for r in range(n):
            if r == col:
                continue
            f = M[r][col]
            for j in range(col, n + 1):
                M[r][j] -= f * M[col][j]
    return [M[i][n] for i in range(n)]


def ols(X, y):
    n, k = len(y), len(X[0])
    XtX = [[sum(X[i][a] * X[i][b] for i in range(n)) for b in range(k)] for a in range(k)]
    Xty = [sum(X[i][a] * y[i] for i in range(n)) for a in range(k)]
    beta = solve_linear(XtX, Xty)
    sse = sum((y[i] - sum(X[i][a] * beta[a] for a in range(k))) ** 2 for i in range(n))
    aic = n * math.log(max(sse / n, 1e-18)) + 2 * k
    return beta, sse, aic


def fit_dmin_models(pts):
    fx = [math.log(j) for j, _ in pts]
    fy = [math.log(d) for _, d in pts]
    lk = math.log(64.0)
    b_lin, sse_lin, aic_lin = ols([[1.0, x] for x in fx], fy)
    _, sse_knot, aic_knot = ols([[1.0, x, max(0.0, x - lk)] for x in fx], fy)
    b_step, sse_step, aic_step = ols(
        [[1.0, x, 1.0 if j > 64 else 0.0] for (j, _), x in zip(pts, fx)], fy
    )
    return {
        "slope": round(b_lin[1], 4),
        "knot64_daic": round(aic_lin - aic_knot, 3),
        "step64_daic": round(aic_lin - aic_step, 3),
        "step64_coef": round(b_step[2], 4),
    }


def main():
    t0 = time.perf_counter()
    # Algebraic ceiling used by T-3286: lag2 > 5.1M iff entry before 700000, under exact (T-tau)/3.
    assert (T - 700_000) / 3 == THETA
    assert (T - 699_999) / 3 > THETA
    assert (T - 700_001) / 3 < THETA

    b64 = open("t2962_synth_pack.b64", "r").read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    pos = 0
    for _ in range(20):
        p, b, r, lam = struct.unpack_from("<QQQQ", raw, pos)
        pos += 32
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p
        assert lam != 1 and pow(lam, 3, r) == 1

    rows = []
    seen = set()
    for _ in range(3000):
        ci, J, table, sidx, l8, l16, e16, dp, tau = struct.unpack_from("<BBHBIIIBI", raw, pos)
        pos += 22
        assert 0 <= ci < 20 and J in JS and sidx in (0, 1, 2)
        ji = JS.index(J)
        assert 10000 + 100 * ji <= table < 10000 + 100 * (ji + 1)
        key = (J, table, sidx)
        assert key not in seen
        seen.add(key)
        assert 0 <= tau <= T and 0 <= l8 <= l16 <= T
        rows.append((J, l8, l16, dp, tau))
    assert pos == len(raw) and len(rows) == 3000

    by_j = {}
    pts_22 = []
    pts_pool = []
    n22_over = 0
    n22_over_early = 0
    max_abs_resid = 0.0
    j16_all_early = True
    j24_all_early = True
    band_fail_j = []
    for J in JS:
        jr = [x for x in rows if x[0] == J]
        p12 = [x for x in jr if x[3] == 6 and 1_200_000 <= x[2] - x[1] <= 1_450_000]
        p22 = [x for x in jr if x[3] == 6 and 2_500_000 <= x[2] - x[1] <= 2_800_000]
        p6_all = [x for x in jr if x[3] == 6 and x[2] - x[1] >= 500_000]
        tot = len(p12) + len(p22)
        dvals = [x[2] * J / 1e6 for x in p22]
        if dvals:
            pts_22.append((J, min(dvals)))
            dmin_j = min(dvals) / J
            if not (3.8 <= dmin_j <= 5.1):
                band_fail_j.append(J)
        if p6_all:
            pts_pool.append((J, min(x[2] * J / 1e6 for x in p6_all)))
        max_tau = 0
        for _, _, l16, _, tau in p22:
            pred = (T - tau) / 3.0
            max_abs_resid = max(max_abs_resid, abs(l16 - pred))
            max_tau = max(max_tau, tau)
            if l16 > THETA:
                n22_over += 1
                if tau < 710_000:
                    n22_over_early += 1
        if J == 16:
            j16_all_early = all(tau < 700_000 and l16 > THETA for _, _, l16, _, tau in p22) and len(p22) == 32
        if J == 24:
            j24_all_early = all(tau < 700_000 and l16 > THETA for _, _, l16, _, tau in p22) and len(p22) == 37
        by_j[str(J)] = {
            "n12": len(p12),
            "n22": len(p22),
            "p12": round(len(p12) / tot, 4) if tot else None,
            "dmin22_j": round(min(dvals) / J, 4) if dvals else None,
            "max_tau22": max_tau if p22 else None,
        }

    m22 = fit_dmin_models(pts_22)
    mpool = fit_dmin_models(pts_pool)
    p12_16 = by_j["16"]["n12"] / (by_j["16"]["n12"] + by_j["16"]["n22"])
    mid_n12 = by_j["36"]["n12"] + by_j["48"]["n12"]
    mid_n22 = by_j["36"]["n22"] + by_j["48"]["n22"]
    p12_mid = mid_n12 / (mid_n12 + mid_n22)
    hi_n12 = sum(by_j[str(j)]["n12"] for j in (64, 72, 80, 96, 112))
    hi_n22 = sum(by_j[str(j)]["n22"] for j in (64, 72, 80, 96, 112))
    p12_hi = hi_n12 / (hi_n12 + hi_n22)
    p12_mono = p12_16 > p12_mid > p12_hi

    slope_ok = 0.90 <= m22["slope"] <= 1.10
    knot_ok = m22["knot64_daic"] < 4.0
    band_ok = len(band_fail_j) == 0
    refute = m22["step64_daic"] >= 4.0
    if slope_ok and band_ok and knot_ok and p12_mono:
        verdict = "supports"
    elif refute:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    print(json.dumps({
        "ok": True,
        "task": "T-2962",
        "runs": 3000,
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "p6_22_fit": m22,
        "p6_pool_fit": mpool,
        "p12": [round(p12_16, 4), round(p12_mid, 4), round(p12_hi, 4)],
        "p12_mono": p12_mono,
        "band_fail_j": band_fail_j,
        "n22_lag2_gt_5_1m": n22_over,
        "n22_over_and_tau_lt_710k": n22_over_early,
        "j16_all_early_over": j16_all_early,
        "j24_all_early_over": j24_all_early,
        "max_abs_lag2_resid": round(max_abs_resid, 3),
        "dmin22_j": {k: by_j[k]["dmin22_j"] for k in by_j},
        "verify_s": round(time.perf_counter() - t0, 4),
    }))


if __name__ == "__main__":
    main()
