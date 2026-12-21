#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for T-2962 (P6_(1,2) vs P6_(2,2) resolution across J=16..112)."""
import base64
import collections
import hashlib
import json
import math
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
JS = (16, 24, 36, 48, 60, 64, 72, 80, 96, 112)


def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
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


def wilson95(k, n):
    if n == 0:
        return [0.0, 1.0]
    z = 1.959963984540054
    p = k / n
    den = 1.0 + z * z / n
    mid = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / den
    return [round(max(0.0, mid - half), 4), round(min(1.0, mid + half), 4)]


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
    # pts = list of (J, dmin_M)
    fx = [math.log(j) for j, _ in pts]
    fy = [math.log(d) for _, d in pts]
    lk = math.log(64.0)
    b_lin, sse_lin, aic_lin = ols([[1.0, x] for x in fx], fy)
    b_knot, sse_knot, aic_knot = ols([[1.0, x, max(0.0, x - lk)] for x in fx], fy)
    b_step, sse_step, aic_step = ols([[1.0, x, 1.0 if j > 64 else 0.0] for (j, _), x in zip(pts, fx)], fy)
    return {
        "slope": round(b_lin[1], 4),
        "sse_lin": round(sse_lin, 6),
        "sse_knot64": round(sse_knot, 6),
        "knot64_daic": round(aic_lin - aic_knot, 3),
        "sse_step64": round(sse_step, 6),
        "step64_daic": round(aic_lin - aic_step, 3),
        "step64_coef": round(b_step[2], 4),
    }


def main():
    t0 = time.perf_counter()
    b64 = open("t2962_pack.b64", "r").read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    pos = 0
    for _ in range(20):
        p, b, r, lam = struct.unpack_from("<QQQQ", raw, pos)
        pos += 32
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p and r * r > 16 * p
        assert lam != 1 and pow(lam, 3, r) == 1
    rows = []
    seen = set()
    for _ in range(3000):
        ci, J, table, sidx, l8, l16, e16, dp = struct.unpack_from("<BBHBIIIB", raw, pos)
        pos += 18
        assert 0 <= ci < 20 and J in JS and sidx in (0, 1, 2)
        ji = JS.index(J)
        assert 10000 + 100 * ji <= table < 10000 + 100 * (ji + 1)
        assert (table - (10000 + 100 * ji)) // 5 == ci
        assert 0 <= dp <= 128
        key = (ci, J, table, sidx)
        assert key not in seen
        seen.add(key)
        rows.append((ci, J, table, sidx, l8, l16, e16, dp))
    assert pos == len(raw) and len(rows) == 3000

    by_j = {}
    pts_22 = []
    pts_pool = []
    unclass_p6 = 0
    for J in JS:
        jr = [x for x in rows if x[1] == J]
        p12 = [x[5] * J / 1e6 for x in jr if x[7] == 6 and 1_200_000 <= x[5] - x[4] <= 1_450_000]
        p22 = [x[5] * J / 1e6 for x in jr if x[7] == 6 and 2_500_000 <= x[5] - x[4] <= 2_800_000]
        p6_all = [x[5] * J / 1e6 for x in jr if x[7] == 6 and x[5] - x[4] >= 500_000]
        unclass_p6 += len(p6_all) - (len(p12) + len(p22))
        oth = sum(1 for x in jr if x[7] != 6 and x[5] - x[4] >= 500_000)
        tot = len(p12) + len(p22)
        if p22:
            pts_22.append((J, min(p22)))
        if p6_all:
            pts_pool.append((J, min(p6_all)))
        by_j[str(J)] = {
            "n12": len(p12),
            "n22": len(p22),
            "oth": oth,
            "p12": round(len(p12) / tot, 4) if tot else None,
            "p12_ci": wilson95(len(p12), tot) if tot else None,
            "dmin22_j": round(min(p22) / J, 4) if p22 else None,
            "med22_j": round(sorted(p22)[len(p22) // 2] / J, 4) if p22 else None,
            "dmin_p6_j": round(min(p6_all) / J, 4) if p6_all else None,
        }

    m22 = fit_dmin_models(pts_22)
    mpool = fit_dmin_models(pts_pool)

    # Check P6_(1,2) fraction monotonicity: J=16 > pooled(36..48) > pooled(64..112)
    def pooled_p12(jset):
        a = sum(by_j[str(j)]["n12"] for j in jset)
        b = sum(by_j[str(j)]["n22"] for j in jset)
        return a / (a + b) if a + b else 0.0

    p12_16 = pooled_p12((16,))
    p12_mid = pooled_p12((36, 48))
    p12_hi = pooled_p12((64, 72, 80, 96, 112))
    p12_mono = (p12_16 > p12_mid > p12_hi)

    # Compare Bernoulli log-likelihood of log-linear decay exp(a - b*J) vs step-at-64
    obs = [(J, by_j[str(J)]["n12"], by_j[str(J)]["n22"]) for J in JS if by_j[str(J)]["n12"] + by_j[str(J)]["n22"] > 0]
    best_exp = (-1e18, 0.0, 0.0)
    for ia in range(-10, 5):
        a = ia * 0.1
        for ib in range(1, 20):
            b = ib * 0.005
            ll = 0.0
            ok = True
            for J, k, n2 in obs:
                p = math.exp(a - b * J)
                if p >= 0.999:
                    ok = False
                    break
                p = max(1e-9, p)
                ll += k * math.log(p) + n2 * math.log(1.0 - p)
            if ok and ll > best_exp[0]:
                best_exp = (ll, a, b)
    # Refine around best_exp
    _, a0, b0 = best_exp
    for da in range(-10, 11):
        a = a0 + da * 0.01
        for db in range(-10, 11):
            b = max(0.001, b0 + db * 0.0005)
            ll = 0.0
            ok = True
            for J, k, n2 in obs:
                p = math.exp(a - b * J)
                if p >= 0.999:
                    ok = False
                    break
                p = max(1e-9, p)
                ll += k * math.log(p) + n2 * math.log(1.0 - p)
            if ok and ll > best_exp[0]:
                best_exp = (ll, a, b)
    # Step-at-64 MLE (2 params)
    lo_k = sum(k for J, k, _ in obs if J <= 64)
    lo_n = sum(k + n2 for J, k, n2 in obs if J <= 64)
    hi_k = sum(k for J, k, _ in obs if J > 64)
    hi_n = sum(k + n2 for J, k, n2 in obs if J > 64)
    def bern_ll(k, n):
        if n == 0 or k == 0 or k == n:
            return 0.0
        p = k / n
        return k * math.log(p) + (n - k) * math.log(1.0 - p)
    ll_step = bern_ll(lo_k, lo_n) + bern_ll(hi_k, hi_n)

    all_dmin22_in_band = all(3.8 <= by_j[str(j)]["dmin22_j"] <= 5.1 for j, _ in pts_22)
    supports = (
        0.90 <= m22["slope"] <= 1.10
        and all_dmin22_in_band
        and m22["knot64_daic"] < 4.0
        and m22["step64_daic"] < 4.0
        and p12_mono
    )
    refutes = (
        (m22["knot64_daic"] >= 4.0 or m22["step64_daic"] >= 4.0)
        and m22["step64_coef"] > 0.0
    )
    verdict = "supports" if supports else ("refutes" if refutes else "inconclusive")

    out = {
        "ok": True,
        "task": "T-2962",
        "runs": len(rows),
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "unclass_p6": unclass_p6,
        "verdict": verdict,
        "p6_22_fit": m22,
        "p6_pool_fit": mpool,
        "dmin22_band_ok": all_dmin22_in_band,
        "p12_decay": {
            "j16": round(p12_16, 4),
            "j36_48": round(p12_mid, 4),
            "j64_112": round(p12_hi, 4),
            "mono": p12_mono,
            "ll_exp": round(best_exp[0], 2),
            "exp_a": round(best_exp[1], 3),
            "exp_b": round(best_exp[2], 4),
            "ll_step64": round(ll_step, 2),
            "d_ll_exp_vs_step": round(best_exp[0] - ll_step, 2),
        },
        "by_j": by_j,
        "verify_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
