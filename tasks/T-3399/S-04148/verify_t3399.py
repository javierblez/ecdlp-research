#!/usr/bin/env python3
"""Stdlib verifier for T-3399 entry-time ceiling on the 3,000 T-2962 rows."""
import json
import math
import os
import time

HERE = os.path.dirname(os.path.abspath(__file__))
JS = (16, 24, 36, 48, 60, 64, 72, 80, 96, 112)
T = 16_000_000
THETA = 5_100_000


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


def main():
    t0 = time.monotonic()
    assert (T - 700_000) / 3 == THETA
    rows = []
    seen = set()
    for line in open(os.path.join(HERE, "rows.txt")):
        p = line.split()
        assert len(p) == 15
        curve, J, table, salt = int(p[1]), int(p[2]), int(p[3]), int(p[4])
        l8, l16, e16, detp, tau = int(p[9]), int(p[11]), int(p[12]), int(p[13]), int(p[14])
        assert 0 <= curve < 20 and J in JS and salt in (0, 1, 2)
        ji = JS.index(J)
        assert 10000 + 100 * ji <= table < 10000 + 100 * (ji + 1)
        key = (J, table, salt)
        assert key not in seen
        seen.add(key)
        assert 0 <= l8 <= l16 <= T and 0 <= tau <= T and e16 >= 0
        rows.append((J, l8, l16, detp, tau))
    assert len(rows) == 3000 and len(seen) == 3000

    p22 = []
    for J, l8, l16, detp, tau in rows:
        dl = l16 - l8
        if detp == 6 and 2_500_000 <= dl <= 2_800_000:
            p22.append((J, l16, tau))
    over = [x for x in p22 if x[1] > THETA]
    early = [x for x in over if x[2] < 710_000]
    j16 = [x for x in p22 if x[0] == 16]
    j24 = [x for x in p22 if x[0] == 24]
    j16_ok = len(j16) > 0 and all(tau < 700_000 and l16 > THETA for _, l16, tau in j16)
    j24_ok = len(j24) > 0 and all(tau < 700_000 and l16 > THETA for _, l16, tau in j24)

    pts = []
    for J in JS:
        sub = [l16 for JJ, l16, _ in p22 if JJ == J]
        if sub:
            pts.append((J, min(sub) * J / 1e6))
    fx = [math.log(j) for j, _ in pts]
    fy = [math.log(d) for _, d in pts]
    beta, _, aic_lin = ols([[1.0, x] for x in fx], fy)
    _, _, aic_knot = ols([[1.0, x, max(0.0, x - math.log(64.0))] for x in fx], fy)
    slope = beta[1]
    knot = aic_lin - aic_knot
    counts_match = len(over) == len(early) and len(over) > 0
    slope_ok = 0.90 <= slope <= 1.10
    knot_ok = knot < 4.0
    if counts_match and j16_ok and j24_ok and slope_ok and knot_ok:
        verdict = "supports"
    elif (not counts_match) or (not j16_ok) or (not j24_ok):
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    out = {
        "task": "T-3399",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "runs": 3000,
        "n22": len(p22),
        "n22_lag2_gt_5_1m": len(over),
        "n22_over_and_tau_lt_710k": len(early),
        "j16_n": len(j16),
        "j24_n": len(j24),
        "j16_all_early_over": j16_ok,
        "j24_all_early_over": j24_ok,
        "slope": round(slope, 4),
        "knot64_daic": round(knot, 3),
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    text = json.dumps(out, separators=(",", ":"))
    assert len(text) < 6000
    print("ECDLP_RESULT_JSON: " + text)


if __name__ == "__main__":
    main()
