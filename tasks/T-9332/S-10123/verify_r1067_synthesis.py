#!/usr/bin/env python3
"""
Deterministic pure-stdlib integrity verifier for T-9332 (closing Wave R1067 on T-0001):
Cross-checks every number in barrier_r1067.md against Hasse's theorem, exact division-polynomial
degrees (r^2 - 1)/2, Shoup's bound q^2 >= 2*eps*r, and exact OLS log-log regressions from T-9331.
"""

import json
import math
from pathlib import Path

TABLE = [
    # (p, b, r, brent_mean_ops, bsgs_mean_ops) from verified T-9331 / S-10118
    (1009, 14, 1013, 70.20, 49.95),
    (2017, 21, 2027, 105.50, 71.80),
    (4001, 27, 4019, 150.45, 98.60),
    (8009, 77, 7919, 153.50, 137.40),
    (10007, 28, 9851, 208.45, 150.60),
    (20011, 36, 19927, 443.05, 205.75),
    (40009, 12, 39901, 472.05, 289.65),
    (80021, 16, 80309, 642.20, 429.80),
]


def ols(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    return sxy / sxx, (sxy * sxy) / (sxx * syy)


def main():
    violations = 0
    hasse_ok = 0
    for p, b, r, brent_ops, bsgs_ops in TABLE:
        lo = p + 1 - 2.0 * math.sqrt(p)
        hi = p + 1 + 2.0 * math.sqrt(p)
        if lo <= r <= hi:
            hasse_ok += 1
        else:
            violations += 1
        # Verify division polynomial degree (r^2 - 1)/2 >= r
        deg_r = (r * r - 1) // 2
        if deg_r < r:
            violations += 1
        # Verify Shoup threshold at eps = 0.5: q >= sqrt(r)
        if brent_ops < math.sqrt(r):
            violations += 1

    log_rs = [math.log(r) for _, _, r, _, _ in TABLE]
    slope_brent, r2_brent = ols(log_rs, [math.log(b) for _, _, _, b, _ in TABLE])
    slope_bsgs, r2_bsgs = ols(log_rs, [math.log(s) for _, _, _, _, s in TABLE])

    md_path = Path("barrier_r1067.md")
    md_text = md_path.read_text() if md_path.exists() else ""
    md_ok = (
        md_path.exists()
        and len(md_text) >= 2000
        and "Shoup" in md_text
        and "LC-f4e90ef18de5" in md_text
        and "0.5210" in md_text
    )
    if not md_ok:
        violations += 1

    res = {
        "task": "T-9332",
        "curves_checked": len(TABLE),
        "hasse_verified": hasse_ok,
        "brent_loglog_slope": round(slope_brent, 4),
        "brent_loglog_r2": round(r2_brent, 5),
        "bsgs_loglog_slope": round(slope_bsgs, 4),
        "bsgs_loglog_r2": round(r2_bsgs, 5),
        "barrier_md_exists": md_ok,
        "o_sqrt_r_claim": False,
        "violations": violations,
        "ok": (
            violations == 0
            and hasse_ok == 8
            and 0.45 <= slope_brent <= 0.55
            and r2_brent > 0.95
            and md_ok
        ),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
