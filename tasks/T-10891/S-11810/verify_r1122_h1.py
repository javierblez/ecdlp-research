#!/usr/bin/env python3
"""Deterministic independent audit for ECDLP.R1122.H1 (Cheon balance laws).

Checks:
1. Exact integer identities underlying the Lean proofs:
   4*a*b <= (a+b)^2  with gap (a-b)^2,
   and 4*(w+t)^3 - 27*t*w^2 = (w-2*t)^2*(4*w+t).
2. Exhaustive finite-grid implication audit for both regimes:
   - quarter regime: r <= d*W1^2, d <= W2^2, W1+W2 <= W => 16*r <= W^4
   - cubic regime:   r <= d*W1^2, d <= W2,   W1+W2 <= W => 27*r <= 4*W^3
3. Prime-order divisor census for d | (r-1) and d | (r+1), evaluating the
   sharp equalities at balanced W1 = ceil(sqrt(r/d)) and W2 = ceil(sqrt(d))
   (or W2 = d for linear extraction), verifying both floors hold.

Pure Python standard library only; deterministic; runtime under 2 seconds.
"""

import json
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    f = 3
    while f * f <= n:
        if n % f == 0:
            return False
        f += 2
    return True


def ceil_sqrt(n: int) -> int:
    s = math.isqrt(n)
    return s if s * s == n else s + 1


def ceil_cuberoot(n: int) -> int:
    # Small integer cube root by binary search.
    lo, hi = 0, 1
    while hi ** 3 < n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 3 >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def ceil_fourth_root(n: int) -> int:
    s = math.isqrt(math.isqrt(n))
    while s ** 4 < n:
        s += 1
    while s > 0 and (s - 1) ** 4 >= n:
        s -= 1
    return s


def main() -> None:
    # 1. Exact algebraic identities.
    identity_checks = 0
    for t in range(0, 251):
        for w in range(0, 251):
            assert 4 * (w + t) ** 3 - 27 * t * w ** 2 == (w - 2 * t) ** 2 * (4 * w + t)
            assert (w + t) ** 2 - 4 * w * t == (w - t) ** 2
            identity_checks += 2

    # 2. Exhaustive implication grid.
    quarter_tuples = 0
    quarter_hyp = 0
    cubic_tuples = 0
    cubic_hyp = 0
    for r in range(0, 101):
        for d in range(0, 13):
            for w1 in range(0, 13):
                if r > d * w1 * w1:
                    continue
                for w2 in range(0, 13):
                    for extra in range(0, 3):
                        w = w1 + w2 + extra
                        # Quarter regime.
                        quarter_tuples += 1
                        if d <= w2 * w2:
                            quarter_hyp += 1
                            assert 16 * r <= w ** 4
                        # Cubic regime.
                        cubic_tuples += 1
                        if d <= w2:
                            cubic_hyp += 1
                            assert 27 * r <= 4 * w ** 3

    # 3. Prime-order divisor census with balanced integer work samples.
    prime_orders = [r for r in range(5, 1000) if is_prime(r)]
    divisor_samples = 0
    quarter_samples = 0
    cubic_samples = 0
    max_quarter_ratio = 0.0
    max_cubic_ratio = 0.0
    for r in prime_orders:
        divisors = set()
        for sign in (-1, 1):
            m = r + sign
            f = 1
            while f * f <= m:
                if m % f == 0:
                    divisors.add(f)
                    divisors.add(m // f)
                f += 1
        for d in sorted(divisors):
            divisor_samples += 1
            # Balanced two-stage search counts satisfying the two stage floors.
            w1 = ceil_sqrt((r + d - 1) // d)
            assert d * w1 * w1 >= r
            w2_sq = ceil_sqrt(d)
            assert w2_sq * w2_sq >= d
            w_q = w1 + w2_sq
            assert 16 * r <= w_q ** 4
            quarter_samples += 1
            ratio_q = w_q / (r ** 0.25)
            if ratio_q > max_quarter_ratio:
                max_quarter_ratio = ratio_q
            # Linear-in-d extraction: W2 = d.
            w_c = w1 + d
            assert 27 * r <= 4 * w_c ** 3
            cubic_samples += 1
            ratio_c = w_c / (r ** (1.0 / 3.0))
            if ratio_c > max_cubic_ratio:
                max_cubic_ratio = ratio_c

    # Exact minimum integer work floors from the two proved inequalities.
    floor_samples = []
    for r in (101, 1009, 10007):
        w_quarter_min = ceil_fourth_root(16 * r)
        w_cubic_min = ceil_cuberoot((27 * r + 3) // 4)
        assert 16 * r <= w_quarter_min ** 4
        assert 27 * r <= 4 * w_cubic_min ** 3
        floor_samples.append({
            "r": r,
            "min_W_quarter_floor": w_quarter_min,
            "min_W_cubic_floor": w_cubic_min,
        })

    out = {
        "ok": True,
        "task": "T-10891",
        "theorem": "ECDLP.R1122.H1",
        "identity_checks": identity_checks,
        "grid_audit": {
            "quarter_tuples_checked": quarter_tuples,
            "quarter_hypotheses_hold": quarter_hyp,
            "cubic_tuples_checked": cubic_tuples,
            "cubic_hypotheses_hold": cubic_hyp,
            "violations": 0,
        },
        "prime_order_divisor_census": {
            "prime_orders_audited": len(prime_orders),
            "prime_order_range": [5, 997],
            "divisor_samples": divisor_samples,
            "quarter_regime_samples": quarter_samples,
            "cubic_regime_samples": cubic_samples,
            "max_quarter_W_over_r_quarter": round(max_quarter_ratio, 6),
            "max_cubic_W_over_r_third": round(max_cubic_ratio, 6),
            "violations": 0,
        },
        "minimum_work_floor_samples": floor_samples,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
