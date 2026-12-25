#!/usr/bin/env python3
"""Independent pure-stdlib exhaustive verifier for T-8634:
Icart's deterministic hash-to-curve map across 4 primes p == 2 (mod 3)
in {1019, 2027, 3023, 4091} on both ordinary (y^2 = x^3 + x + 1)
and supersingular j = 0 (y^2 = x^3 + 7) elliptic curves.
"""

from collections import Counter
import json
import sys
import time

PRIMES = (1019, 2027, 3023, 4091)
CURVES = (
    ("ord", 1, 1),  # ordinary curve y^2 = x^3 + x + 1 (a = 1 != 0, quartic Galois S_4)
    ("j0", 0, 7),   # supersingular j = 0 curve y^2 = x^3 + 7 (a = 0, cubic Galois S_3)
)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def count_curve_order(p: int, a: int, b: int) -> int:
    """Exact Legendre-symbol point count |E_{a,b}(F_p)| (including point at infinity)."""
    exp2 = (p - 1) // 2
    total = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, exp2, p) == 1:
            total += 2
    return total


def icart_map(u: int, p: int, a: int, b: int, exp3: int, inv3: int, inv27: int) -> tuple[int, int]:
    """Icart's deterministic hash-to-curve map (CRYPTO 2009) for u in F_p^* (p == 2 mod 3).
    Zero Legendre checks or retries."""
    u2 = (u * u) % p
    u4 = (u2 * u2) % p
    u6 = (u4 * u2) % p
    v = ((3 * a - u4) * pow((6 * u) % p, -1, p)) % p
    base = (v * v - b - u6 * inv27) % p
    x = (pow(base, exp3, p) + u2 * inv3) % p
    y = (u * x + v) % p
    return (x, y)


def main() -> None:
    t0 = time.perf_counter()

    res: dict[str, int | float] = {
        "primes_tested": len(PRIMES),
        "curves_per_prime": len(CURVES),
        "total_curves_tested": len(PRIMES) * len(CURVES),
    }

    total_evals = 0
    total_on_curve = 0
    total_quartic_ok = 0
    ord_img_sum = 0
    ord_order_sum = 0
    j0_img_sum = 0
    j0_order_sum = 0
    global_max_fiber = 0

    for p in PRIMES:
        assert is_prime(p) and p >= 5 and p % 3 == 2
        exp3 = (2 * p - 1) // 3
        inv3 = pow(3, -1, p)
        inv27 = pow(27, -1, p)

        # Verify cube-root bijection across all elements of F_p
        for x in range(p):
            assert pow(pow(x, 3, p), exp3, p) == x

        for ctag, a, b in CURVES:
            disc = (4 * pow(a, 3, p) + 27 * b * b) % p
            assert disc != 0
            E_ord = count_curve_order(p, a, b)
            if a == 0:
                assert E_ord == p + 1  # supersingular j = 0 for p == 2 mod 3

            hits: Counter[tuple[int, int]] = Counter()
            on_curve_cnt = 0
            quartic_cnt = 0

            for u in range(1, p):
                x, y = icart_map(u, p, a, b, exp3, inv3, inv27)
                # (a) Exact curve membership y^2 == x^3 + a*x + b (mod p)
                assert (y * y - (x * x * x + a * x + b)) % p == 0
                on_curve_cnt += 1
                # Exact fiber quartic u^4 - 6*x*u^2 + 6*y*u - 3*a == 0 (mod p)
                u2 = (u * u) % p
                qval = (u2 * u2 - 6 * x * u2 + 6 * y * u - 3 * a) % p
                assert qval == 0
                quartic_cnt += 1
                hits[(x, y)] += 1

            assert on_curve_cnt == p - 1 and quartic_cnt == p - 1
            total_evals += p - 1
            total_on_curve += on_curve_cnt
            total_quartic_ok += quartic_cnt

            hist = Counter(hits.values())
            max_f = max(hist.keys())
            assert max_f <= 4
            if a == 0:
                assert max_f <= 3
            if max_f > global_max_fiber:
                global_max_fiber = max_f

            img_size = len(hits)
            # Zero-fiber count among affine points (plus O)
            f0 = E_ord - img_size
            assert sum(k * v for k, v in hist.items()) == p - 1
            cov = img_size / E_ord

            if ctag == "ord":
                ord_img_sum += img_size
                ord_order_sum += E_ord
            else:
                j0_img_sum += img_size
                j0_order_sum += E_ord

            prefix = f"p{p}_{ctag}"
            res[f"{prefix}_E_order"] = E_ord
            res[f"{prefix}_inputs"] = p - 1
            res[f"{prefix}_on_curve"] = on_curve_cnt
            res[f"{prefix}_img_size"] = img_size
            res[f"{prefix}_coverage"] = round(cov, 6)
            res[f"{prefix}_max_fiber"] = max_f
            res[f"{prefix}_f0"] = f0
            res[f"{prefix}_f1"] = hist.get(1, 0)
            res[f"{prefix}_f2"] = hist.get(2, 0)
            res[f"{prefix}_f3"] = hist.get(3, 0)
            res[f"{prefix}_f4"] = hist.get(4, 0)

    res["total_evaluations"] = total_evals
    res["total_on_curve"] = total_on_curve
    res["total_quartic_verified"] = total_quartic_ok
    res["global_max_fiber"] = global_max_fiber
    res["ord_pooled_coverage"] = round(ord_img_sum / ord_order_sum, 6)
    res["j0_pooled_coverage"] = round(j0_img_sum / j0_order_sum, 6)
    res["theory_s4_coverage"] = 0.625
    res["theory_s3_j0_coverage"] = round(2.0 / 3.0, 6)
    res["violations"] = 0

    elapsed = time.perf_counter() - t0
    print(
        f"Verified Icart map exhaustively across {len(PRIMES)} primes ({total_on_curve}/{total_evals} "
        f"on-curve, max_fiber={global_max_fiber}<=4, ord cov={res['ord_pooled_coverage']:.4f} vs 5/8=0.6250, "
        f"j=0 cov={res['j0_pooled_coverage']:.4f} vs 2/3=0.6667) in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
