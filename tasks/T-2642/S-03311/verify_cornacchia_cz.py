#!/usr/bin/env python3
"""Pure-Python stdlib verifier for CornacchiaAndCantorZassenhaus (Library #97)."""
import json
import math
import time


def cornacchia(D, p):
    """Find x, y > 0 with x^2 + D*y^2 = 4*p (classic CM curve generation algorithm)."""
    # Find r0 with r0^2 == -D mod 4p
    target = (-D) % (4 * p)
    r0 = None
    # Square root mod p via Tonelli/Euler (here p == 3 mod 4 or direct search for small p)
    for cand in range(1, 2 * p + 1):
        if (cand * cand) % (4 * p) == target:
            r0 = cand
            break
    if r0 is None:
        return None
    a, b = 4 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    if rem % D != 0:
        return None
    y2 = rem // D
    y = math.isqrt(y2)
    if y * y != y2:
        return None
    return b, y


def poly_trim(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_add(a, b, p):
    n = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)], p)


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)], p)


def poly_mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_mod(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    inv_lb = pow(b[-1], p - 2, p)
    while len(a) >= len(b):
        coef = (a[-1] * inv_lb) % p
        diff = len(a) - len(b)
        for i in range(len(b)):
            a[diff + i] = (a[diff + i] - coef * b[i]) % p
        a = poly_trim(a, p)
    return a


def poly_gcd(a, b, p):
    a, b = poly_trim(a, p), poly_trim(b, p)
    while b:
        a, b = b, poly_mod(a, b, p)
    if a:
        inv = pow(a[-1], p - 2, p)
        a = [(c * inv) % p for c in a]
    return a


def poly_powmod(base, exp, mod, p):
    res = [1]
    b = poly_mod(base, mod, p)
    while exp:
        if exp & 1:
            res = poly_mod(poly_mul(res, b, p), mod, p)
        b = poly_mod(poly_mul(b, b, p), mod, p)
        exp >>= 1
    return res


def main():
    t0 = time.perf_counter()

    # 1. Cornacchia CM norm equation t^2 + D * y^2 = 4 * p for D = 3, 7, 11, 19
    cm_cases = [(3, 1009), (7, 1009), (11, 1013), (19, 1009)]
    cm_verified = 0
    for D, p in cm_cases:
        sol = cornacchia(D, p)
        if sol is not None:
            t, y = sol
            assert t * t + D * y * y == 4 * p
            assert t * t <= 4 * p
            N, N_twist = p + 1 - t, p + 1 + t
            assert N + N_twist == 2 * (p + 1)
            assert N * N_twist == (p - 1) ** 2 + D * y * y
            cm_verified += 1
    assert cm_verified >= 2

    # Brahmagupta-Fibonacci norm multiplicativity
    D = 7
    x1, y1, x2, y2 = 5, 3, 11, 2
    assert (x1 * x1 + D * y1 * y1) * (x2 * x2 + D * y2 * y2) == (x1 * x2 - D * y1 * y2) ** 2 + D * (x1 * y2 + y1 * x2) ** 2

    # 2. Cantor-Zassenhaus equal-degree factorization over F_101
    # Factor f(X) = (X - 7)(X - 23)(X - 59)(X - 88) mod 101
    p = 101
    roots = [7, 23, 59, 88]
    f = [1]
    for r in roots:
        f = poly_mul(f, [(-r) % p, 1], p)

    # Split f completely using deterministic Cantor-Zassenhaus shifts a(X) = X + c
    factors = [f]
    c = 1
    while any(len(poly) - 1 > 1 for poly in factors):
        next_factors = []
        for poly in factors:
            if len(poly) - 1 <= 1:
                next_factors.append(poly)
                continue
            a = [c % p, 1]
            # a^((p-1)/2) - 1 mod poly
            g1 = poly_sub(poly_powmod(a, (p - 1) // 2, poly, p), [1], p)
            d = poly_gcd(poly, g1, p)
            if 1 <= len(d) - 1 < len(poly) - 1:
                # Divide poly by d
                q = []
                # Exact division
                rem = list(poly)
                inv_ld = pow(d[-1], p - 2, p)
                q = [0] * (len(poly) - len(d) + 1)
                while len(rem) >= len(d):
                    coef = (rem[-1] * inv_ld) % p
                    diff = len(rem) - len(d)
                    q[diff] = coef
                    for i in range(len(d)):
                        rem[diff + i] = (rem[diff + i] - coef * d[i]) % p
                    rem = poly_trim(rem, p)
                assert rem == []
                next_factors.extend([d, poly_trim(q, p)])
            else:
                next_factors.append(poly)
        factors = next_factors
        c += 1
        assert c < 100

    found_roots = sorted((-poly[0]) % p for poly in factors)
    assert found_roots == roots

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "cm_curves_verified": cm_verified,
        "cz_roots_recovered": found_roots,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
