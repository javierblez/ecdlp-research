#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9358 (ECDLP.R1068.H1):
General short-Weierstrass quadratic-twist isomorphism over F_p (square d)
and F_{p^2} = F_p[s]/(s^2 - d) (non-square d), j-invariant invariance,
chord/tangent group-homomorphism preservation, and exact trace-negation
#E(F_p) + #E^d(F_p) = 2p + 2 across 5 certified prime-order curves."""

import json
import math
import random
import sys
import time

SEED = 9358
PRIMES = (1009, 2003, 4001, 8009, 16001)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    v = pow(n, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def exact_order_legendre(a: int, b: int, p: int) -> int:
    total = p + 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += legendre(rhs, p)
    return total


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    assert k >= 0
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, a, p)
        acc = ec_add(acc, acc, a, p)
        k >>= 1
    return res


# Exact F_{p^2} = F_p[s] / (s^2 - d) arithmetic as pairs (u, v) = u + v*s
def fp2_add(x, y, p: int):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def fp2_sub(x, y, p: int):
    return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)


def fp2_mul(x, y, d: int, p: int):
    return ((x[0] * y[0] + d * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)


def fp2_inv(x, d: int, p: int):
    norm = (x[0] * x[0] - d * x[1] * x[1]) % p
    inv_n = pow(norm, -1, p)
    return ((x[0] * inv_n) % p, (-x[1] * inv_n) % p)


def ec_fp2_add(P, Q, a_fp2, d: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        num = fp2_add(fp2_mul((3, 0), fp2_mul(x1, x1, d, p), d, p), a_fp2, p)
        den = fp2_mul((2, 0), y1, d, p)
        lam = fp2_mul(num, fp2_inv(den, d, p), d, p)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p), fp2_inv(fp2_sub(x2, x1, p), d, p), d, p)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, d, p), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), d, p), y1, p)
    return (x3, y3)


def find_prime_order_curve(p: int):
    for a in range(1, 50):
        for b in range(1, 50):
            disc = (4 * pow(a, 3, p) + 27 * b * b) % p
            if disc == 0:
                continue
            j = (1728 * 4 * pow(a, 3, p) * pow(disc, -1, p)) % p
            if j in (0, 1728 % p):
                continue
            r = exact_order_legendre(a, b, p)
            if is_prime(r) and r != p:
                for x in range(1, 100):
                    y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                    if y is not None and y != 0:
                        G = (x, y)
                        assert ec_mul(r, G, a, p) is None
                        assert abs(p + 1 - r) <= 2 * math.isqrt(p)
                        return a, b, r, G, j
    raise RuntimeError(f"Failed for p={p}")


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    violations = 0
    fp_iso_checks = 0
    fp_hom_checks = 0
    fp2_iso_checks = 0
    fp2_hom_checks = 0
    j_inv_checks = 0
    trace_negation_checks = 0
    x_fiber_checks = 0

    for p in PRIMES:
        a, b, r, G, jE = find_prime_order_curve(p)
        # Find smallest non-square d in F_p*
        d_ns = 2
        while legendre(d_ns, p) != -1:
            d_ns += 1
        # Square twist parameter d_sq = s_sq^2 in F_p*
        s_sq = 3
        d_sq = (s_sq * s_sq) % p

        # Check discriminant scaling & j-invariance for both d_sq and d_ns
        for d in (d_sq, d_ns):
            ad = (d * d * a) % p
            bd = (d * d * d * b) % p
            disc_E = (-16 * (4 * pow(a, 3, p) + 27 * b * b)) % p
            disc_Ed = (-16 * (4 * pow(ad, 3, p) + 27 * bd * bd)) % p
            if disc_Ed != (pow(d, 6, p) * disc_E) % p:
                violations += 1
            jEd = (1728 * 4 * pow(ad, 3, p) * pow((4 * pow(ad, 3, p) + 27 * bd * bd) % p, -1, p)) % p
            j_inv_checks += 1
            if jEd != jE:
                violations += 1

        # Exact Legendre order of non-square twist E^{d_ns}: verify #E + #E^d = 2p + 2
        ad_ns = (d_ns * d_ns * a) % p
        bd_ns = (d_ns * d_ns * d_ns * b) % p
        N_twist = exact_order_legendre(ad_ns, bd_ns, p)
        trace_negation_checks += 1
        if r + N_twist != 2 * p + 2:
            violations += 1

        # Verify x-fiber complementarity across all x in F_p
        for x in range(p):
            rhs_E = (x * x * x + a * x + b) % p
            X_tw = (d_ns * x) % p
            rhs_Ed = (X_tw ** 3 + ad_ns * X_tw + bd_ns) % p
            leg_E = legendre(rhs_E, p)
            leg_Ed = legendre(rhs_Ed, p)
            x_fiber_checks += 1
            if leg_E == 0:
                if leg_Ed != 0:
                    violations += 1
            else:
                if leg_Ed != -leg_E:
                    violations += 1

        # 1. Square twist over F_p: (x, y) -> (s^2*x, s^3*y)
        ad_sq = (d_sq * d_sq * a) % p
        bd_sq = (d_sq * d_sq * d_sq * b) % p
        s2 = d_sq
        s3 = pow(s_sq, 3, p)
        inv_s2 = pow(s2, -1, p)
        inv_s3 = pow(s3, -1, p)

        # 2. Non-square twist over F_{p^2} = F_p[s]/(s^2 - d_ns):
        #    s = (0, 1), s^2 = (d_ns, 0), s^3 = (0, d_ns)
        ad_ns_fp2 = (ad_ns, 0)
        bd_ns_fp2 = (bd_ns, 0)

        for _ in range(50):
            n1 = rng.randrange(1, r)
            n2 = rng.randrange(1, r)
            P1 = ec_mul(n1, G, a, p)
            P2 = ec_mul(n2, G, a, p)
            Psum = ec_add(P1, P2, a, p)

            # Square-twist F_p isomorphism + inverse + homomorphism
            def map_sq(P):
                if P is None:
                    return None
                return ((s2 * P[0]) % p, (s3 * P[1]) % p)

            Q1 = map_sq(P1)
            Q2 = map_sq(P2)
            fp_iso_checks += 1
            if (Q1[1] ** 2 - (Q1[0] ** 3 + ad_sq * Q1[0] + bd_sq)) % p != 0:
                violations += 1
            if ((Q1[0] * inv_s2) % p, (Q1[1] * inv_s3) % p) != P1:
                violations += 1
            fp_hom_checks += 1
            if map_sq(Psum) != ec_add(Q1, Q2, ad_sq, p):
                violations += 1

            # Non-square-twist F_{p^2} isomorphism + homomorphism
            def map_ns_fp2(P):
                if P is None:
                    return None
                # (s^2 * x, s^3 * y) = ((d_ns * x, 0), (0, d_ns * y))
                return (((d_ns * P[0]) % p, 0), (0, (d_ns * P[1]) % p))

            R1 = map_ns_fp2(P1)
            R2 = map_ns_fp2(P2)
            fp2_iso_checks += 1
            lhs_r1 = fp2_mul(R1[1], R1[1], d_ns, p)
            x1_sq = fp2_mul(R1[0], R1[0], d_ns, p)
            x1_cu = fp2_mul(x1_sq, R1[0], d_ns, p)
            rhs_r1 = fp2_add(fp2_add(x1_cu, fp2_mul(ad_ns_fp2, R1[0], d_ns, p), p), bd_ns_fp2, p)
            if lhs_r1 != rhs_r1:
                violations += 1
            fp2_hom_checks += 1
            if map_ns_fp2(Psum) != ec_fp2_add(R1, R2, ad_ns_fp2, d_ns, p):
                violations += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9358_quad_twist.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_certified": len(PRIMES),
        "j_inv_and_disc_checks": j_inv_checks,
        "trace_negation_checks": trace_negation_checks,
        "x_fiber_complementarity_checks": x_fiber_checks,
        "fp_square_twist_iso_checks": fp_iso_checks,
        "fp_square_twist_hom_checks": fp_hom_checks,
        "fp2_nonsquare_twist_iso_checks": fp2_iso_checks,
        "fp2_nonsquare_twist_hom_checks": fp2_hom_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
