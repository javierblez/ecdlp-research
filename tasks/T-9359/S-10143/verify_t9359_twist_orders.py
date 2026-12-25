#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9359 (ECDLP.R1068.H2):
Quadratic-twist order conservation N + N' = 2(p+1), product N*N' = (p+1)^2 - t^2 = #E(F_{p^2}),
sum of squares N^2 + N'^2 = 2(p+1)^2 + 2t^2, Hasse bounds, parity, common-divisor bounds,
supersingular (t=0) and anomalous (N=p, N'=p+2) witnesses."""

import json
import math
import sys
import time

SEED = 9359
PRIMES = (101, 211, 401, 809, 1009)


def legendre(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    return 1 if pow(n, (p - 1) // 2, p) == 1 else -1


def exact_order_fp(a: int, b: int, p: int) -> int:
    total = p + 1
    for x in range(p):
        total += legendre((x * x * x + a * x + b) % p, p)
    return total


def fp2_mul(x, y, d: int, p: int):
    return ((x[0] * y[0] + d * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)


def fp2_is_square(z, d: int, p: int) -> int:
    """Return 0 if z == 0, +1 if z is a nonzero square in F_{p^2}, -1 otherwise.
    In F_{p^2}, z != 0 is a square iff norm(z) = z0^2 - d*z1^2 is a square in F_p."""
    if z == (0, 0):
        return 0
    norm = (z[0] * z[0] - d * z[1] * z[1]) % p
    return legendre(norm, p)


def exact_order_fp2(a: int, b: int, d: int, p: int) -> int:
    """Directly enumerate all p^2 elements of F_{p^2} = F_p[s]/(s^2 - d) to count #E(F_{p^2})."""
    total = p * p + 1
    for u in range(p):
        for v in range(p):
            x = (u, v)
            x2 = fp2_mul(x, x, d, p)
            x3 = fp2_mul(x2, x, d, p)
            rhs = ((x3[0] + a * u + b) % p, (x3[1] + a * v) % p)
            total += fp2_is_square(rhs, d, p)
    return total


def smallest_nonsquare(p: int) -> int:
    d = 2
    while legendre(d, p) != -1:
        d += 1
    return d


def main() -> None:
    t0 = time.perf_counter()

    violations = 0
    curves_checked = 0
    ext2_direct_checks = 0
    hasse_checks = 0
    gcd_checks = 0

    for p in PRIMES:
        d = smallest_nonsquare(p)
        found = 0
        for a in range(1, 30):
            for b in range(1, 30):
                if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                    continue
                N = exact_order_fp(a, b, p)
                ad = (d * d * a) % p
                bd = (d * d * d * b) % p
                Np = exact_order_fp(ad, bd, p)
                t = p + 1 - N

                curves_checked += 1
                if Np != p + 1 + t:
                    violations += 1
                if N + Np != 2 * (p + 1):
                    violations += 1
                if N * Np != (p + 1) ** 2 - t * t:
                    violations += 1
                if N * N + Np * Np != 2 * (p + 1) ** 2 + 2 * t * t:
                    violations += 1
                if Np - N != 2 * t:
                    violations += 1
                if N * Np != p * p + 1 - (t * t - 2 * p):
                    violations += 1

                # Hasse bounds
                hasse_checks += 1
                if not (t * t <= 4 * p):
                    violations += 1
                if not ((p - 1) ** 2 <= N * Np <= (p + 1) ** 2):
                    violations += 1
                if not (2 * (p + 1) ** 2 <= N * N + Np * Np <= 2 * (p * p + 6 * p + 1)):
                    violations += 1

                # Parity & common divisor checks
                gcd_checks += 1
                if (Np - N) % 2 != 0:
                    violations += 1
                g = math.gcd(N, Np)
                if (2 * (p + 1)) % g != 0 or (2 * abs(t)) % g != 0:
                    violations += 1

                # Direct F_{p^2} enumeration check on p=101 for first 3 curves
                if p == 101 and found < 3:
                    N2 = exact_order_fp2(a, b, d, p)
                    ext2_direct_checks += 1
                    if N2 != N * Np:
                        violations += 1

                found += 1
                if found >= 10:
                    break
            if found >= 10:
                break

    # Supersingular witness: y^2 = x^3 + x over p = 107 == 3 (mod 4) has t = 0, N = N' = 108
    p_ss = 107
    d_ss = smallest_nonsquare(p_ss)
    N_ss = exact_order_fp(1, 0, p_ss)
    Np_ss = exact_order_fp((d_ss * d_ss) % p_ss, 0, p_ss)
    ss_ok = (N_ss == p_ss + 1 and Np_ss == p_ss + 1 and N_ss == Np_ss)
    if not ss_ok:
        violations += 1

    # Anomalous witness over p = 101: find curve with N = 101, verify N' = 103
    p_an = 101
    d_an = smallest_nonsquare(p_an)
    an_ok = False
    for a in range(1, p_an):
        for b in range(1, p_an):
            if (4 * pow(a, 3, p_an) + 27 * b * b) % p_an == 0:
                continue
            if exact_order_fp(a, b, p_an) == p_an:
                Np_an = exact_order_fp((d_an * d_an * a) % p_an, (d_an ** 3 * b) % p_an, p_an)
                an_ok = (Np_an == p_an + 2 and p_an * Np_an == (p_an + 1) ** 2 - 1)
                break
        if an_ok:
            break
    if not an_ok:
        violations += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9359_twist_orders.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "primes_tested": len(PRIMES),
        "curves_checked": curves_checked,
        "hasse_bound_checks": hasse_checks,
        "parity_and_gcd_checks": gcd_checks,
        "ext2_direct_enumeration_checks": ext2_direct_checks,
        "supersingular_witness_verified": ss_ok,
        "anomalous_twist_witness_verified": an_ok,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
