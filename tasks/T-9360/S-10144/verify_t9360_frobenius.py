#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9360 (ECDLP.R1068.H3, closing Wave R1068 3/3):
Exact Z[pi]/(pi^2 - t*pi + p) arithmetic verifying pi^3 = (t^2 - p)*pi - t*p,
(pi - 1)*((t - pi) - 1) = p + 1 - t, Lucas trace recurrence for k = 0..12,
and direct F_p, F_{p^2}, F_{p^3} elliptic-curve point enumeration verifying
#E(F_{p^k}) = p^k + 1 - t_k = Nm(pi^k - 1)."""

import json
import sys
import time

SEED = 9360
PRIMES = (11, 17, 23, 29)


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


# Exact ring arithmetic in Z[pi] / (pi^2 - t*pi + p): pair (c0, c1) = c0 + c1*pi
def zpi_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def zpi_sub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def zpi_mul(u, v, p: int, t: int):
    # (u0 + u1*pi)(v0 + v1*pi) = (u0*v0 - p*u1*v1) + (u0*v1 + u1*v0 + t*u1*v1)*pi
    return (u[0] * v[0] - p * u[1] * v[1], u[0] * v[1] + u[1] * v[0] + t * u[1] * v[1])


def zpi_pow(u, k: int, p: int, t: int):
    res = (1, 0)
    acc = u
    while k > 0:
        if k & 1:
            res = zpi_mul(res, acc, p, t)
        acc = zpi_mul(acc, acc, p, t)
        k >>= 1
    return res


def frob_trace_seq(p: int, t: int, max_k: int):
    seq = [2, t]
    for _ in range(2, max_k + 1):
        seq.append(t * seq[-1] - p * seq[-2])
    return seq


# Exact F_{p^2} = F_p[s]/(s^2 - d)
def smallest_nonsquare(p: int) -> int:
    d = 2
    while legendre(d, p) != -1:
        d += 1
    return d


def fp2_mul(x, y, d: int, p: int):
    return ((x[0] * y[0] + d * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)


def exact_order_fp2(a: int, b: int, d: int, p: int) -> int:
    total = p * p + 1
    for u in range(p):
        for v in range(p):
            x = (u, v)
            x3 = fp2_mul(fp2_mul(x, x, d, p), x, d, p)
            rhs = ((x3[0] + a * u + b) % p, (x3[1] + a * v) % p)
            if rhs != (0, 0):
                norm = (rhs[0] * rhs[0] - d * rhs[1] * rhs[1]) % p
                total += legendre(norm, p)
    return total


# Exact F_{p^3} = F_p[z]/(z^3 + c1*z + c0) where z^3 + c1*z + c0 is irreducible over F_p
def find_irred_cubic(p: int):
    for c1 in range(p):
        for c0 in range(1, p):
            if all((x * x * x + c1 * x + c0) % p != 0 for x in range(p)):
                return c1, c0
    raise RuntimeError(f"No irreducible cubic over F_{p}")


def fp3_mul(x, y, c1: int, c0: int, p: int):
    # Multiply degree-2 polys mod (z^3 + c1*z + c0), so z^3 = -c1*z - c0, z^4 = -c1*z^2 - c0*z
    d0 = x[0] * y[0]
    d1 = x[0] * y[1] + x[1] * y[0]
    d2 = x[0] * y[2] + x[1] * y[1] + x[2] * y[0]
    d3 = x[1] * y[2] + x[2] * y[1]
    d4 = x[2] * y[2]
    # Reduce d4*z^4 -> d4*(-c1*z^2 - c0*z) and d3*z^3 -> d3*(-c1*z - c0)
    r0 = (d0 - c0 * d3) % p
    r1 = (d1 - c1 * d3 - c0 * d4) % p
    r2 = (d2 - c1 * d4) % p
    return (r0, r1, r2)


def exact_order_fp3(a: int, b: int, c1: int, c0: int, p: int) -> int:
    """Count #E(F_{p^3}) exactly by tabulating all squares y^2 in F_{p^3}."""
    sq_mult = {}
    for u0 in range(p):
        for u1 in range(p):
            for u2 in range(p):
                y = (u0, u1, u2)
                y2 = fp3_mul(y, y, c1, c0, p)
                sq_mult[y2] = sq_mult.get(y2, 0) + 1
    total = 1  # point at infinity
    for u0 in range(p):
        for u1 in range(p):
            for u2 in range(p):
                x = (u0, u1, u2)
                x3 = fp3_mul(fp3_mul(x, x, c1, c0, p), x, c1, c0, p)
                rhs = ((x3[0] + a * u0 + b) % p, (x3[1] + a * u1) % p, (x3[2] + a * u2) % p)
                total += sq_mult.get(rhs, 0)
    return total


def main() -> None:
    t0 = time.perf_counter()

    violations = 0
    curves_checked = 0
    ring_checks = 0
    lucas_k_checks = 0
    fp2_enum_checks = 0
    fp3_enum_checks = 0

    pi = (0, 1)

    for p in PRIMES:
        d_ns = smallest_nonsquare(p)
        c1, c0 = find_irred_cubic(p) if p == 11 else (0, 0)
        found = 0
        for a in range(1, p):
            for b in range(1, p):
                if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                    continue
                N = exact_order_fp(a, b, p)
                t = p + 1 - N
                pi_bar = (t, -1)  # t - pi

                curves_checked += 1
                # H3 part 1: pi^3 = (t^2 - p)*pi - t*p
                pi3 = zpi_pow(pi, 3, p, t)
                rhs_pi3 = (-t * p, t * t - p)
                ring_checks += 1
                if pi3 != rhs_pi3:
                    violations += 1

                # H3 part 2: (pi - 1)*((t - pi) - 1) = p + 1 - t
                norm_m1 = zpi_mul(zpi_sub(pi, (1, 0)), zpi_sub(pi_bar, (1, 0)), p, t)
                ring_checks += 1
                if norm_m1 != (p + 1 - t, 0):
                    violations += 1

                # Twist norm & F_{p^2} factorization
                norm_p1 = zpi_mul(zpi_add(pi, (1, 0)), zpi_add(pi_bar, (1, 0)), p, t)
                ring_checks += 1
                if norm_p1 != (p + 1 + t, 0):
                    violations += 1

                # Lucas trace sequence & extension norms for k = 0..12
                t_seq = frob_trace_seq(p, t, 12)
                for k in range(13):
                    pik = zpi_pow(pi, k, p, t)
                    pibk = zpi_pow(pi_bar, k, p, t)
                    lucas_k_checks += 1
                    if zpi_add(pik, pibk) != (t_seq[k], 0):
                        violations += 1
                    if zpi_mul(pik, pibk, p, t) != (p ** k, 0):
                        violations += 1
                    nk = zpi_mul(zpi_sub(pik, (1, 0)), zpi_sub(pibk, (1, 0)), p, t)
                    if nk != (p ** k + 1 - t_seq[k], 0):
                        violations += 1

                # Direct F_{p^2} enumeration check
                N2 = exact_order_fp2(a, b, d_ns, p)
                fp2_enum_checks += 1
                if N2 != p * p + 1 - t_seq[2]:
                    violations += 1

                # Direct F_{p^3} enumeration check on p = 11 (11^3 = 1331 elements)
                if p == 11:
                    N3 = exact_order_fp3(a, b, c1, c0, p)
                    fp3_enum_checks += 1
                    if N3 != p ** 3 + 1 - t_seq[3]:
                        violations += 1

                found += 1
                if found >= 5:
                    break
            if found >= 5:
                break

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9360_frobenius.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_checked": curves_checked,
        "ring_identity_checks": ring_checks,
        "lucas_k0_to_12_checks": lucas_k_checks,
        "fp2_direct_enum_checks": fp2_enum_checks,
        "fp3_direct_enum_checks": fp3_enum_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
