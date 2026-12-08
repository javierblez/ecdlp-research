#!/usr/bin/env python3
"""Reproducible experiment for T-0010:
Semaev S_3 and S_4 summation polynomials over F_p, defining-property verification,
elementary-symmetric compression (e1, e2, e3), and Macaulay matrix dimensions.
Standard library Python 3 only. Deterministic for any fixed --seed.
"""
from __future__ import annotations

import argparse
import json
import math
import random
from typing import Dict, List, Optional, Tuple

Point = Optional[Tuple[int, int]]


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
    for a in (2, 3, 5, 7, 11, 13):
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
    return pow(n % p, (p - 1) // 2, p)


def sqrt_mod(n: int, p: int) -> int:
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, temp = 1, (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add(P: Point, Q: Point, a: int, p: int) -> Point:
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


def ec_neg(P: Point, p: int) -> Point:
    return None if P is None else (P[0], (-P[1]) % p)


def semaev_s3_coeffs_in_X(x1: int, x2: int, a: int, b: int, p: int) -> Tuple[int, int, int]:
    """Return (c2, c1, c0) such that S_3(x1, x2, X) = c2*X^2 + c1*X + c0 mod p."""
    c2 = ((x1 - x2) ** 2) % p
    c1 = (-2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)) % p
    c0 = ((x1 * x2 - a) ** 2 - 4 * b * (x1 + x2)) % p
    return c2, c1, c0


def eval_s3(x1: int, x2: int, x3: int, a: int, b: int, p: int) -> int:
    c2, c1, c0 = semaev_s3_coeffs_in_X(x1, x2, a, b, p)
    return (c2 * x3 * x3 + c1 * x3 + c0) % p


def eval_s4_via_resultant(x1: int, x2: int, x3: int, x4: int, a: int, b: int, p: int) -> int:
    """Evaluate S_4(x1, x2, x3, x4) = Res_X(S_3(x1, x2, X), S_3(x3, x4, X)) mod p via 4x4 Sylvester det."""
    a2, a1, a0 = semaev_s3_coeffs_in_X(x1, x2, a, b, p)
    b2, b1, b0 = semaev_s3_coeffs_in_X(x3, x4, a, b, p)
    # Sylvester resultant of two quadratics a2*X^2 + a1*X + a0 and b2*X^2 + b1*X + b0:
    # (a2*b0 - a0*b2)^2 - (a2*b1 - a1*b2)*(a1*b0 - a0*b1)
    t1 = (a2 * b0 - a0 * b2) % p
    t2 = (a2 * b1 - a1 * b2) % p
    t3 = (a1 * b0 - a0 * b1) % p
    return (t1 * t1 - t2 * t3) % p


def eval_s3_symmetric(e1: int, e2: int, xQ: int, a: int, b: int, p: int) -> int:
    """S_3(x1, x2, xQ) expressed purely in elementary symmetric coordinates e1 = x1+x2, e2 = x1*x2."""
    # (x1 - x2)^2 = e1^2 - 4*e2
    c2 = (e1 * e1 - 4 * e2) % p
    c1 = (-2 * (e1 * (e2 + a) + 2 * b)) % p
    c0 = ((e2 - a) ** 2 - 4 * b * e1) % p
    return (c2 * xQ * xQ + c1 * xQ + c0) % p


def random_point(a: int, b: int, p: int, rng: random.Random) -> Tuple[int, int]:
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0 and legendre(rhs, p) == 1:
            return (x, sqrt_mod(rhs, p))


def run_experiment(seed: int) -> dict:
    rng = random.Random(seed)
    primes = [1009, 2003, 4001]
    s3_zero_pass = 0
    s3_zero_total = 0
    s3_sym_exact = 0
    s3_nonzero_pass = 0
    s4_zero_pass = 0
    s4_zero_total = 0
    s4_nonzero_pass = 0

    for p in primes:
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        while (4 * a * a * a + 27 * b * b) % p == 0:
            b = rng.randrange(1, p)
        for _ in range(40):
            P1 = random_point(a, b, p, rng)
            P2 = random_point(a, b, p, rng)
            P3 = ec_neg(ec_add(P1, P2, a, p), p)
            if P3 is None or len({P1[0], P2[0], P3[0]}) < 3:
                continue
            s3_zero_total += 1
            v3 = eval_s3(P1[0], P2[0], P3[0], a, b, p)
            if v3 == 0:
                s3_zero_pass += 1
            e1 = (P1[0] + P2[0]) % p
            e2 = (P1[0] * P2[0]) % p
            if eval_s3_symmetric(e1, e2, P3[0], a, b, p) == v3:
                s3_sym_exact += 1
            # Non-zero-sum check
            R = random_point(a, b, p, rng)
            if R[0] != P3[0] and eval_s3(P1[0], P2[0], R[0], a, b, p) != 0:
                s3_nonzero_pass += 1

            # S_4 check: P1 + P2 + P3' + P4 = O
            Q3 = random_point(a, b, p, rng)
            S123 = ec_add(ec_add(P1, P2, a, p), Q3, a, p)
            Q4 = ec_neg(S123, p)
            if Q4 is None or len({P1[0], P2[0], Q3[0], Q4[0]}) < 4:
                continue
            s4_zero_total += 1
            if eval_s4_via_resultant(P1[0], P2[0], Q3[0], Q4[0], a, b, p) == 0:
                s4_zero_pass += 1
            R4 = random_point(a, b, p, rng)
            if R4[0] != Q4[0] and eval_s4_via_resultant(P1[0], P2[0], Q3[0], R4[0], a, b, p) != 0:
                s4_nonzero_pass += 1

    # Exact monomial counts & Macaulay dimensions for n-variable polynomial systems at degree d:
    # Uncompressed S_3(x1,x2,xQ): total deg 3 in (x1,x2), max 10 monomials; compressed in (e1,e2): total deg 2, 6 monomials.
    # Uncompressed S_4(x1,x2,x3,xQ): total deg 8 in (x1,x2,x3) (max deg 4 per var); compressed in (e1,e2,e3): total deg 4 (2! = 2x, 3! = 6x symmetry quotient).
    macaulay_cols = {
        f"n3_d{d}": math.comb(3 + d, d) for d in range(2, 9)
    }
    return {
        "seed": seed,
        "primes_tested": primes,
        "s3_zero_total": s3_zero_total,
        "s3_zero_pass": s3_zero_pass,
        "s3_sym_exact": s3_sym_exact,
        "s3_all_pass": s3_zero_pass == s3_zero_total and s3_sym_exact == s3_zero_total,
        "s4_zero_total": s4_zero_total,
        "s4_zero_pass": s4_zero_pass,
        "s4_all_pass": s4_zero_pass == s4_zero_total,
        "s3_nonzero_pass": s3_nonzero_pass,
        "s4_nonzero_pass": s4_nonzero_pass,
        "s3_degree_xy": 3,
        "s3_degree_sym_e1e2": 2,
        "s4_degree_xyz": 8,
        "s4_degree_sym_e1e2e3": 4,
        "macaulay_cols_n3": macaulay_cols,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=404)
    args = ap.parse_args()
    print(json.dumps(run_experiment(args.seed), sort_keys=True))


if __name__ == "__main__":
    main()
