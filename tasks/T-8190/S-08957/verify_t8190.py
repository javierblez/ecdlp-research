#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8190 (ECDLP.R357.H3):
Twist order complementarity N + N' = 2(p + 1) and Hasse product bound.

Verifies:
  1. Exact curve and twist orders N, N' on concrete prime-field curves
     (p = 10007 and p = 100003, y^2 = x^3 + x + 1 and its quadratic twist)
     via exact Legendre character sums, confirming N + N' = 2(p+1),
     N*N' = (p+1)^2 - t^2, and (p-1)^2 <= N*N' (Hasse product bound).
  2. Twist-security largest prime factor for Curve25519 and NIST P-256:
     Curve25519 twist order = 2(p+1) - 8*l = 4*Qc with Qc a 253-bit probable
     prime; NIST P-256 twist order = 2(p+1) - n = 3*5*13*179*Q with Q a
     241-bit probable prime; both cofactors small and largest prime factors
     > 2^200.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import json
import math

SMALL_CURVES = [(10007, 1, 1), (100003, 1, 1)]


def is_prime(n):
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


def is_probable_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
            continue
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def find_nonresidue(p):
    d = 2
    while legendre(d, p) != -1:
        d += 1
    return d


def point_count(p, a, b):
    total = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        leg = legendre(rhs, p)
        if leg == 1:
            total += 2
    return total


def main():
    violations = 0
    complement_ok = 0
    hasse_product_ok = 0
    hasse_bound_ok = 0
    for p, a, b in SMALL_CURVES:
        if not is_prime(p):
            violations += 1
        N = point_count(p, a, b)
        t = p + 1 - N
        d = find_nonresidue(p)
        a_tw = (a * d * d) % p
        b_tw = (b * pow(d, 3, p)) % p
        N_twist = point_count(p, a_tw, b_tw)
        if N + N_twist == 2 * (p + 1):
            complement_ok += 1
        else:
            violations += 1
        if N * N_twist == (p + 1) ** 2 - t * t:
            hasse_product_ok += 1
        else:
            violations += 1
        if t * t <= 4 * p and (p - 1) ** 2 <= N * N_twist:
            hasse_bound_ok += 1
        else:
            violations += 1

    # Curve25519 twist order and largest prime factor
    p_c = (1 << 255) - 19
    l_c = (1 << 252) + 27742317777372353535851937790883648493
    N_c = 8 * l_c
    Np_c = 2 * (p_c + 1) - N_c
    if N_c + Np_c != 2 * (p_c + 1):
        violations += 1
    if Np_c % 4 != 0:
        violations += 1
    Qc = Np_c // 4
    c25519_lpf_prime = is_probable_prime(Qc)
    if not (Np_c == 4 * Qc and c25519_lpf_prime and Qc.bit_length() > 200):
        violations += 1

    # NIST P-256 twist order and largest prime factor
    p2 = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
    n2 = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
    Np2 = 2 * (p2 + 1) - n2
    if n2 + Np2 != 2 * (p2 + 1):
        violations += 1
    cofactor2 = 3 * 5 * 13 * 179
    if Np2 % cofactor2 != 0:
        violations += 1
    Q2 = Np2 // cofactor2
    p256_lpf_prime = is_probable_prime(Q2)
    if not (Np2 == cofactor2 * Q2 and p256_lpf_prime and Q2.bit_length() > 200):
        violations += 1

    both_lpf_gt_200 = Qc.bit_length() > 200 and Q2.bit_length() > 200
    out = {
        "task": "T-8190",
        "ok": violations == 0,
        "violations": violations,
        "small_curves_tested": len(SMALL_CURVES),
        "exact_order_complement_ok": complement_ok,
        "exact_product_formula_ok": hasse_product_ok,
        "hasse_product_bound_ok": hasse_bound_ok,
        "curve25519_twist_cofactor": 4,
        "curve25519_twist_lpf_bits": Qc.bit_length(),
        "curve25519_twist_lpf_probable_prime": c25519_lpf_prime,
        "p256_twist_cofactor": cofactor2,
        "p256_twist_lpf_bits": Q2.bit_length(),
        "p256_twist_lpf_probable_prime": p256_lpf_prime,
        "both_twist_lpf_gt_2pow200": both_lpf_gt_200,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8190 twist order complementarity and twist-security verifier: p=10007,100003,25519,P-256.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
