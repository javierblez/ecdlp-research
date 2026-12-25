#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8675:
Verifies the Hasse invariant congruence
  A_p = [x^(p-1)] (x^3 + a*x + b)^((p-1)/2) mod p == t (mod p)
where t = p + 1 - |E_{a,b}(F_p)| is the exact Frobenius trace, and exact
supersingularity detection A_p == 0 (mod p) <=> t == 0, across 40 curves
over all 8 primes p in {101, 103, 107, 109, 251, 257, 503, 509}:
  - j = 0 curves (a = 0, b = 1): supersingular iff p = 2 mod 3
  - j = 1728 curves (a = 1, b = 0): supersingular iff p = 3 mod 4
  - CM j = -3375 (D = 7) curves (supersingular iff (-7/p) = -1)
  - Generic curves (a, b) with nonzero a, b
Cross-checks the O(p) multinomial formula for A_p against direct polynomial
exponentiation (x^3 + a*x + b)^((p-1)/2) mod p on all 40 curves.
"""
import json

PRIMES = (101, 103, 107, 109, 251, 257, 503, 509)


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


def hasse_invariant_multinomial(p: int, a: int, b: int) -> int:
    """Compute A_p = [x^(p-1)] (x^3 + a*x + b)^((p-1)/2) mod p in O(p) time
    via multinomial sum over 3*i + j = p - 1, i + j + k = m = (p - 1) // 2,
    i.e., j = 2*m - 3*i, k = 2*i - m for ceil(m/2) <= i <= floor(2*m/3).
    """
    m = (p - 1) // 2
    fact = [1] * (m + 1)
    for t in range(1, m + 1):
        fact[t] = (fact[t - 1] * t) % p
    inv_fact = [1] * (m + 1)
    inv_fact[m] = pow(fact[m], p - 2, p)
    for t in range(m, 0, -1):
        inv_fact[t - 1] = (inv_fact[t] * t) % p

    i_lo = (m + 1) // 2
    i_hi = (2 * m) // 3
    total = 0
    for i in range(i_lo, i_hi + 1):
        j = 2 * m - 3 * i
        k = 2 * i - m
        coeff = fact[m] * inv_fact[i] % p * inv_fact[j] % p * inv_fact[k] % p
        term = coeff * pow(a % p, j, p) % p * pow(b % p, k, p) % p
        total = (total + term) % p
    return total


def poly_mul_mod(f, g, p: int, max_deg: int):
    deg_f = len(f) - 1
    deg_g = len(g) - 1
    out_len = min(deg_f + deg_g, max_deg) + 1
    out = [0] * out_len
    for i, cf in enumerate(f):
        if cf == 0:
            continue
        limit = min(deg_g, max_deg - i)
        for j in range(limit + 1):
            cg = g[j]
            if cg:
                out[i + j] = (out[i + j] + cf * cg) % p
    return out


def hasse_invariant_poly(p: int, a: int, b: int) -> int:
    """Direct polynomial exponentiation [x^(p-1)] (x^3 + a*x + b)^((p-1)/2) mod p."""
    m = (p - 1) // 2
    max_deg = p - 1
    base = [b % p, a % p, 0, 1]
    res = [1]
    e = m
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, base, p, max_deg)
        e >>= 1
        if e > 0:
            base = poly_mul_mod(base, base, p, max_deg)
    return res[p - 1] if len(res) > p - 1 else 0


def exact_frobenius_trace(p: int, a: int, b: int) -> int:
    """Compute exact Frobenius trace t = p + 1 - |E_{a,b}(F_p)| via Legendre sum."""
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[(y * y) % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x * x + a * x + b) % p]
    # |E(F_p)| = p + 1 + s, so t = p + 1 - |E(F_p)| = -s
    return -s


def main() -> None:
    violations = 0
    primes_ok = 0
    total_curves = 0
    nonsingular_ok = 0
    poly_crosscheck_ok = 0
    congruence_plus_ok = 0
    congruence_minus_matches = 0
    ss_iff_ok = 0

    j0_ss_count = 0
    j0_ord_count = 0
    j1728_ss_count = 0
    j1728_ord_count = 0
    cm7_ss_count = 0
    cm7_ord_count = 0
    generic_ss_count = 0
    generic_ord_count = 0

    for p in PRIMES:
        if is_prime(p) and p >= 5:
            primes_ok += 1
        else:
            violations += 1
            continue

        # Build 5 curves per prime (40 total):
        # 1. j = 0: y^2 = x^3 + 1
        # 2. j = 1728: y^2 = x^3 + x
        # 3. CM D = 7 (j = -3375): c = j / (1728 - j) mod p, a = 3c, b = 2c
        # 4-5. Two deterministic generic curves (a, b)
        j7 = (-3375) % p
        c7 = (j7 * pow((1728 - j7) % p, p - 2, p)) % p
        a7, b7 = (3 * c7) % p, (2 * c7) % p

        curves = [
            ("j0", 0, 1),
            ("j1728", 1, 0),
            ("cm7", a7, b7),
            ("gen1", 2, 3),
            ("gen2", 5, 7),
        ]

        for label, a, b in curves:
            # Ensure nonsingularity (if a generic curve were singular, adjust b)
            while (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                b = (b + 1) % p
            total_curves += 1
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0:
                nonsingular_ok += 1
            else:
                violations += 1

            ap_mult = hasse_invariant_multinomial(p, a, b)
            ap_poly = hasse_invariant_poly(p, a, b)
            if ap_mult == ap_poly:
                poly_crosscheck_ok += 1
            else:
                violations += 1

            t = exact_frobenius_trace(p, a, b)
            t_mod_p = t % p

            # Verify exact congruence A_p == t (mod p)
            if ap_mult == t_mod_p:
                congruence_plus_ok += 1
            else:
                violations += 1

            # Record how often -A_p == t (mod p) (only when t == 0!)
            if (-ap_mult) % p == t_mod_p:
                congruence_minus_matches += 1

            # Verify A_p == 0 <=> t == 0
            is_ss = (t == 0)
            if (ap_mult == 0) == is_ss:
                ss_iff_ok += 1
            else:
                violations += 1

            # Cross-check classical supersingularity laws for j=0, j=1728, j=-3375
            if label == "j0":
                if is_ss != (p % 3 == 2):
                    violations += 1
                if is_ss:
                    j0_ss_count += 1
                else:
                    j0_ord_count += 1
            elif label == "j1728":
                if is_ss != (p % 4 == 3):
                    violations += 1
                if is_ss:
                    j1728_ss_count += 1
                else:
                    j1728_ord_count += 1
            elif label == "cm7":
                leg_m7 = pow((-7) % p, (p - 1) // 2, p)
                if is_ss != (leg_m7 == p - 1):
                    violations += 1
                if is_ss:
                    cm7_ss_count += 1
                else:
                    cm7_ord_count += 1
            else:
                if is_ss:
                    generic_ss_count += 1
                else:
                    generic_ord_count += 1

    total_ss = j0_ss_count + j1728_ss_count + cm7_ss_count + generic_ss_count
    total_ord = j0_ord_count + j1728_ord_count + cm7_ord_count + generic_ord_count

    res = {
        "cm7_ord_count": cm7_ord_count,
        "cm7_ss_count": cm7_ss_count,
        "congruence_minus_matches": congruence_minus_matches,
        "congruence_plus_ok": congruence_plus_ok,
        "generic_ord_count": generic_ord_count,
        "generic_ss_count": generic_ss_count,
        "j0_ord_count": j0_ord_count,
        "j0_ss_count": j0_ss_count,
        "j1728_ord_count": j1728_ord_count,
        "j1728_ss_count": j1728_ss_count,
        "nonsingular_ok": nonsingular_ok,
        "poly_crosscheck_ok": poly_crosscheck_ok,
        "primes_ok": primes_ok,
        "ss_iff_ok": ss_iff_ok,
        "total_curves": total_curves,
        "total_ordinary": total_ord,
        "total_supersingular": total_ss,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
