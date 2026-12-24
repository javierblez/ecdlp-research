#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7783 (Deuring's Hasse invariant & Picard-Fuchs ODE).

Verifies across all odd primes p in [3..47]:
1. H_p(T) = sum_{i=0}^m C(m, i)^2 * T^i (m = (p-1)/2) equals (-1)^m * coeff_{p-1}((X(X-1)(X-T))^m) mod p.
2. Exact point-count congruence #E_lambda(F_p) == 1 - (-1)^m * H_p(lambda) (mod p) for all
   lambda in F_p - {0, 1}, and exact supersingularity iff H_p(lambda) == 0 (mod p).
3. Picard-Fuchs differential equation 4*T*(1-T)*H_p'' + 4*(1-2*T)*H_p' - H_p == 0 in F_p[T],
   and gcd(H_p, H_p') == 1 in F_p[T] (separability / no repeated roots).
Pure arithmetic geometry; no named curves and no ECDLP security claim.
"""

import json
import math


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def poly_trim(a, p):
    a = [c % p for c in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_add(a, b, p):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res, p)


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res, p)


def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res, p)


def poly_pow(a, e, p):
    res = [1 % p]
    base = list(a)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, p)
        base = poly_mul(base, base, p)
        e >>= 1
    return res


def poly_deriv(a, p):
    if len(a) <= 1:
        return [0]
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def poly_eval(a, x, p):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc


def poly_mod(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    assert b != [0]
    inv_lead = pow(b[-1], p - 2, p)
    while len(a) >= len(b) and a != [0]:
        shift = len(a) - len(b)
        factor = (a[-1] * inv_lead) % p
        for i in range(len(b)):
            a[shift + i] = (a[shift + i] - factor * b[i]) % p
        a = poly_trim(a, p)
    return a


def poly_gcd(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b != [0]:
        a, b = b, poly_mod(a, b, p)
    if a != [0]:
        inv_lead = pow(a[-1], p - 2, p)
        a = [(c * inv_lead) % p for c in a]
    return a


def legendre_point_count(p, lam):
    # Precompute square root counts in F_p
    sq_cnt = [0] * p
    for y in range(p):
        sq_cnt[(y * y) % p] += 1
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * (x - 1) * (x - lam)) % p
        total += sq_cnt[rhs]
    return total


def main():
    primes = [p for p in range(3, 48) if is_prime(p)]

    primes_checked = 0
    lambda_checks = 0
    coeff_checks = 0
    supersingular_fp_roots = 0
    pf_ode_checks = 0
    separable_checks = 0
    violations = 0

    for p in primes:
        primes_checked += 1
        m = (p - 1) // 2
        sign_m = (p - 1) if (m % 2 == 1) else 1

        # Build H_p(T) = sum_{i=0}^m C(m, i)^2 * T^i mod p
        H = [(math.comb(m, i) ** 2) % p for i in range(m + 1)]
        H = poly_trim(H, p)

        # Check H(0) == 1 and H(1) != 0
        if poly_eval(H, 0, p) != 1 or poly_eval(H, 1, p) == 0:
            violations += 1

        # Check Picard-Fuchs ODE: 4*T*(1-T)*H'' + 4*(1-2*T)*H' - H == 0 mod p
        Hp = poly_deriv(H, p)
        Hpp = poly_deriv(Hp, p)
        term1 = poly_mul([0, 4 % p, (-4) % p], Hpp, p)
        term2 = poly_mul([4 % p, (-8) % p], Hp, p)
        pf = poly_sub(poly_add(term1, term2, p), H, p)
        if pf != [0]:
            violations += 1
        pf_ode_checks += 1

        # Check gcd(H_p, H_p') == 1 (separability)
        if poly_gcd(H, Hp, p) != [1]:
            violations += 1
        separable_checks += 1

        # Check every lambda in F_p \ {0, 1}
        for lam in range(2, p):
            # Exact point count
            cnt = legendre_point_count(p, lam)
            hval = poly_eval(H, lam, p)
            if (cnt % p) != ((1 - sign_m * hval) % p):
                violations += 1
            # Supersingularity iff H_p(lam) == 0 mod p
            is_ss = ((cnt - 1) % p == 0)
            if is_ss != (hval == 0):
                violations += 1
            if is_ss:
                supersingular_fp_roots += 1
            lambda_checks += 1

            # Explicit polynomial coefficient check on small/medium lambdas (and all for p <= 23)
            if p <= 23 or lam <= 5:
                # f(X) = X * (X - 1) * (X - lam) = X^3 - (1+lam) X^2 + lam X
                f = [0, lam % p, (-(1 + lam)) % p, 1 % p]
                fm = poly_pow(f, m, p)
                c_pm1 = fm[p - 1] if len(fm) > p - 1 else 0
                if c_pm1 != (sign_m * hval) % p:
                    violations += 1
                coeff_checks += 1

    result = {
        "task_id": "T-7783",
        "primes_checked": primes_checked,
        "max_prime": max(primes),
        "lambda_checks": lambda_checks,
        "coeff_checks": coeff_checks,
        "supersingular_fp_roots": supersingular_fp_roots,
        "pf_ode_checks": pf_ode_checks,
        "separable_checks": separable_checks,
        "violations": violations,
        "all_passed": violations == 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    assert violations == 0, f"Found {violations} violations!"


if __name__ == "__main__":
    main()
