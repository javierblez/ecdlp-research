#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7314 (ECDLP.R349J0.H2).

For the first 20 primes p == 1 (mod 3), p in [7, 193], and all six
sextic-twist classes b = g^k (k = 0..5) for a primitive root g mod p
(120 curves total), verify:

  (1) Level-2 ASD congruence: c_{p^2} - t*c_p + p == 0 (mod p^2).
  (2) alpha = c_{p^2} * c_p^{-1} (mod p^2) satisfies alpha == t (mod p)
      and alpha^2 - t*alpha + p == 0 (mod p^2).
  (3) Signed trace recovery t_rec = (alpha + p*alpha^{-1}) mod p^2,
      centered in (-p^2/2, p^2/2), equals the exact point-counted trace t.

Here c_n(b) = binom(3k, k) * b^k (mod p^2) for n = 6k + 1. Binomial
coefficients are computed mod p^2 by exact p-adic factorial valuation
tracking of the unit parts.
"""

import json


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


def factor(n):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append(n)
    return fs


def primitive_root(p):
    fs = factor(p - 1)
    g = 2
    while True:
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g
        g += 1


def vp_factorial(n, p):
    v = 0
    while n:
        n //= p
        v += n
    return v


def unit_factorial_mod(n, p, mod):
    """Unit part n! / p^{v_p(n!)} modulo mod = p^2."""
    res = 1
    while n > 0:
        prod = 1
        for i in range(1, n + 1):
            if i % p != 0:
                prod = (prod * i) % mod
        res = (res * prod) % mod
        n //= p
    return res


def binom_mod_p_sq(N, K, p):
    """C(N, K) modulo p^2 using p-adic factorial valuation tracking."""
    mod = p * p
    v = vp_factorial(N, p) - vp_factorial(K, p) - vp_factorial(N - K, p)
    if v >= 2:
        return 0
    num = unit_factorial_mod(N, p, mod)
    den = (unit_factorial_mod(K, p, mod) * unit_factorial_mod(N - K, p, mod)) % mod
    u = (num * pow(den, -1, mod)) % mod
    return (u * (p ** v)) % mod


def point_trace(p, b):
    """Exact trace t = p + 1 - #E_b(F_p) by direct point counting."""
    total = 1  # point at infinity
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, exp, p) == 1:
            total += 2
    return p + 1 - total


def main():
    primes = []
    n = 7
    while len(primes) < 20:
        if n % 3 == 1 and is_prime(n):
            primes.append(n)
        n += 1
    assert primes[0] == 7 and primes[-1] == 193 and len(primes) == 20

    curves = 0
    level2_pass = 0
    unit_root_pass = 0
    trace_rec_pass = 0
    level1_pass = 0
    coprime_pass = 0
    rows = []

    for p in primes:
        mod = p * p
        g = primitive_root(p)
        k1 = (p - 1) // 6
        k2 = (p * p - 1) // 6
        c_p_binom = binom_mod_p_sq(3 * k1, k1, p)
        c_p2_binom = binom_mod_p_sq(3 * k2, k2, p)

        for j in range(6):
            b = pow(g, j, p)
            t = point_trace(p, b)
            c_p = (c_p_binom * pow(b, k1, mod)) % mod
            c_p2 = (c_p2_binom * pow(b, k2, mod)) % mod

            curves += 1
            if (c_p - t) % p == 0:
                level1_pass += 1
            gcd_ok = (c_p % p) != 0
            if gcd_ok:
                coprime_pass += 1

            lvl2 = (c_p2 - t * c_p + p) % mod == 0
            if lvl2:
                level2_pass += 1

            alpha = (c_p2 * pow(c_p, -1, mod)) % mod
            ur = (alpha - t) % p == 0 and (alpha * alpha - t * alpha + p) % mod == 0
            if ur:
                unit_root_pass += 1

            inv_alpha = pow(alpha, -1, mod)
            t_rec = (alpha + p * inv_alpha) % mod
            if t_rec > mod // 2:
                t_rec -= mod
            tr = (t_rec == t)
            if tr:
                trace_rec_pass += 1

            rows.append((p, j, b, t, lvl2, ur, tr))

    ok = (
        curves == 120
        and level1_pass == 120
        and coprime_pass == 120
        and level2_pass == 120
        and unit_root_pass == 120
        and trace_rec_pass == 120
    )
    result = {
        "ok": ok,
        "curves": curves,
        "primes": len(primes),
        "level1_asd_pass": level1_pass,
        "coprime_pass": coprime_pass,
        "level2_asd_pass": level2_pass,
        "unit_root_pass": unit_root_pass,
        "trace_recovery_pass": trace_rec_pass,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
