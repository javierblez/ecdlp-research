#!/usr/bin/env python3
"""Pure-stdlib verifier for the KSS18 (k=18, D=3) Cornacchia CM norm identities.

The cleared-denominator KSS18 polynomials are
    P(x) = x^8 + 5*x^7 + 7*x^6 + 37*x^5 + 188*x^4
           + 259*x^3 + 343*x^2 + 1763*x + 2401 = 21*p(x),
    T(x) = x^4 + 16*x + 7                      =  7*t(x),
    R(x) = x^6 + 37*x^3 + 343                  = 343*r(x),
    Y(x) = 5*x^4 + 14*x^3 + 94*x + 259         = 21*y(x).
The script searches x == 14 (mod 21), finds a concrete KSS18 prime pair
(p(x), r(x)), certifies both primes, and checks 4*p = t^2 + 3*y^2.
"""

import json
import math

SMALL_MR_BASES_64 = [2, 325, 9375, 28178, 450775, 9780504, 1795265022]


def P(x):
    return (x**8 + 5*x**7 + 7*x**6 + 37*x**5 + 188*x**4
            + 259*x**3 + 343*x**2 + 1763*x + 2401)


def T(x):
    return x**4 + 16*x + 7


def R_poly(x):
    return x**6 + 37*x**3 + 343


def Y(x):
    return 5*x**4 + 14*x**3 + 94*x + 259


def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if sieve[i]:
            sieve[i*i:n+1:i] = b"\x00" * (((n - i*i) // i) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


PRIMES = primes_upto(100000)


def is_prime_u64(n):
    """Deterministic Miller-Rabin for n < 2^64."""
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_MR_BASES_64:
        if a % n == 0:
            continue
        y = pow(a, d, n)
        if y == 1 or y == n - 1:
            continue
        for _ in range(s - 1):
            y = (y*y) % n
            if y == n - 1:
                break
        else:
            return False
    return True


def pocklington_certify(n):
    """Return (F, witnesses) proving n prime via Pocklington, or None.

    Trial division by primes <= 100000 extracts a fully-factored divisor F
    of n-1. If F > sqrt(n), and for every prime q | F a witness a satisfies
    a^(n-1) == 1 (mod n) and gcd(a^((n-1)/q)-1, n) == 1, Pocklington's
    theorem proves n prime.
    """
    if n < 2:
        return None
    m = n - 1
    F = 1
    q_factors = []
    for q in PRIMES:
        if q * q > m:
            break
        if m % q == 0:
            while m % q == 0:
                m //= q
                F *= q
            q_factors.append(q)
    if F * F <= n:
        return None
    witnesses = {}
    for q in q_factors:
        e = (n - 1) // q
        for a in range(2, 1000):
            if pow(a, n - 1, n) == 1 and math.gcd(pow(a, e, n) - 1, n) == 1:
                witnesses[q] = a
                break
        else:
            return None
    return F, witnesses


def find_first_certified_pair():
    for k in range(0, 2000):
        x = 14 + 21 * k
        Pv, Tv, Rv, Yv = P(x), T(x), R_poly(x), Y(x)
        if Pv % 21 or Tv % 7 or Rv % 343 or Yv % 21:
            continue
        p, t, r, y = Pv // 21, Tv // 7, Rv // 343, Yv // 21
        if not (is_prime_u64(r) and p > 1 and r > 1):
            continue
        cert = pocklington_certify(p)
        if cert is None:
            continue
        if 4 * p != t * t + 3 * y * y:
            continue
        F, witnesses = cert
        return {
            "k": k, "x": x, "p": p, "t": t, "r": r, "y": y,
            "P": Pv, "T": Tv, "R": Rv, "Y": Yv,
            "pocklington_F": F,
            "pocklington_witnesses": {str(q): a for q, a in witnesses.items()},
            "pocklington_F_gt_sqrt_p": F * F > p,
        }
    return None


def main():
    # Confirm the two cleared-denominator identities on a deterministic grid.
    grid_ok = True
    for x in range(-25, 26):
        if 28 * P(x) - 3 * T(x)**2 != Y(x)**2:
            grid_ok = False
        if P(x) + 21 - 3 * T(x) != (x*x + 5*x + 7) * R_poly(x):
            grid_ok = False
    pair = find_first_certified_pair()
    if pair is None:
        result = {"ok": False, "grid_identity_ok": grid_ok, "found_pair": False}
    else:
        p, r, t, y, x = pair["p"], pair["r"], pair["t"], pair["y"], pair["x"]
        cert = pocklington_certify(p)
        pocklington_ok = (
            cert is not None
            and cert[0] * cert[0] > p
            and all(
                pow(a, p - 1, p) == 1
                and math.gcd(pow(a, (p - 1) // q, p) - 1, p) == 1
                for q, a in cert[1].items()
            )
        )
        cofactor, rem = divmod(p + 1 - t, r)
        result = {
            "ok": bool(grid_ok and is_prime_u64(r) and pocklington_ok
                       and 4 * p == t * t + 3 * y * y
                       and x % 21 == 14 and rem == 0),
            "grid_identity_ok": grid_ok,
            "found_pair": True,
            "x": x,
            "x_mod_21": x % 21,
            "p": p,
            "t": t,
            "r": r,
            "y": y,
            "p_bits": p.bit_length(),
            "r_bits": r.bit_length(),
            "p_cornacchia_identity": 4 * p == t * t + 3 * y * y,
            "r_is_prime_u64_deterministic": is_prime_u64(r),
            "p_is_prime_pocklington": pocklington_ok,
            "pocklington_F": cert[0] if cert else None,
            "pocklington_F_squared_gt_p": bool(cert and cert[0] * cert[0] > p),
            "pocklington_witnesses": ({str(q): a for q, a in cert[1].items()}
                                       if cert else {}),
            "hasse_bound_abs_t_le_2sqrt_p": abs(t) <= 2 * math.isqrt(p),
            "p_plus_1_minus_t_divisible_by_r": rem == 0,
            "g1_cofactor": cofactor,
        }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
