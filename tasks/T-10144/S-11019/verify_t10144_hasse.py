#!/usr/bin/env python3
"""
T-10144 verification: Hasse invariant congruence A_p(a,b) = p+1-#E(F_p) (mod p).

For every prime p in [5, 500]:
  1. Count #E(F_p) for short Weierstrass curves y^2 = x^3 + a*x + b by direct
     point counting  #E = p + 1 + sum_{x in F_p} chi(f(x))  with chi the
     quadratic character (Euler criterion chi(u) = u^((p-1)/2) mod p).
  2. Compute the Hasse invariant A_p(a,b) = [x^(p-1)] (x^3+ax+b)^((p-1)/2) mod p
     via the exact trinomial closed form
         A_p = sum_i m!/(i! j! k!) * a^j * b^k,
     where m = (p-1)/2 and the sum runs over i with 3i + j = p-1, i + j + k = m,
     i.e. j = p-1-3i, k = 2i-m, i in [ceil(m/2), floor((p-1)/3)].
     Cross-check the closed form against direct polynomial exponentiation on
     small primes.
  3. Verify A_p == t (mod p) with t = p + 1 - #E on every sampled curve.
  4. Verify A_p != 0 (mod p) on 100% of prime-order curves found.
  5. Verify the two-sided supersingularity criterion computationally:
     A_p == 0 (mod p)  iff  #E = p + 1  on every sampled curve.
  6. Supersingular controls: y^2 = x^3 + x (p = 3 mod 4) and y^2 = x^3 + 1
     (p = 2 mod 3) must have #E = p + 1 and A_p = 0.

Exhaustive enumeration of all non-singular curves for p <= 61 (hence 100% of
prime-order curves for those primes), deterministic random sampling of 25
curves per prime for 61 < p <= 500. Pure stdlib, fixed seed, deterministic,
runs in a few seconds. The last stdout line is a JSON summary.
"""
import json
import random
from math import isqrt

SEED = 20261229
P_MAX = 500
EXHAUSTIVE_MAX = 61
SAMPLE_PER_PRIME = 25
DP_CHECK_PRIMES_MAX = 31
DP_CHECK_CURVES = 3


def primes_in(lo, hi):
    out = []
    for n in range(max(lo, 2), hi + 1):
        if is_prime(n):
            out.append(n)
    return out


def is_prime(n):
    if n < 2:
        return False
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def count_points(a, b, p):
    """#E(F_p) for y^2 = x^3 + a*x + b over F_p by direct point counting."""
    m = (p - 1) // 2
    s = 0
    for x in range(p):
        fx = (x * x % p * x + a * x + b) % p
        if fx:
            # Euler criterion: chi(fx) = +1 if fx is a QR, -1 otherwise.
            s += 1 if pow(fx, m, p) == 1 else -1
        # fx == 0 contributes chi = 0 (one point with y = 0)
    return p + 1 + s


def hasse_closed(a, b, p):
    """A_p(a,b) = [x^(p-1)] (x^3+ax+b)^((p-1)/2) mod p, exact trinomial form."""
    m = (p - 1) // 2
    fact = [1] * (m + 1)
    for i in range(1, m + 1):
        fact[i] = fact[i - 1] * i % p
    inv = [1] * (m + 1)
    inv[m] = pow(fact[m], p - 2, p)
    for i in range(m, 0, -1):
        inv[i - 1] = inv[i] * i % p
    pa = [1] * (m + 1)
    pb = [1] * (m + 1)
    for i in range(1, m + 1):
        pa[i] = pa[i - 1] * a % p
        pb[i] = pb[i - 1] * b % p
    lo_i = (m + 1) // 2      # k = 2i - m >= 0
    hi_i = (p - 1) // 3      # j = p - 1 - 3i >= 0
    A = 0
    for i in range(lo_i, hi_i + 1):
        j = p - 1 - 3 * i
        k = 2 * i - m
        term = fact[m] * inv[i] % p * inv[j] % p * inv[k] % p
        A = (A + term * pa[j] % p * pb[k]) % p
    return A


def poly_mul(u, v, p):
    """Multiply coefficient lists mod p, truncated to degrees < p."""
    length = min(len(u) + len(v) - 1, p)
    out = [0] * length
    for i, ui in enumerate(u):
        if ui:
            for j, vj in enumerate(v):
                d = i + j
                if d >= length:
                    break
                out[d] = (out[d] + ui * vj) % p
    return out


def hasse_dp(a, b, p):
    """Direct polynomial exponentiation: (b + a x + x^3)^m truncated at x^p."""
    m = (p - 1) // 2
    result = [1]
    base = [b % p, a % p, 0, 1]
    e = m
    while e:
        if e & 1:
            result = poly_mul(result, base, p)
        e >>= 1
        if e:
            base = poly_mul(base, base, p)
    return result[p - 1] if len(result) >= p else 0


def nonsingular(a, b, p):
    return (4 * a * a % p * a + 27 * b * b) % p != 0


def main():
    rng = random.Random(SEED)
    primes = primes_in(5, P_MAX)

    total_curves = 0
    congruence_violations = []
    iff_violations = []
    prime_order_total = 0
    prime_order_nonzero = 0
    prime_order_samples = []
    dp_checks = 0
    dp_mismatches = []
    controls_verified = 0
    control_failures = []

    for p in primes:
        if p <= EXHAUSTIVE_MAX:
            curves = [(a, b) for a in range(p) for b in range(p)
                      if nonsingular(a, b, p)]
        else:
            curves = []
            while len(curves) < SAMPLE_PER_PRIME:
                a = rng.randrange(p)
                b = rng.randrange(p)
                if nonsingular(a, b, p):
                    curves.append((a, b))

        for a, b in curves:
            n = count_points(a, b, p)
            t = p + 1 - n
            A = hasse_closed(a, b, p)
            total_curves += 1
            if A != t % p:
                congruence_violations.append(
                    {"p": p, "a": a, "b": b, "A": A, "t_mod_p": t % p})
            # Two-sided supersingularity criterion: A_p == 0 iff #E == p+1.
            if (A == 0) != (n == p + 1):
                iff_violations.append(
                    {"p": p, "a": a, "b": b, "A": A, "N": n})
            if is_prime(n):
                prime_order_total += 1
                if A != 0:
                    prime_order_nonzero += 1
                if len(prime_order_samples) < 8 and rng.random() < 0.02:
                    prime_order_samples.append(
                        {"p": p, "a": a, "b": b, "N": n, "t": t,
                         "A": A, "A_equals_t_mod_p": A == t % p})

        # Cross-check the closed form against direct polynomial exponentiation.
        if p <= DP_CHECK_PRIMES_MAX:
            candidates = [(a, b) for a in range(p) for b in range(p)
                          if nonsingular(a, b, p)]
            for a, b in rng.sample(candidates, min(DP_CHECK_CURVES,
                                                   len(candidates))):
                dp_checks += 1
                if hasse_dp(a, b, p) != hasse_closed(a, b, p):
                    dp_mismatches.append({"p": p, "a": a, "b": b})

        # Supersingular controls: t = 0 and A_p = 0 forced by structure.
        if p % 4 == 3:
            n = count_points(1, 0, p)
            A = hasse_closed(1, 0, p)
            if n == p + 1 and A == 0:
                controls_verified += 1
            else:
                control_failures.append(
                    {"curve": "y^2=x^3+x", "p": p, "N": n, "A": A})
        if p % 3 == 2:
            n = count_points(0, 1, p)
            A = hasse_closed(0, 1, p)
            if n == p + 1 and A == 0:
                controls_verified += 1
            else:
                control_failures.append(
                    {"curve": "y^2=x^3+1", "p": p, "N": n, "A": A})

    result = {
        "ok": (not congruence_violations and not iff_violations
               and not dp_mismatches and not control_failures
               and prime_order_total > 0
               and prime_order_nonzero == prime_order_total),
        "primes_tested": len(primes),
        "prime_range": [5, P_MAX],
        "exhaustive_primes": sum(1 for p in primes if p <= EXHAUSTIVE_MAX),
        "curves_total": total_curves,
        "congruence_violations": len(congruence_violations),
        "iff_violations": len(iff_violations),
        "prime_order_curves": prime_order_total,
        "prime_order_nonzero_hasse": prime_order_nonzero,
        "prime_order_violations": prime_order_total - prime_order_nonzero,
        "dp_crosschecks": dp_checks,
        "dp_mismatches": len(dp_mismatches),
        "supersingular_controls_verified": controls_verified,
        "control_failures": len(control_failures),
        "violation_examples": congruence_violations[:5],
        "prime_order_samples": prime_order_samples,
    }
    print(json.dumps(result))


if __name__ == "__main__":
    main()
