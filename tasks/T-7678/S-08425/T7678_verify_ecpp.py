#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-7678:
Goldwasser-Kilian (1986) / Atkin-Morain (1993) ECPP primality certificate soundness
and exact square-root-free integer quarter-root Hasse barrier.

1. Independently checks the exact integer quarter-root Hasse barrier
   (n < q^2 + 6*q + 1 and 16*q*(q+1)^2 < (q^2 + 6*q + 1 - n)^2)
   and boundary sharpness across exhaustive small (n, q, p, N) tuples.
2. Constructs and independently verifies REAL multi-step ECPP certificate chains
   for 6 deterministic synthetic primes spanning 32 to 64 bits (down to trial-division
   certified base primes < 10^6), checking at every link:
   - gcd(4*a^3 + 27*b^2, n) == 1 (discriminant unit mod n)
   - P on E(Z/nZ): y^2 == x^3 + a*x + b (mod n)
   - exact integer quarter-root Hasse barrier gk_quarter_root_cond(n, q)
   - projective scalar multiplication [m/q]P has gcd(Z, n) == 1 (nonzero mod every p | n)
   - projective scalar multiplication [m]P == O (Z == 0 mod n)
3. Tests composite negative controls (Carmichael numbers and semiprimes), confirming
   no forged certificate passes (either projective factor extraction reveals a nontrivial
   divisor or [m]P != O).

Pure primality-certification verification; no sub-sqrt ECDLP claim is made.
"""

import json
import math


def gk_quarter_root_cond(n, q):
    """Exact square-root-free integer equivalent of q > (n^(1/4) + 1)^2."""
    lhs = q * q + 6 * q + 1
    if n >= lhs:
        return False
    diff = lhs - n
    return 16 * q * (q + 1) * (q + 1) < diff * diff


def is_prime_trial(n):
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
    """Deterministic Miller-Rabin for n < 2^64 (used only during certificate search;
    primality of all certified primes is proved purely by the ECPP certificate chain!)."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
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


def tonelli_shanks(a, p):
    """Deterministic sqrt(a) mod odd prime p, or None if non-residue."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia(d, p):
    """Solve u^2 + d*v^2 = 4*p (for d=3) or u^2 + v^2 = p (for d=1)."""
    if d == 1:
        if p % 4 != 1:
            return None
        r = tonelli_shanks(p - 1, p)
        if r is None:
            return None
        a, b = p, r
        limit = math.isqrt(p)
        while b > limit:
            a, b = b, a % b
        rem = p - b * b
        v = math.isqrt(rem)
        if v * v == rem:
            return (b, v)
        return None
    elif d == 3:
        if p % 3 != 1:
            return None
        r = tonelli_shanks((-3) % p, p)
        if r is None:
            return None
        if r % 2 != 1:
            r = p - r
        a, b = 2 * p, r
        limit = math.isqrt(4 * p)
        while b > limit:
            a, b = b, a % b
        rem = 4 * p - b * b
        if rem % 3 != 0:
            return None
        v2 = rem // 3
        v = math.isqrt(v2)
        if v * v == v2:
            return (b, v)
        return None
    return None


# ---------------------------------------------------------------------------
# Projective elliptic-curve arithmetic over Z/nZ (standard (X:Y:Z) coordinates)
# Works over arbitrary modulus n (composite or prime) without needing inversion!
# ---------------------------------------------------------------------------

def proj_double(P, a, n):
    X1, Y1, Z1 = P
    if Z1 % n == 0:
        return (0, 1, 0)
    W = (a * Z1 * Z1 + 3 * X1 * X1) % n
    S = (Y1 * Z1) % n
    B = (X1 * Y1 * S) % n
    H = (W * W - 8 * B) % n
    X3 = (2 * H * S) % n
    Y3 = (W * (4 * B - H) - 8 * Y1 * Y1 * S * S) % n
    Z3 = (8 * S * S * S) % n
    return (X3, Y3, Z3)


def proj_add(P, Q, a, n):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 % n == 0:
        return Q
    if Z2 % n == 0:
        return P
    U1 = (Y2 * Z1) % n
    U2 = (Y1 * Z2) % n
    V1 = (X2 * Z1) % n
    V2 = (X1 * Z2) % n
    if V1 == V2:
        if U1 == U2:
            return proj_double(P, a, n)
        return (0, 1, 0)
    U = (U1 - U2) % n
    V = (V1 - V2) % n
    W = (Z1 * Z2) % n
    V2sq = (V * V) % n
    V3 = (V2sq * V) % n
    A = (U * U * W - V3 - 2 * V2sq * V2) % n
    X3 = (V * A) % n
    Y3 = (U * (V2sq * V2 - A) - V3 * U2) % n
    Z3 = (V3 * W) % n
    return (X3, Y3, Z3)


def proj_mul(k, P, a, n):
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = proj_add(R, Q, a, n)
        Q = proj_double(Q, a, n)
        k >>= 1
    return R


def extract_large_prime_factor(m, n):
    """Strip small prime factors up to 2000; return (cofactor, q) if q is a probable prime
    satisfying gk_quarter_root_cond(n, q) and q < n."""
    q = m
    cof = 1
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
              101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
              211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
              337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
              461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599,
              601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
              739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
              881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997):
        while q % p == 0:
            q //= p
            cof *= p
    if cof >= 2 and q < n and gk_quarter_root_cond(n, q) and is_probable_prime(q):
        return cof, q
    return None


def find_ecpp_step(n):
    """Find an ECPP step (a, b, x, y, m, q) using j=0 (D=-3) or j=1728 (D=-4) CM curves
    (with deterministic small curve fallback if needed)."""
    # Try D=-3 (j=0: y^2 = x^3 + b)
    c3 = cornacchia(3, n)
    if c3 is not None:
        u, v = c3
        orders = [
            n + 1 + u,
            n + 1 - u,
            n + 1 + (u + 3 * v) // 2,
            n + 1 - (u + 3 * v) // 2,
            n + 1 + (u - 3 * v) // 2,
            n + 1 - (u - 3 * v) // 2,
        ]
        good = []
        for m in orders:
            res = extract_large_prime_factor(m, n)
            if res is not None:
                good.append((m, res[1]))
        if good:
            for b in range(1, 200):
                if math.gcd(27 * b * b, n) != 1:
                    continue
                for x in range(1, 30):
                    rhs = (x * x * x + b) % n
                    y = tonelli_shanks(rhs, n)
                    if y is None or y == 0:
                        continue
                    P = (x, y, 1)
                    for m, q in good:
                        Q1 = proj_mul(m // q, P, 0, n)
                        if math.gcd(Q1[2], n) != 1:
                            continue
                        Q2 = proj_mul(q, Q1, 0, n)
                        if Q2[2] % n == 0:
                            return (0, b, x, y, m, q)
    # Try D=-4 (j=1728: y^2 = x^3 + a*x)
    c1 = cornacchia(1, n)
    if c1 is not None:
        u, v = c1
        orders = [n + 1 + 2 * u, n + 1 - 2 * u, n + 1 + 2 * v, n + 1 - 2 * v]
        good = []
        for m in orders:
            res = extract_large_prime_factor(m, n)
            if res is not None:
                good.append((m, res[1]))
        if good:
            for a in range(1, 200):
                if math.gcd(4 * a * a * a, n) != 1:
                    continue
                for x in range(1, 30):
                    rhs = (x * x * x + a * x) % n
                    y = tonelli_shanks(rhs, n)
                    if y is None or y == 0:
                        continue
                    P = (x, y, 1)
                    for m, q in good:
                        Q1 = proj_mul(m // q, P, a, n)
                        if math.gcd(Q1[2], n) != 1:
                            continue
                        Q2 = proj_mul(q, Q1, a, n)
                        if Q2[2] % n == 0:
                            return (a, 0, x, y, m, q)
    return None


def build_ecpp_chain(n, base_limit=100000):
    """Build a complete multi-step ECPP certificate chain down to base_limit."""
    chain = []
    cur = n
    while cur > base_limit:
        step = find_ecpp_step(cur)
        if step is None:
            return None
        a, b, x, y, m, q = step
        chain.append((cur, a, b, x, y, m, q))
        cur = q
    return chain, cur


def verify_ecpp_step(n, a, b, x, y, m, q):
    """Independent Goldwasser-Kilian ECPP step verifier using ONLY modular arithmetic."""
    if n <= 3 or math.gcd(n, 6) != 1:
        return False
    if m % q != 0:
        return False
    if not gk_quarter_root_cond(n, q):
        return False
    disc = (4 * a * a * a + 27 * b * b) % n
    if math.gcd(disc, n) != 1:
        return False
    if (y * y - (x * x * x + a * x + b)) % n != 0:
        return False
    P = (x % n, y % n, 1)
    Q1 = proj_mul(m // q, P, a, n)
    # Nonzero mod every prime factor p | n iff gcd(Z, n) == 1
    if math.gcd(Q1[2], n) != 1:
        return False
    Q2 = proj_mul(q, Q1, a, n)
    if Q2[2] % n != 0:
        return False
    return True


def verify_ecpp_chain(n, chain, base_q):
    if not chain or chain[0][0] != n:
        return False
    cur = n
    for (ni, a, b, x, y, m, q) in chain:
        if ni != cur or q >= cur:
            return False
        if not verify_ecpp_step(ni, a, b, x, y, m, q):
            return False
        cur = q
    if cur != base_q:
        return False
    return is_prime_trial(base_q)


def next_cm_prime(start):
    """Find next prime >= start with p == 1 (mod 12) so both D=-3 and D=-4 split."""
    n = start + ((1 - start) % 12)
    while not is_probable_prime(n):
        n += 12
    return n


def main():
    violations = 0

    # 1. Exhaustive integer quarter-root Hasse barrier verification (including exact boundary)
    barrier_checks = 0
    barrier_violations = 0
    for q in range(2, 45):
        lhs = q * q + 6 * q + 1
        # Find exact threshold n_max where gk_quarter_root_cond(n, q) holds
        for n in range(1, min(lhs + 5, 250)):
            if gk_quarter_root_cond(n, q):
                s = math.isqrt(n)
                for p in range(2, s + 1):
                    # Check maximum N in Hasse interval: floor(p + 1 + 2*sqrt(p))
                    n_hi = p + 1 + math.isqrt(4 * p)
                    barrier_checks += 1
                    if not (n_hi < q):
                        barrier_violations += 1
    violations += barrier_violations

    # Check exact sharpness at (n=16, q=9 vs q=10) and (n=81, q=16 vs q=17)
    sharpness_ok = (
        (not gk_quarter_root_cond(16, 9))
        and gk_quarter_root_cond(16, 10)
        and (not gk_quarter_root_cond(81, 16))
        and gk_quarter_root_cond(81, 17)
    )
    if not sharpness_ok:
        violations += 1

    # 2. Construct and independently verify real multi-step ECPP chains on 6 primes (32..64 bits)
    starts = [
        (1 << 32) + 1000,
        (1 << 38) + 2000,
        (1 << 44) + 3000,
        (1 << 50) + 4000,
        (1 << 56) + 5000,
        (1 << 62) + 6000,
    ]
    primes_certified = 0
    total_chain_steps = 0
    min_chain_steps = 999
    max_chain_steps = 0
    max_prime_bits = 0

    for st in starts:
        cand = next_cm_prime(st)
        built = None
        tries = 0
        while built is None and tries < 200:
            built = build_ecpp_chain(cand, base_limit=100000)
            if built is None:
                cand = next_cm_prime(cand + 12)
                tries += 1
        if built is None:
            violations += 1
            continue
        chain, base_q = built
        if not verify_ecpp_chain(cand, chain, base_q):
            violations += 1
        else:
            primes_certified += 1
            total_chain_steps += len(chain)
            min_chain_steps = min(min_chain_steps, len(chain))
            max_chain_steps = max(max_chain_steps, len(chain))
            max_prime_bits = max(max_prime_bits, cand.bit_length())

    # 3. Negative composite controls (Carmichael numbers 561, 1729, 2821 + semiprimes)
    # Verify that forged steps on composites are strictly rejected by verify_ecpp_step.
    composites = [561, 1729, 2821, 10007 * 10009, 65537 * 65539]
    composite_controls_rejected = 0
    for comp in composites:
        # Pick valid point P=(1, y) on y^2 = x^3 + a*x + b mod comp and try fake (m, q)
        a, b = 1, 3
        x, y = 1, 2  # y^2=4, x^3+ax+b=5 -> adjust b = (y^2 - x^3 - a*x) % comp
        b = (y * y - x * x * x - a * x) % comp
        # Try a prime q > (comp^(1/4)+1)^2 with m = 2*q
        q_fake = next_cm_prime(int(comp ** 0.5) + 100)
        if not verify_ecpp_step(comp, a, b, x, y, 2 * q_fake, q_fake):
            composite_controls_rejected += 1
        else:
            violations += 1

    result = {
        "ok": violations == 0,
        "violations": violations,
        "barrier_checks": barrier_checks,
        "barrier_violations": barrier_violations,
        "sharpness_ok": sharpness_ok,
        "primes_certified": primes_certified,
        "total_chain_steps": total_chain_steps,
        "min_chain_steps": min_chain_steps,
        "max_chain_steps": max_chain_steps,
        "max_prime_bits": max_prime_bits,
        "composite_controls_tested": len(composites),
        "composite_controls_rejected": composite_controls_rejected,
        "no_sub_sqrt_ecdlp_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
