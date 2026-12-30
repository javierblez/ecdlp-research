#!/usr/bin/env python3
"""T-10247 independent Python certificate (pure standard library).

Verifies the three algebraic identities formalized in reductions/R1003.lean
on pseudo-Mersenne primes p = 2^k - c:

  H1  limb-fold exactness: (L + H*2^k) - (L + c*H) = H*p
  H2  cubic carry-coupling: (a+b)^3 = a^3 + 3a^2b + 3ab^2 + b^3
      and 3a^2b + 3ab^2 = 3ab(a+b)
  H3  G6 orbit sum-cancellation: for beta^2 + beta + 1 == 0 (mod p),
      x + beta*x + beta^2*x == 0 (mod p); canonical representatives
      x0,x1,x2 of {x, beta*x, beta^2*x} in {1,...,p-1} sum to p or 2p.

The script prints diagnostics and a final line {"ok": true}.
"""
import json
import random
import sys

FAIL = []


def check(name, ok, detail=""):
    if not ok:
        FAIL.append(name)
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {detail}")


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pseudo_primes(limit_k=26, max_c=200, want=14):
    """Pseudo-Mersenne primes p = 2^k - c == 1 mod 3, scanning large k first."""
    out = []
    for k in range(limit_k, 2, -1):
        for c in range(1, max_c + 1):
            p = (1 << k) - c
            if p < 7 or p % 3 != 1:
                continue
            if is_prime(p):
                out.append((k, c, p))
                if len(out) >= want:
                    return out
    return out


def cube_root_of_unity(p):
    """Return beta != 1 with beta^3 == 1 (mod p), for p == 1 mod 3."""
    for _ in range(200):
        a = random.randrange(2, p - 1)
        b = pow(a, (p - 1) // 3, p)
        if b != 1 and (b * b % p + b + 1) % p == 0:
            return b
    raise RuntimeError("no cube root of unity found")


def canonical_orbit_sum(p, beta, x):
    vals = [(x * pow(beta, i, p)) % p for i in range(3)]
    reps = [v if v != 0 else p for v in vals]
    return reps, sum(reps)


def sqrt_mod(a, p):
    """Tonelli-Shanks square root modulo an odd prime p."""
    a %= p
    if a == 0:
        return 0
    if p == 2:
        return a
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def find_point(p, b):
    """Find an F_p-rational point on y^2 = x^3 + b by Tonelli-Shanks."""
    for x in range(1, 200000):
        rhs = (x * x * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            return (x, y)
    return None


def inv(a, m):
    return pow(a % m, m - 2, m)


def add(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(n, P, p, b):
    R = None
    while n:
        if n & 1:
            R = add(R, P, p, b)
        P = add(P, P, p, b)
        n >>= 1
    return R


def bsgs(P, Q, r, p, b):
    """Baby-step giant-step discrete log modulo prime r (r <= 2^32)."""
    m = int(r ** 0.5) + 1
    table = {}
    R = None
    for j in range(m):
        table[R] = j
        R = add(R, P, p, b)
    factor = mul(m, P, p, b)  # [m]P
    neg_factor = None
    if factor is not None:
        neg_factor = (factor[0], (-factor[1]) % p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            n = table[gamma] + i * m
            if n < r and mul(n, P, p, b) == Q:
                return n
        gamma = add(gamma, neg_factor, p, b) if neg_factor is not None else None
    return None


def main():
    random.seed(10247)
    print("T-10247 independent certificate: limb-fold, cubic carry, G6 orbit")
    print("=" * 72)

    # ---- H1: limb-fold exactness, exact integer identity and modular congruence
    h1_ok = True
    h1_cases = 0
    small_ps = pseudo_primes(limit_k=12, max_c=64, want=8)
    for L in range(0, 60):
        for H in range(0, 60):
            for (k, c, p) in small_ps:
                N = L + H * (1 << k)
                if N - (L + c * H) != H * p:
                    h1_ok = False
                if N % p != (L + c * H) % p:
                    h1_ok = False
                h1_cases += 1
    for _ in range(3000):
        k = random.randint(3, 60)
        c = random.randint(1, 1000)
        p = (1 << k) - c
        if not is_prime(p) or p % 3 != 1:
            continue
        L = random.getrandbits(random.randint(1, 200))
        H = random.getrandbits(random.randint(1, 200))
        N = L + H * (1 << k)
        if N - (L + c * H) != H * p or N % p != (L + c * H) % p:
            h1_ok = False
        h1_cases += 1
    check("H1_limb_fold exact + mod-p", h1_ok and h1_cases > 0,
          f"cases={h1_cases}")

    # ---- H2: cubic carry coupling over Z and over F_p
    h2_ok = True
    h2_cases = 0
    for a in range(0, 80):
        for b in range(0, 80):
            if (a + b) ** 3 != a ** 3 + 3 * a * a * b + 3 * a * b * b + b ** 3:
                h2_ok = False
            if 3 * a * a * b + 3 * a * b * b != 3 * a * b * (a + b):
                h2_ok = False
            h2_cases += 1
    for p, _k, _c in pseudo_primes(limit_k=22, max_c=100, want=10):
        for _ in range(500):
            a = random.randrange(p)
            b = random.randrange(p)
            if (a + b) ** 3 % p != (a ** 3 + 3 * a * a * b + 3 * a * b * b + b ** 3) % p:
                h2_ok = False
            if (3 * a * a * b + 3 * a * b * b) % p != (3 * a * b * (a + b)) % p:
                h2_ok = False
            h2_cases += 1
    check("H2_cubic_carry + cross-term coupling", h2_ok and h2_cases > 0,
          f"cases={h2_cases}")

    # ---- H3: G6 orbit sum cancellation and canonical wraparound
    h3_ok = True
    h3_cases = 0
    wraparound_ok = True
    for k, c, p in pseudo_primes(limit_k=26, max_c=200, want=14):
        beta = cube_root_of_unity(p)
        if (beta * beta + beta + 1) % p != 0 or beta == 1 % p:
            h3_ok = False
            continue
        if p <= 1000:
            xs = range(1, p)
        else:
            xs = [random.randrange(1, p) for _ in range(20000)]
        for x in xs:
            s = (x + beta * x + (beta * beta) * x) % p
            if s != 0:
                h3_ok = False
            reps, total = canonical_orbit_sum(p, beta, x)
            if total not in (p, 2 * p):
                wraparound_ok = False
            h3_cases += 1
    check("H3_g6_orbit sum == 0 (mod p)", h3_ok and h3_cases > 0,
          f"cases={h3_cases}")
    check("H3 G6 canonical representatives sum in {p, 2p}", wraparound_ok,
          "all sampled/exhaustive orbits")

    # ---- concrete ECDLP sanity check on a prime-order j=0 pseudo-Mersenne curve
    p, b, r = 16777213, 3785642, 16770451  # p=2^24-3, from the R1003 family
    ec_ok = is_prime(p) and is_prime(r) and p % 3 == 1
    P = find_point(p, b)
    ec_ok = ec_ok and P is not None and (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0
    ec_ok = ec_ok and mul(r, P, p, b) is None
    n = random.randrange(2, r)
    Q = mul(n, P, p, b)
    recovered = bsgs(P, Q, r, p, b)
    ec_ok = ec_ok and recovered == n
    check("concrete j=0 pseudo-Mersenne curve: [r]P=O, Q=[n]P, BSGS recovers n",
          ec_ok, f"p={p}, b={b}, r={r}, n<{r}")

    print("=" * 72)
    if FAIL:
        print(f"RESULT: FAIL ({len(FAIL)} checks failed: {FAIL})")
        print('{"ok": false}')
        sys.exit(1)
    print(f"RESULT: PASS ({h1_cases + h2_cases + h3_cases} algebraic cases, "
          f"{len(pseudo_primes(limit_k=26, max_c=200, want=14))} pseudo-Mersenne primes)")
    print('{"ok": true}')


if __name__ == "__main__":
    main()
