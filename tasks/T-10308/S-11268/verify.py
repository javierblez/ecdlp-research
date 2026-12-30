#!/usr/bin/env python3
"""Independent certificate for T-10308.

Verifies, on the concrete instance p = 2^24 - 3 (k = 24, c = 3) with
b = 3785642 and r = 16770451, and on at least 100 pseudo-Mersenne primes
p = 2^k - c:

  (1) H1 mod-p congruence (Int.ModEq over Z): for all integer limbs L, H,
      (L + H*2^k) - (L + c*H) = H*p and hence
      (L + H*2^k) % p == (L + c*H) % p.
  (2) G6 canonical-representative wraparound: for prime p == 1 (mod 3), a
      primitive cube root beta, and x != 0 (mod p), the canonical reps
      x0 = x % p, x1 = (beta*x) % p, x2 = (beta^2*x) % p satisfy
      x0 + x1 + x2 == p or 2*p.

The script also checks the concrete j = 0 curve E: y^2 = x^3 + b over F_p
has a point P of prime order r and recovers a random discrete log with BSGS.
Pure standard library; prints a compact JSON object as its final line.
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
    """Deterministic Miller-Rabin for n < 2^64."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small:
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


def primitive_cube_root(p):
    """Return beta != 1 with beta^2 + beta + 1 == 0 (mod p), or None."""
    if p % 3 != 1:
        return None
    m = (p - 1) // 3
    # Try small bases first; for p == 1 mod 3 a non-cube has order 3.
    for a in list(range(2, 1000)) + [1009, 2011, 3001, 4001, 5003, 6007, 7001, 8009, 9001]:
        if a >= p:
            continue
        b = pow(a, m, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    # Fallback: scan.
    for a in range(1000, min(p, 100000)):
        b = pow(a, m, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    raise RuntimeError("no primitive cube root found")


def pseudo_mersenne_primes(want=120, max_k=64, max_c=5000, concrete=None):
    """Collect pseudo-Mersenne primes p = 2^k - c == 1 (mod 3).

    If ``concrete = (k, c, p)`` is given, that instance is included first so
    that the census covers the task's stated p = 2^24 - 3 instance.
    """
    found = []
    seen = set()
    if concrete is not None:
        k0, c0, p0 = concrete
        if p0 % 3 == 1 and is_prime(p0):
            found.append((k0, c0, p0))
            seen.add(p0)
    for k in range(16, max_k + 1):
        # Prefer small c so that p stays close to 2^k.
        for c in range(1, max_c + 1):
            p = (1 << k) - c
            if p <= 3 or p in seen or p % 3 != 1:
                continue
            if is_prime(p):
                found.append((k, c, p))
                seen.add(p)
                if len(found) >= want:
                    return found
        if k > 24 and len(found) >= want:
            break
    return found


def verify_limb_fold(k, c, p, trials=300):
    """Check (L + H*2^k) == (L + c*H) (mod p) and the exact difference."""
    two_k = 1 << k
    ok = True
    cases = 0
    # Exhaustive small range, including negative limbs.
    for L in range(-50, 50):
        for H in range(-50, 50):
            cases += 1
            if (L + H * two_k) - (L + c * H) != H * p:
                ok = False
            if (L + H * two_k) % p != (L + c * H) % p:
                ok = False
    # Random larger limbs, including negative values.
    rng = random.Random(1000 * k + c)
    for _ in range(trials):
        L = rng.randrange(-10 ** p.bit_length(), 10 ** p.bit_length())
        H = rng.randrange(-10 ** p.bit_length(), 10 ** p.bit_length())
        cases += 1
        if (L + H * two_k) - (L + c * H) != H * p:
            ok = False
        if (L + H * two_k) % p != (L + c * H) % p:
            ok = False
    return ok and cases > 0, cases


def verify_g6(p, beta, exhaustive=3000, trials=3000):
    """Check canonical orbit sums lie in {p, 2p} for all small x and random x."""
    beta2 = (beta * beta) % p
    ok = True
    cases = 0
    limit = min(p - 1, exhaustive)
    for x in range(1, limit + 1):
        x0 = x % p
        x1 = (beta * x) % p
        x2 = (beta2 * x) % p
        s = x0 + x1 + x2
        cases += 1
        if s != p and s != 2 * p:
            ok = False
    rng = random.Random(7777 + p)
    for _ in range(trials):
        x = rng.randrange(1, p)
        x0 = x % p
        x1 = (beta * x) % p
        x2 = (beta2 * x) % p
        s = x0 + x1 + x2
        cases += 1
        if s != p and s != 2 * p:
            ok = False
    return ok and cases > 0, cases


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
    """Find an F_p-rational point on y^2 = x^3 + b."""
    for x in range(1, 200000):
        y = sqrt_mod((x * x * x + b) % p, p)
        if y is not None:
            return (x, y)
    return None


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
        m = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, p) % p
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
    """Baby-step giant-step discrete log modulo prime r."""
    m = int(r ** 0.5) + 1
    table = {}
    R = None
    for j in range(m):
        table[R] = j
        R = add(R, P, p, b)
    factor = mul(m, P, p, b)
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
    random.seed(10308)
    print("T-10308 independent certificate: H1 Int.ModEq and G6 canonical wraparound")
    print("=" * 72)

    # ---- Concrete instance from the task ----
    p_concrete = (1 << 24) - 3
    k_concrete, c_concrete = 24, 3
    b_concrete, r_concrete = 3785642, 16770451
    print(f"concrete p={p_concrete} (2^{k_concrete}-{c_concrete}), b={b_concrete}, r={r_concrete}")
    check("concrete p prime and p == 2^24-3", is_prime(p_concrete) and p_concrete == (1 << 24) - 3)
    check("concrete r prime", is_prime(r_concrete))
    check("concrete p == 1 (mod 3)", p_concrete % 3 == 1)
    beta_concrete = primitive_cube_root(p_concrete)
    check("concrete primitive cube root beta != 1", beta_concrete is not None and beta_concrete % p_concrete != 1)
    ok, cases = verify_limb_fold(k_concrete, c_concrete, p_concrete, trials=1000)
    check("concrete H1 Int.ModEq (incl. negative limbs)", ok, f"cases={cases}")
    ok, cases = verify_g6(p_concrete, beta_concrete, exhaustive=5000, trials=5000)
    check("concrete G6 canonical wraparound", ok, f"cases={cases}")

    # Concrete j = 0 curve sanity: a point of prime order r and a BSGS recovery.
    P = find_point(p_concrete, b_concrete)
    ec_ok = P is not None and (P[1] * P[1] - (P[0] ** 3 + b_concrete)) % p_concrete == 0
    if ec_ok:
        ec_ok = mul(r_concrete, P, p_concrete, b_concrete) is None
    check("concrete j=0 curve has a point P of prime order r", ec_ok,
          f"P={P}" if P else "no point found")
    if ec_ok:
        rng = random.Random(24)
        n = rng.randrange(2, r_concrete - 1)
        Q = mul(n, P, p_concrete, b_concrete)
        recovered = bsgs(P, Q, r_concrete, p_concrete, b_concrete)
        check("concrete BSGS recovers random n", recovered == n, f"n={n}, recovered={recovered}")

    # ---- At least 100 pseudo-Mersenne primes, all == 1 (mod 3) ----
    primes = pseudo_mersenne_primes(120, concrete=(k_concrete, c_concrete, p_concrete))
    check("at least 100 pseudo-Mersenne primes p == 1 (mod 3)", len(primes) >= 100,
          f"count={len(primes)}")
    limb_ok = True
    g6_ok = True
    limb_cases = 0
    g6_cases = 0
    limb_failures = []
    g6_failures = []
    for k, c, p in primes:
        ok, cases = verify_limb_fold(k, c, p, trials=100)
        limb_cases += cases
        if not ok:
            limb_ok = False
            limb_failures.append((k, c, p))
        beta = primitive_cube_root(p)
        ok, cases = verify_g6(p, beta, exhaustive=1000, trials=1000)
        g6_cases += cases
        if not ok:
            g6_ok = False
            g6_failures.append((k, c, p))
    check("H1 congruence on all 120 pseudo-Mersenne primes", limb_ok,
          f"cases={limb_cases}, failures={limb_failures[:3]}")
    check("G6 wraparound on all 120 pseudo-Mersenne primes", g6_ok,
          f"cases={g6_cases}, failures={g6_failures[:3]}")

    # Concrete instance must be among the census.
    check("concrete instance included in census",
          any(p == p_concrete for _k, _c, p in primes))

    print("=" * 72)
    if FAIL:
        print(f"RESULT: FAIL ({len(FAIL)} checks failed: {FAIL})")
        print('{"ok": false}')
        sys.exit(1)
    print(f"RESULT: PASS (concrete curve/DLP plus {len(primes)} pseudo-Mersenne primes; "
          f"{limb_cases + g6_cases} modular cases)")
    print('{"ok": true}')


if __name__ == "__main__":
    main()
