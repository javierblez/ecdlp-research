#!/usr/bin/env python3
"""Deterministic pure-stdlib certificate for ECDLP.R1005.H1 / H2.

Checks, over pseudo-Mersenne primes p = 6m + 1 and the j = 0 family
E_b : y^2 = x^3 + b:

  * the Hasse-Witt coefficient A_p = binom(3m, m) * b^m mod p equals the
    Frobenius trace t = p + 1 - #E_b(F_p) mod p, for small primes where the
    group order can be counted point by point;
  * H1: for prime p, p not dividing C and p not dividing b, p does not
    divide C * b^m;
  * H2: if b^(6m) == 1 mod p (automatic for b != 0 when p = 6m + 1 by
    Fermat), then (C * b^m)^6 == C^6 mod p;
  * the sixth-power invariance across the six sextic twists E_(omega^j b),
    where omega is a primitive sixth root of unity.

The script uses only the Python standard library, has a fixed seed, and ends
with a single JSON object on stdout.
"""

import json
import math
import random
import sys

SEED = 10313
random.seed(SEED)

SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin, exact for all n below 3.3e24."""
    if n < 2:
        return False
    for q in SMALL_PRIMES:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in SMALL_PRIMES:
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


def legendre(a: int, p: int) -> int:
    """Legendre symbol in {-1, 0, 1}."""
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def point_count(p: int, b: int) -> int:
    """#E_b(F_p) by summing the Legendre symbol over all x in F_p."""
    total = 0
    for x in range(p):
        total += 1 + legendre((x * x % p * x + b) % p, p)
    return p + 1 + total


def binom_mod(n: int, k: int, p: int) -> int:
    """C(n, k) mod p for n < p, via modular inverses (O(k))."""
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(1, k + 1):
        num = (num * (n - k + i)) % p
        den = (den * i) % p
    return (num * pow(den, p - 2, p)) % p


def C_for(k: int, p: int) -> int:
    """The binomial coefficient mod p for k <= 24; a fixed nonzero
    stand-in for larger k, since H1/H2 are statements about arbitrary C."""
    m = (p - 1) // 6
    if k <= 24:
        return binom_mod(3 * m, m, p)
    return pow(2, 3 * m, p)


def distinct_prime_factors(n: int):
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


def primitive_root(p: int) -> int:
    """A generator of F_p^* (p prime)."""
    phi = p - 1
    factors = distinct_prime_factors(phi)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    raise RuntimeError("no primitive root found")


def pseudo_primes(k: int, count: int = 2, cmax: int = 200000):
    """Pseudo-Mersenne primes p = 2^k - c with p == 1 (mod 3)."""
    base = 1 << k
    out = []
    for c in range(1, min(cmax, base - 2) + 1):
        p = base - c
        if p % 3 == 1 and is_prime(p):
            out.append(p)
            if len(out) == count:
                break
    return out


PRIMES_UP_TO_200K = [q for q in range(1000, 200000) if is_prime(q)]


def main() -> None:
    failures = []
    checks = 0

    def check(name: str, cond: bool, detail: str = "") -> None:
        nonlocal checks
        checks += 1
        if not cond:
            failures.append((name, detail))

    # ------------------------------------------------------------------
    # 1. Hasse-Witt formula A_p = binom(3m, m) b^m == t mod p, by point
    #    counting for pseudo-Mersenne primes up to 2^20.
    # ------------------------------------------------------------------
    hw_cases = 0
    for k in (16, 18, 20):
        count_p = 2 if k < 20 else 1
        count_b = 6 if k < 20 else 2
        for p in pseudo_primes(k, count=count_p):
            m = (p - 1) // 6
            C = binom_mod(3 * m, m, p)
            for b in (1, 2, 3, 5, 7, 11, 13, 17)[:count_b]:
                if b >= p:
                    continue
                A = (C * pow(b, m, p)) % p
                t = p + 1 - point_count(p, b)
                hw_cases += 1
                check(f"HasseWitt k={k} p={p} b={b}", A == t % p,
                      f"A={A} t={t}")
                if C != 0 and b % p != 0:
                    check(f"Ordinary k={k} p={p} b={b}", A != 0,
                          "Hasse-Witt invariant vanished")
    print(f"[1] Hasse-Witt formula / trace identity: {hw_cases} cases")

    # ------------------------------------------------------------------
    # 2. H1: p prime, p not divide C, p not divide b => p not divide C*b^m.
    # ------------------------------------------------------------------
    h1_cases = 0
    for k in (16, 20, 24, 28, 32):
        for p in pseudo_primes(k, count=2):
            m = (p - 1) // 6
            C = C_for(k, p)
            candidates = [C, 1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
            for c in candidates:
                if c % p == 0:
                    continue
                for b in (1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
                    if b >= p:
                        continue
                    h1_cases += 1
                    check(f"H1 k={k} p={p} C={c} b={b}",
                          (c * pow(b, m, p)) % p != 0,
                          "H1 failed")
    # arbitrary C and b, including m = 0 and large p
    for _ in range(5000):
        p = random.choice(PRIMES_UP_TO_200K)
        m = random.randrange(0, 5000)
        C = random.randrange(1, p)
        b = random.randrange(1, p)
        h1_cases += 1
        check(f"H1 random p={p} m={m} C={C} b={b}",
              (C * pow(b, m, p)) % p != 0, "H1 failed")
    print(f"[2] H1 prime-divisibility cases: {h1_cases}")

    # ------------------------------------------------------------------
    # 3. H2: b^(6m) == 1 mod p => (C*b^m)^6 == C^6 mod p.
    #    For p = 6m + 1 the hypothesis is Fermat's little theorem for b != 0.
    # ------------------------------------------------------------------
    h2_cases = 0
    for k in (16, 20, 24, 28, 32):
        for p in pseudo_primes(k, count=2):
            m = (p - 1) // 6
            C = C_for(k, p)
            for b in (1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
                if b >= p:
                    continue
                check(f"H2 Fermat p={p} b={b}", pow(b, 6 * m, p) == 1)
                h2_cases += 1
                check(f"H2 p={p} b={b}",
                      pow((C * pow(b, m, p)) % p, 6, p) == pow(C, 6, p),
                      "H2 failed")
    # arbitrary C (including zero) and b, p = 6m + 1 (Fermat hypothesis)
    PRIMES_1_MOD_6 = [q for q in PRIMES_UP_TO_200K if q % 6 == 1]
    for _ in range(5000):
        p = random.choice(PRIMES_1_MOD_6)
        m = (p - 1) // 6
        C = random.randrange(0, p)
        b = random.randrange(1, p)
        h2_cases += 1
        check(f"H2 Fermat random p={p} m={m} C={C} b={b}",
              pow(b, 6 * m, p) == 1,
              "Fermat hypothesis failed")
        check(f"H2 random p={p} m={m} C={C} b={b}",
              pow((C * pow(b, m, p)) % p, 6, p) == pow(C, 6, p),
              "H2 failed")
    print(f"[3] H2 sixth-power cases: {h2_cases}")

    # ------------------------------------------------------------------
    # 4. Six sextic twists: A_(omega^j b)^6 == C^6 for every j.
    # ------------------------------------------------------------------
    twist_cases = 0
    for k in (16, 20, 24, 28, 32):
        for p in pseudo_primes(k, count=2):
            m = (p - 1) // 6
            C = C_for(k, p)
            g = primitive_root(p)
            omega = pow(g, (p - 1) // 6, p)  # order 6
            for b in (1, 2, 3, 5, 7, 11, 13, 17):
                if b >= p:
                    continue
                for j in range(6):
                    bj = (pow(omega, j, p) * b) % p
                    check(f"twist Fermat p={p} j={j} b={b}",
                          pow(bj, 6 * m, p) == 1)
                    twist_cases += 1
                    check(f"twist H2 p={p} j={j} b={b}",
                          pow((C * pow(bj, m, p)) % p, 6, p) == pow(C, 6, p),
                          "sextic-twist invariance failed")
    print(f"[4] sextic-twist cases: {twist_cases}")

    # ------------------------------------------------------------------
    # 5. Consistency: for p = 6m + 1, 6m = p - 1, so Fermat gives the
    #    H2 hypothesis for every nonzero b.  Print the observed identity.
    # ------------------------------------------------------------------
    print("[5] p = 6m+1 implies 6m = p-1, so b^(6m) == 1 for all b != 0 "
          "(Fermat); H2 therefore applies to every nonzero sextic twist.")

    if failures:
        print(f"FAILURES: {len(failures)}")
        for name, detail in failures[:20]:
            print(f"  {name}: {detail}")
        print(json.dumps({"ok": False, "failures": len(failures)}))
        sys.exit(1)

    print(json.dumps({
        "ok": True,
        "checks": checks,
        "hasse_witt_cases": hw_cases,
        "h1_cases": h1_cases,
        "h2_cases": h2_cases,
        "twist_cases": twist_cases,
        "seed": SEED,
    }))


if __name__ == "__main__":
    main()
