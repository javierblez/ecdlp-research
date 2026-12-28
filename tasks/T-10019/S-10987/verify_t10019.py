#!/usr/bin/env python3
"""Deterministic verifier for T-10019 (quadratic twist DLP independence).

Concrete exact-arithmetic checks on synthetic short Weierstrass curves over
small prime fields F_p (p an odd prime, a, b in F_p with 4*a^3 + 27*b^2 != 0):

1. E : y^2 = x^3 + a*x + b has prime group order r = #E(F_p) (r odd prime).
2. d is a quadratic non-residue mod p (Legendre symbol -1) and the twist
   E' : d*y^2 = x^3 + a*x + b has order #E'(F_p) = 2*(p+1) - r.
3. gcd(r, #E'(F_p)) = 1, so the only group homomorphism
   E(F_p) -> E'(F_p) is the zero map: no DLP transport between the two
   instances. Instances with gcd(r, #E') > 1 are recorded as boundary cases.
4. For the independent instances: every point of E has order dividing r
   (r is the exponent of E(F_p)), so the discrete log on E is unique
   modulo r.
5. For a residue d0 (Legendre symbol +1) the twist has the same order as E,
   quantifying independence by the Legendre symbol of the twist parameter.

All computation is exact integer arithmetic; no randomness, no network.
"""
import json
import math


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(2, n + 1) if sieve[i]]


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) == 1:
        return 1
    return -1


def sqrt_table(p):
    table = {}
    for y in range(p):
        v = (y * y) % p
        if v not in table:
            table[v] = y
    return table


def curve_points(a, b, p, table, twist_d=None):
    """Rational points of y^2 = x^3 + a*x + b (or of d*y^2 = x^3 + a*x + b)."""
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if twist_d is None:
            target = rhs
        else:
            target = (rhs * pow(twist_d, p - 2, p)) % p
        if target == 0:
            pts.append((x, 0))
        elif target in table:
            y = table[target]
            pts.append((x, y))
            if y != 0:
                pts.append((x, (-y) % p))
    return pts


def group_order(a, b, p, table, twist_d=None):
    return 1 + len(curve_points(a, b, p, table, twist_d))


def add_points(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul_point(P, n, a, p):
    R = None
    while n > 0:
        if n & 1:
            R = add_points(R, P, a, p)
        P = add_points(P, P, a, p)
        n >>= 1
    return R


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def main():
    primes = [p for p in primes_upto(40) if p >= 5]
    instances = []
    boundary = []
    gcd_list = []
    exponent_checks = []
    isomorphic_list = []
    for p in primes:
        table = sqrt_table(p)
        for a in range(p):
            for b in range(p):
                if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                    continue
                r = group_order(a, b, p, table)
                if not is_prime(r) or r == 2:
                    continue
                d = next(x for x in range(1, p) if legendre(x, p) == -1)
                rt = group_order(a, b, p, table, twist_d=d)
                assert rt == 2 * (p + 1) - r, (p, a, b, r, rt)
                g = math.gcd(r, rt)
                gcd_list.append((p, r, rt, g))
                if g != 1:
                    boundary.append((p, a, b, r, rt))
                    continue
                # exponent check: every point of E is killed by r
                epts = curve_points(a, b, p, table)
                for P in epts:
                    assert mul_point(P, r, a, p) is None, (p, a, b, P)
                exponent_checks.append((p, a, b, r, len(epts) + 1))
                # residue twist parameter: same order as E (isomorphic)
                d0 = next(x for x in range(1, p) if legendre(x, p) == 1)
                rt0 = group_order(a, b, p, table, twist_d=d0)
                assert rt0 == r, (p, a, b, r, rt0)
                isomorphic_list.append((p, a, b, r, rt0))
                # a generator of E: multiples are all distinct (unique log mod r)
                P0 = epts[0]
                assert mul_point(P0, r, a, p) is None
                seen = set()
                for n in range(r):
                    Q = mul_point(P0, n, a, p)
                    key = None if Q is None else Q
                    assert key not in seen, (p, a, b, n)
                    seen.add(key)
                instances.append((p, a, b, r, d))
    result = {
        "ok": True,
        "primes_checked": len(primes),
        "prime_order_curves": len(instances) + len(boundary),
        "independent_instances": len(instances),
        "boundary_instances": len(boundary),
        "gcd_coprime_instances": len(instances),
        "gcd_shared_instances": len(boundary),
        "exponent_checks_passed": len(exponent_checks),
        "residue_twist_isomorphic": len(isomorphic_list) == len(instances),
        "boundary_example": boundary[0] if boundary else None,
        "independent_example": instances[0] if instances else None,
    }
    print(json.dumps(result))


if __name__ == "__main__":
    main()
