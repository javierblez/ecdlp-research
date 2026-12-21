#!/usr/bin/env python3
"""Pure-stdlib verifier for the Checklist-2 structural witness layer.

Checks every structural-precondition witness structure on small synthetic
prime-field curves and finite groups:

  * anomalous order (#E = p, trace 1);
  * trace-zero order (#E = p + 1, trace 0, odd-divisor p == -1);
  * small embedding-degree witness;
  * smooth-order factorization witness;
  * scalar automorphism Burnside orbit counts for orders 2, 3, 4, 6;
  * negation-invariant observation barrier;
  * rational torsion witness and group-cardinality divisibility;
  * quadratic-twist trace arithmetic and Hasse deviation;
  * Frobenius-eigenvalue root and discriminant-square witnesses.
"""

from __future__ import annotations

import json
import time

PRIMES = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
          163, 167, 173, 179, 181, 191, 193, 197, 199]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factor_primes(n: int) -> list[int]:
    out = []
    d = 2
    m = n
    while d * d <= m:
        while m % d == 0:
            out.append(d)
            m //= d
        d += 1
    if m > 1:
        out.append(m)
    assert all(is_prime(q) for q in out)
    prod = 1
    for q in out:
        prod *= q
    assert prod == n
    return out


def inv(x: int, p: int) -> int:
    return pow(x % p, p - 2, p)


def point_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = point_add(R, Q, a, p)
        Q = point_add(Q, Q, a, p)
        k >>= 1
    return R


def curve_points(a: int, b: int, p: int):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                pts.append((x, y))
    return pts


def point_order(P, a: int, p: int, N: int) -> int:
    assert P is not None
    for m in range(2, N + 1):
        if N % m == 0 and scalar_mul(m, P, a, p) is None:
            return m
    raise AssertionError("order not found")


def find_curves(count: int = 8):
    out = []
    for p in PRIMES:
        for a in range(1, p):
            for b in range(1, p):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                pts = curve_points(a, b, p)
                N = 1 + len(pts)
                factors = factor_primes(N)
                r = factors[-1]
                if not is_prime(r) or r < 5 or r == p:
                    continue
                out.append({
                    "p": p, "a": a, "b": b, "N": N,
                    "factors": factors, "r": r, "c": N // r,
                    "pts": pts,
                })
                break
            else:
                continue
            break
        if len(out) == count:
            break
    assert len(out) == count
    return out


def check_order_witnesses(curves) -> None:
    # Explicit anomalous curve over F_5: y^2 = x^3 + 3x + 2, #E = 5 = p.
    p, a, b = 5, 3, 2
    N = 1 + len(curve_points(a, b, p))
    assert is_prime(p) and (4 * a*a*a + 27 * b*b) % p != 0
    assert N == p
    assert (p + 1 - N) == 1
    assert 0 < N and 1 < N

    # Explicit trace-zero curve over F_5: y^2 = x^3 + 1, #E = 6 = p + 1.
    p, a, b = 5, 0, 1
    N = 1 + len(curve_points(a, b, p))
    assert is_prime(p) and (4 * a*a*a + 27 * b*b) % p != 0
    assert N == p + 1
    assert (p + 1 - N) == 0
    assert p < N
    odd_prime = next(q for q in factor_primes(N) if q % 2 == 1)
    assert p % odd_prime == (-1) % odd_prime
    assert pow(p, 2, odd_prime) == 1


def embedding_degree(p: int, r: int) -> int:
    assert is_prime(r) and p % r != 0
    cur = p % r
    k = 1
    while cur != 1:
        cur = cur * p % r
        k += 1
    return k


def check_small_embedding_and_smooth(curves) -> None:
    for C in curves:
        p, r, N, factors = C["p"], C["r"], C["N"], C["factors"]
        k = embedding_degree(p, r)
        K = k
        # SmallEmbeddingWitness: exponent k in (0, K], p^k = 1 mod r.
        assert 0 < k <= K and pow(p, k, r) == 1
        assert (pow(p, k) - 1) % r == 0
        assert all(pow(p, d, r) != 1 for d in range(1, k))
        # Negative small-embedding flag for K = k - 1 (or 0 when k = 1).
        neg_K = k - 1
        assert not any(pow(p, d, r) == 1 for d in range(1, neg_K + 1))

        # SmoothOrderWitness with bound B = max prime factor.
        B = max(factors)
        assert all(is_prime(q) and q <= B for q in factors)
        prod = 1
        for q in factors:
            prod *= q
        assert prod == N
        for q in range(2, N + 1):
            if N % q == 0 and is_prime(q):
                assert q <= B
        assert N <= B ** len(factors)


def orbits_of_unit(r: int, zeta: int) -> int:
    assert pow(zeta, 1, r) == zeta % r
    assert __import__("math").gcd(zeta, r) == 1
    # Build subgroup generated by zeta.
    H = []
    cur = 1
    while True:
        H.append(cur)
        cur = cur * zeta % r
        if cur == 1:
            break
    seen = set()
    orbits = 0
    for x in range(r):
        if x in seen:
            continue
        orb = {u * x % r for u in H}
        seen |= orb
        orbits += 1
    return orbits


def check_scalar_automorphisms() -> int:
    # (r, zeta, degree) with zeta of exact order degree in (ZMod r)^x.
    cases = [(7, 6, 2), (7, 2, 3), (5, 2, 4), (7, 3, 6)]
    checked = 0
    for r, zeta, d in cases:
        assert is_prime(r)
        # exact order d
        cur = 1
        for e in range(1, 30):
            cur = cur * zeta % r
            if cur == 1:
                assert e == d
                break
        orb = orbits_of_unit(r, zeta)
        assert d > 0
        assert orb * d == r + (d - 1)
        assert orb == (r + d - 1) // d
        checked += 1

    # Negation-invariant observation barrier for r = 7.
    r = 7
    f = lambda x: (x * x) % r
    assert all(f((-x) % r) == f(x) for x in range(r))
    # A deterministic square-root decoder: return the smallest root in 0..r-1.
    dec = lambda y: min(x for x in range(r) if (x * x) % r == y)
    correct = sum(1 for x in range(1, r) if dec(f(x)) == x)
    assert correct <= (r - 1) // 2
    return checked


def check_torsion(curves) -> None:
    # (5, 3, 2): order-5 points; (5, 0, 1): rational 2-torsion at (4,0).
    for p, a, b, want in [(5, 3, 2, 5), (5, 0, 1, 2)]:
        pts = curve_points(a, b, p)
        N = 1 + len(pts)
        P = None
        for cand in pts:
            m = point_order(cand, a, p, N)
            if m == want:
                P = cand
                break
        assert P is not None and want > 1
        assert scalar_mul(want, P, a, p) is None
        assert all(scalar_mul(d, P, a, p) is not None
                   for d in range(1, want) if want % d == 0)
        assert N % want == 0


def check_twist_and_frobenius(curves) -> int:
    # Twist arithmetic and actual count for small curves.
    for p, a, b in [(5, 3, 2), (5, 0, 1), (7, 1, 2)]:
        if (4 * a*a*a + 27 * b*b) % p == 0:
            continue
        N = 1 + len(curve_points(a, b, p))
        trace = p + 1 - N
        assert trace * trace <= 4 * p
        d = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
        a2 = a * d * d % p
        b2 = b * d * d * d % p
        Ntw = 1 + len(curve_points(a2, b2, p))
        assert Ntw == p + 1 + trace
        assert Ntw == 2 * (p + 1) - N
        assert Ntw > 0
        assert (Ntw - (p + 1)) ** 2 <= 4 * p

    # Frobenius root and discriminant-square witnesses.
    root_cases = 0
    for p, a, b in [(5, 3, 2), (5, 0, 1), (7, 1, 2)]:
        if (4 * a*a*a + 27 * b*b) % p == 0:
            continue
        N = 1 + len(curve_points(a, b, p))
        trace = p + 1 - N
        for ell in [3, 5, 7]:
            if not is_prime(ell):
                continue
            roots = [r for r in range(ell)
                     if (r * r - trace * r + p) % ell == 0]
            if not roots:
                continue
            r = roots[0]
            assert pow(r, 2, ell) == (trace * r - p) % ell
            disc = (trace * trace - 4 * p) % ell
            s = (2 * r - trace) % ell
            assert (s * s) % ell == disc
            root_cases += 1
    assert root_cases > 0
    return root_cases


def main() -> None:
    t0 = time.time()
    curves = find_curves(8)
    check_order_witnesses(curves)
    check_small_embedding_and_smooth(curves)
    orbit_cases = check_scalar_automorphisms()
    check_torsion(curves)
    root_cases = check_twist_and_frobenius(curves)
    assert time.time() - t0 < 10.0
    result = {
        "ok": True,
        "curves": len(curves),
        "witness_types": 8,
        "orbit_cases": orbit_cases,
        "frobenius_root_cases": root_cases,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
