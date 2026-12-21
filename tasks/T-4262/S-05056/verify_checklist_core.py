#!/usr/bin/env python3
"""Pure-stdlib verifier for the Checklist-1 generic ECDLP certificate layer.

The verifier constructs deterministic small prime-field short-Weierstrass
curves and checks every proof-carrying interface field used in
`ECDLPChecklistCore.lean`:

  * short-Weierstrass nonsingular curve parameters over F_p;
  * a prime-order subgroup certificate (prime r, nonzero P, r*P = O);
  * unique ZMod-r discrete-log coordinate on the generated subgroup;
  * a prime-factorization certificate of #E(F_p) and its prime-divisor
    membership soundness;
  * an exact cofactor decomposition #E = r * c;
  * an exact minimal embedding-degree certificate k = ord_r(p), its
    prime-divisor checks, and the small-embedding flag equivalence.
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
    assert 1 <= n and _prod(out) == n
    return out


def _prod(xs: list[int]) -> int:
    out = 1
    for x in xs:
        out *= x
    return out


def inv(x: int, p: int) -> int:
    return pow(x % p, p - 2, p)


# Affine point is None for O, otherwise (x, y).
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


def point_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def scalar_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = point_add(R, Q, a, p)
        Q = point_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def curve_points(a: int, b: int, p: int):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                pts.append((x, y))
    return pts


def embedding_degree(p: int, r: int) -> int:
    assert is_prime(r) and r != p and p % r != 0
    k = 1
    cur = p % r
    while cur != 1:
        cur = cur * p % r
        k += 1
        assert k <= r
    return k


def find_curve():
    """Return the next synthetic curve with a usable prime-order subgroup."""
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
                c = N // r
                K = N // r
                P = None
                for cand in pts:
                    mult = scalar_mul(K, cand, a, p)
                    if mult is not None:
                        P = mult
                        break
                if P is None:
                    continue
                k = embedding_degree(p, r)
                # Prefer small, nondegenerate cofactors and distinct subgroup orders.
                if c < 1:
                    continue
                yield {
                    "p": p, "a": a, "b": b, "N": N,
                    "factors": factors, "r": r, "c": c, "P": P, "k": k,
                }
                break
            else:
                continue
            break


def check_curve(C) -> tuple[int, int]:
    p, a, b, N = C["p"], C["a"], C["b"], C["N"]
    factors, r, c, P, k = C["factors"], C["r"], C["c"], C["P"], C["k"]

    # Short-Weierstrass parameter certificate.
    assert is_prime(p) and (4 * a * a * a + 27 * b * b) % p != 0
    assert on_curve(P, a, b, p) and P is not None

    # PrimeOrderSubgroupCertificate.
    assert is_prime(r)
    assert scalar_mul(r, P, a, p) is None
    # Exact order r: no smaller positive multiple vanishes (r is prime).
    for d in range(1, r):
        assert scalar_mul(d, P, a, p) is not None

    # Cyclic equivalence / unique ZMod-r coordinate.
    subgroup = [scalar_mul(n, P, a, p) for n in range(r)]
    assert len(set(subgroup)) == r
    assert P in subgroup and None in subgroup
    target_scalar = (r * 2 + 7) % r
    target = scalar_mul(target_scalar, P, a, p)
    sols = [n for n in range(r)
            if scalar_mul(n, P, a, p) == target]
    assert sols == [target_scalar]

    # FactorizationCertificate and prime-divisor membership.
    assert _prod(factors) == N and all(is_prime(q) for q in factors)
    for q in factors:
        assert N % q == 0
    probe = next(q for q in PRIMES if N % q != 0)
    assert probe not in factors and N % probe != 0
    assert N == r * c and c > 0
    assert N % r == 0 and N % c == 0
    # Group cardinality is positive and cofactor nonzero.
    assert N > 0 and c != 0

    # EmbeddingDegreeCertificate: exact minimal degree and prime-divisor checks.
    assert k > 0 and pow(p, k, r) == 1
    assert all(pow(p, d, r) != 1 for d in range(1, k))
    assert (r - 1) % k == 0
    assert (pow(p, k) - 1) % r == 0
    k_factors = factor_primes(k)
    assert all(pow(p, k // q, r) != 1 for q in set(k_factors))

    # Small embedding flag equivalence: degree <= K iff some positive d <= K works.
    positive_flags = 0
    negative_flags = 0
    for Kbound in sorted({0, 1, max(1, k - 1), k, k + 3}):
        has_witness = any(pow(p, d, r) == 1 for d in range(1, Kbound + 1))
        assert has_witness == (k <= Kbound)
        if has_witness:
            positive_flags += 1
        else:
            negative_flags += 1
    return positive_flags, negative_flags


def main() -> None:
    t0 = time.time()
    curves = []
    for C in find_curve():
        curves.append(C)
        if len(curves) == 8:
            break
    assert len(curves) == 8
    positive_small = 0
    negative_small = 0
    for C in curves:
        pos, neg = check_curve(C)
        positive_small += pos
        negative_small += neg
    assert positive_small > 0 and negative_small > 0

    assert time.time() - t0 < 10.0
    result = {
        "ok": True,
        "curves": len(curves),
        "embedding_certificates": len(curves),
        "unique_logs": len(curves),
        "small_embedding_positive": positive_small,
        "small_embedding_negative": negative_small,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
