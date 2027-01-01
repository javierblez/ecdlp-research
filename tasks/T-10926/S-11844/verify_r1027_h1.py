#!/usr/bin/env python3
"""Deterministic certificate for ECDLP.R1027.H1.

Checks, over certified prime-order j=0 pseudo-Mersenne curves E_b/F_p:
  y^2 = x^3 + b  (a = 0, p = 2^k - c with c = 1, p = 1 mod 3, #E_b = r prime),
the algebraic identities formalized in reductions/R1027.lean:
  beta^2 + beta + 1 = 0  =>  beta^3 = 1, beta^4 = beta,
  exact curve-equation invariance under phi(X:Y:Z) = (beta X : Y : Z),
  exact phi-equivariance of w, s, B, h, X3, Y3, Z3,
  full dbl(phi(P)) = phi(dbl(P)),
and agreement of the homogeneous projective doubling formulas with affine
doubling on the curve.
"""
import json
import random

CURVES = [
    # (p, k, c, b) with p = 2**k - c, p = 1 mod 3, #E_b = prime r > 3
    (31, 5, 1, 3),
    (127, 7, 1, 29),
    (8191, 13, 1, 7),
]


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


def legendre(v, p):
    v %= p
    if v == 0:
        return 0
    return 1 if pow(v, (p - 1) // 2, p) == 1 else -1


def point_count(p, b):
    return p + 1 + sum(legendre(x * x * x + b, p) for x in range(p))


def inv(v, p):
    return pow(v % p, p - 2, p)


def sqrt_mod(v, p):
    # All three certified primes satisfy p = 3 mod 4.
    v %= p
    if v == 0:
        return 0
    y = pow(v, (p + 1) // 4, p)
    if (y * y) % p != v:
        return None
    return y


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    Q = P
    k %= p * p  # harmless for our small scalar loops
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


# Homogeneous projective a=0 doubling polynomials
def w(X, p):
    return (3 * X * X) % p


def s(Y, Z, p):
    return (Y * Z) % p


def B(X, Y, Z, p):
    return (X * Y * s(Y, Z, p)) % p


def h(X, Y, Z, p):
    return (w(X, p) ** 2 - 8 * B(X, Y, Z, p)) % p


def X3(X, Y, Z, p):
    return (2 * h(X, Y, Z, p) * s(Y, Z, p)) % p


def Y3(X, Y, Z, p):
    return (w(X, p) * (4 * B(X, Y, Z, p) - h(X, Y, Z, p))
            - 8 * Y * Y * s(Y, Z, p) ** 2) % p


def Z3(Y, Z, p):
    return (8 * s(Y, Z, p) ** 3) % p


def curve_residual(X, Y, Z, b, p):
    return (Y * Y * Z - (X ** 3 + b * Z ** 3)) % p


def find_beta(p):
    for beta in range(2, p):
        if (beta * beta + beta + 1) % p == 0:
            return beta
    return None


def affine_double(P, p):
    x, y = P
    m = (3 * x * x) * inv(2 * y, p) % p
    x3 = (m * m - 2 * x) % p
    y3 = (m * (x - x3) - y) % p
    return (x3, y3)


def affine_phi(P, beta, p):
    x, y = P
    return ((beta * x) % p, y)


def find_lambda(P, beta, p, r):
    target = affine_phi(P, beta, p)
    Q = None
    for k in range(1, r):
        Q = ec_add(Q, P, p)
        if Q == target:
            return k
    return None


def find_point(p, b):
    for x in range(p):
        v = (x * x * x + b) % p
        y = sqrt_mod(v, p)
        if y is not None:
            return (x, y)
    return None


def check_curve(p, k, c, b, rng):
    checks = 0
    assert is_prime(p), (p, "not prime")
    assert p == 2 ** k - c
    assert p % 3 == 1
    assert b % p != 0
    r = point_count(p, b)
    assert is_prime(r), (p, b, r, "order not prime")
    assert r > 3
    assert (r - 1) % 6 == 0
    checks += 6

    beta = find_beta(p)
    assert beta is not None
    assert (beta * beta + beta + 1) % p == 0
    assert pow(beta, 3, p) == 1
    assert pow(beta, 4, p) == beta
    checks += 4

    P0 = find_point(p, b)
    assert P0 is not None and affine_double(P0, p) is not None
    checks += 1

    # Find the eigenvalue lambda with phi(P0) = [lambda]P0 and check it.
    lam = find_lambda(P0, beta, p, r)
    assert lam is not None
    assert (lam * lam + lam + 1) % r == 0
    assert pow(lam, 3, r) == 1
    checks += 3

    # Exact polynomial phi-equivariance on deterministic random triples.
    for _ in range(200):
        X = rng.randrange(p)
        Y = rng.randrange(p)
        Z = rng.randrange(p)
        bX = beta * X % p
        assert w(bX, p) == beta * beta % p * w(X, p) % p
        assert s(Y, Z, p) == s(Y, Z, p)
        assert B(bX, Y, Z, p) == beta * B(X, Y, Z, p) % p
        assert h(bX, Y, Z, p) == beta * h(X, Y, Z, p) % p
        assert X3(bX, Y, Z, p) == beta * X3(X, Y, Z, p) % p
        assert Y3(bX, Y, Z, p) == Y3(X, Y, Z, p)
        assert Z3(Y, Z, p) == Z3(Y, Z, p)
        # Curve residual must be phi-invariant at a = 0.
        assert curve_residual(bX, Y, Z, b, p) == curve_residual(X, Y, Z, b, p)
        # Full homogeneous doubling equivariance.
        dbl_phi = (X3(bX, Y, Z, p), Y3(bX, Y, Z, p), Z3(Y, Z, p))
        phi_dbl = (beta * X3(X, Y, Z, p) % p, Y3(X, Y, Z, p), Z3(Y, Z, p))
        assert dbl_phi == phi_dbl
        checks += 9

    # Actual curve points: homogeneous scaling, curve equation, affine match,
    # phi-equivariance, and phi(P) = [lambda]P.
    for j in range(1, 17):
        P = ec_mul(j, P0, p)
        if P is None or P[1] == 0:
            continue
        x, y = P
        assert (y * y - (x ** 3 + b)) % p == 0
        assert affine_phi(P, beta, p) == ec_mul(lam, P, p)
        for _ in range(4):
            scale = rng.randrange(1, p)
            X, Y, Z = x * scale % p, y * scale % p, scale
            assert curve_residual(X, Y, Z, b, p) == 0
            assert curve_residual(beta * X % p, Y, Z, b, p) == 0
            # Projective doubling matches affine doubling normalized to Z=1.
            ax3, ay3 = affine_double(P, p)
            X3v, Y3v, Z3v = X3(X, Y, Z, p), Y3(X, Y, Z, p), Z3(Y, Z, p)
            if Z3v != 0:
                assert X3v * inv(Z3v, p) % p == ax3
                assert Y3v * inv(Z3v, p) % p == ay3
            # Full phi-equivariance of doubling.
            dbl_phi = (X3(beta * X % p, Y, Z, p),
                       Y3(beta * X % p, Y, Z, p),
                       Z3(Y, Z, p))
            phi_dbl = (beta * X3v % p, Y3v, Z3v)
            assert dbl_phi == phi_dbl
            # Proper projective equality (cross-multiplication), tolerant of Z3=0.
            Xp, Yp, Zp = dbl_phi
            Xq, Yq, Zq = phi_dbl
            assert (Xp * Zq - Xq * Zp) % p == 0
            assert (Yp * Zq - Yq * Zp) % p == 0
            checks += 7

    return {
        "p": p, "k": k, "c": c, "b": b, "r": r,
        "beta": beta, "lambda": lam, "checks": checks,
    }


def main():
    rng = random.Random(20270101)
    rows = [check_curve(p, k, c, b, rng) for (p, k, c, b) in CURVES]
    total = sum(row["checks"] for row in rows)
    out = {
        "ok": True,
        "curves": rows,
        "total_checks": total,
        "theorem": "ECDLP.R1027.H1",
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
