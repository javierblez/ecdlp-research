#!/usr/bin/env python3
"""Deterministic verifier for T-10794 (ECDLP.R1021.H1).

For k in {8, 10, 12, 14, 16}, constructs the least odd c with pseudo-Mersenne
p = 2^k - c prime and p == 1 (mod 3), then the least b >= 1 with prime order
r = #E_b(F_p) for E_b : y^2 = x^3 + b (a = 0, j = 0).  Certifies primality of
p and r, nonsingularity, exact point count by the Legendre sum, and [r]P = O.
Samples deterministic random nonzero affine points P and verifies:
  * D3(x,b) != 0 and x(3P) = N3(x^3,b) / D3(x,b);
  * u(3P) = x(3P)^3 = N3(u,b)^3 / (729 u^2 (u + 4b)^6), u = x^3;
  * N3((beta x)^3,b) = N3(x^3,b), D3(beta x,b) = beta^2 D3(x,b);
  * phi(P) = (beta x, y) lies on E, [3]phi(P) = phi([3]P), and
    x(3 phi(P)) = beta x(3P), where beta is a nontrivial cube root of unity.
Uses only the Python standard library.  Final stdout line is
ECDLP_RESULT_JSON: <json> with scalar-only top-level values.
"""
import json
import random

K_LIST = (8, 10, 12, 14, 16)
SAMPLES_PER_CURVE = 128
SEED = 20260101


def is_prime(n: int) -> bool:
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        r = (r * bb) % p
        c = (bb * bb) % p
        t = (t * c) % p
        m = i
    return r


def point_count(p: int, b: int) -> int:
    s = 0
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        s += legendre(rhs, p)
    return p + 1 + s


def double_point(P, p: int):
    if P is None:
        return None
    x, y = P
    if y % p == 0:
        return None
    lam = (3 * x * x % p) * pow((2 * y) % p, -1, p) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    return (x2, y2)


def add_point(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        return double_point(P, p)
    lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul_point(k: int, P, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = add_point(R, Q, p)
        Q = double_point(Q, p)
        k >>= 1
    return R


def find_curve(k: int):
    c = 1
    while c < 5000:
        p = (1 << k) - c
        if p > 3 and is_prime(p) and p % 3 == 1:
            for b in range(1, 200):
                r = point_count(p, b)
                if r > 3 and is_prime(r) and (27 * b * b) % p != 0:
                    return p, c, b, r
        c += 1
    raise RuntimeError("no curve found")


def find_beta(p: int):
    for beta in range(2, p):
        if pow(beta, 3, p) == 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    return None


def n3(u: int, b: int, p: int) -> int:
    return (pow(u, 3, p) - 96 * b * pow(u, 2, p) + 48 * b * b * u +
            64 * pow(b, 3, p)) % p


def d3(x: int, b: int, p: int) -> int:
    return (9 * pow(x, 2, p) * pow((pow(x, 3, p) + 4 * b) % p, 2, p)) % p


def main() -> int:
    violations = 0
    curves_checked = 0
    points_checked = 0
    order_checks = 0
    max_k = 0
    curve_rows = []

    for k in K_LIST:
        max_k = max(max_k, k)
        p, c, b, r = find_curve(k)
        if not (is_prime(p) and is_prime(r) and p == (1 << k) - c and p % 3 == 1):
            violations += 1
            continue
        if not (r > 3 and (27 * b * b) % p != 0):
            violations += 1
            continue
        beta = find_beta(p)
        if beta is None or beta == 1 or (beta * beta + beta + 1) % p != 0:
            violations += 1
            continue

        affine = []
        for x in range(p):
            rhs = (x * x % p * x + b) % p
            y0 = sqrt_mod(rhs, p)
            if y0 is None:
                continue
            if y0 == 0:
                affine.append((x, y0))
            else:
                affine.append((x, y0))
                affine.append((x, (p - y0) % p))
        if len(affine) + 1 != r:
            violations += 1
            continue

        rng = random.Random(SEED + k)
        sample = rng.sample(affine, min(SAMPLES_PER_CURVE, len(affine)))
        tested = 0
        for P in sample:
            x, y = P
            if (y * y - (x * x % p * x + b)) % p != 0 or y == 0:
                violations += 1
                continue
            if mul_point(r, P, p) is not None:
                violations += 1
                continue
            order_checks += 1
            P3 = add_point(P, double_point(P, p), p)
            if P3 is None:
                violations += 1
                continue
            x3p, y3p = P3
            u = pow(x, 3, p)
            N = n3(u, b, p)
            D = d3(x, b, p)
            if D == 0:
                violations += 1
                continue
            if N * pow(D, -1, p) % p != x3p:
                violations += 1
            u3p = pow(x3p, 3, p)
            den_u = (729 * pow(u, 2, p) * pow((u + 4 * b) % p, 6, p)) % p
            if den_u == 0:
                violations += 1
            else:
                lat_u = pow(N, 3, p) * pow(den_u, -1, p) % p
                if lat_u != u3p:
                    violations += 1
            # phi-equivariance and curve membership.
            xphi = beta * x % p
            if (y * y - (xphi * xphi % p * xphi + b)) % p != 0:
                violations += 1
            if n3(u, b, p) != n3(pow(xphi, 3, p), b, p):
                violations += 1
            if d3(xphi, b, p) != (beta * beta % p) * D % p:
                violations += 1
            phiP = (xphi, y)
            P3phi = add_point(phiP, double_point(phiP, p), p)
            if P3phi is None:
                violations += 1
            else:
                if P3phi[0] != beta * x3p % p or P3phi[1] != y3p:
                    violations += 1
            tested += 1
            points_checked += 1
        if tested != min(SAMPLES_PER_CURVE, len(affine)):
            violations += 1

        curves_checked += 1
        curve_rows.append((k, p, c, b, r, beta, tested))

    if curves_checked != len(K_LIST):
        violations += 1

    result = {
        "ok": violations == 0,
        "task": "T-10794",
        "curves_checked": curves_checked,
        "points_checked": points_checked,
        "order_checks": order_checks,
        "max_k": max_k,
        "bit_sizes": "8,10,12,14,16",
        "samples_per_curve": SAMPLES_PER_CURVE,
        "violations": violations,
    }
    print("curve_rows=%s" % (curve_rows,), flush=True)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
