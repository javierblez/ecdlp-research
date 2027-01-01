#!/usr/bin/env python3
"""Deterministic verifier for T-10773 (ECDLP.R1020.H1).

For each bit size k in {8, 10, 12, 14, 16}, constructs the least odd
pseudo-Mersenne prime p = 2^k - c with p == 1 (mod 3), then the least b >= 1
such that r = #E_b(F_p) is prime for E_b: y^2 = x^3 + b (j = 0).  Certifies
primality, nonsingularity, exact point count, and [r]P = O.  For every affine
point P on every curve, checks:
  * the geometric doubling formula for x(2P);
  * x(2P) = Nx(x,b)/Dx(x,b) when Dx != 0 (and order-2 handling when Dx = 0);
  * u(2P) = u*(u - 8b)^3 / (64*(u + b)^3) for u = x^3;
  * phi-equivariance of (Nx, Dx) and of doubling under a nontrivial cube root
    beta (beta^2 + beta + 1 = 0, beta != 1), and phi-invariance of u = x^3.
Uses only the Python standard library.  Final stdout line is
ECDLP_RESULT_JSON: <json> with scalar-only top-level values.
"""
import json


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
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def point_count(p: int, b: int) -> int:
    s = 0
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        s += legendre(rhs, p)
    return p + 1 + s


def double_point(P, a: int, p: int):
    if P is None:
        return None
    x, y = P
    if y % p == 0:
        return None
    lam = ((3 * x * x + a) % p) * pow((2 * y) % p, -1, p) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    return (x2, y2)


def mul_point(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = add_point(R, Q, a, p)
        Q = double_point(Q, a, p)
        k >>= 1
    return R


def add_point(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        return double_point(P, a, p)
    lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def find_nontrivial_cube_root(p: int):
    for beta in range(2, p):
        if beta != 1 and pow(beta, 3, p) == 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    return None


def main() -> int:
    violations = 0
    curves_checked = 0
    tested_points = 0
    order_two_points = 0
    max_k = 0
    curve_data = []

    for k in (8, 10, 12, 14, 16):
        max_k = max(max_k, k)
        p = None
        c_found = None
        c = 1
        while True:
            q = (1 << k) - c
            if q > 3 and is_prime(q) and q % 3 == 1:
                p = q
                c_found = c
                break
            c += 1
            if c > 2000:
                break
        if p is None or not is_prime(p) or p != (1 << k) - c_found or p % 3 != 1:
            violations += 1
            continue

        beta = find_nontrivial_cube_root(p)
        if beta is None or beta == 1 or (beta * beta + beta + 1) % p != 0:
            violations += 1
            continue

        b_found = None
        r_found = None
        for b in range(1, 200):
            if b % p == 0:
                continue
            r = point_count(p, b)
            if is_prime(r):
                b_found = b
                r_found = r
                break
        if b_found is None:
            violations += 1
            continue
        b = b_found
        r = r_found
        if (4 * 0 + 27 * b * b) % p == 0:
            violations += 1
            continue

        # Enumerate all affine points and verify geometric doubling against
        # the cleared-denominator and Lattes formulas.
        first_point = None
        affine_count = 0
        for x in range(p):
            rhs = (x * x % p * x + b) % p
            y0 = sqrt_mod(rhs, p)
            if y0 is None:
                continue
            ys = [y0] if y0 == 0 else [y0, (p - y0) % p]
            for y in ys:
                if (y * y - rhs) % p != 0:
                    violations += 1
                P = (x, y)
                if first_point is None:
                    first_point = P
                affine_count += 1
                tested_points += 1

                x3 = pow(x, 3, p)
                u = x3
                Nx = x * ((x3 - 8 * b) % p) % p
                Dx = 4 * ((x3 + b) % p) % p
                P2 = double_point(P, 0, p)

                if Dx == 0:
                    order_two_points += 1
                    if P2 is not None or y != 0 or (x3 + b) % p != 0:
                        violations += 1
                    # phi-equivariance on the order-two locus.
                    xphi = beta * x % p
                    if pow(xphi, 3, p) != u:
                        violations += 1
                    if double_point((xphi, y), 0, p) is not None:
                        violations += 1
                    continue

                if P2 is None:
                    violations += 1
                    continue
                x2 = Nx * pow(Dx, -1, p) % p
                if x2 != P2[0]:
                    violations += 1
                u2 = pow(P2[0], 3, p)
                den_u = 64 * pow((u + b) % p, 3, p) % p
                num_u = u * pow((u - 8 * b) % p, 3, p) % p
                if den_u == 0:
                    violations += 1
                else:
                    lattes = num_u * pow(den_u, -1, p) % p
                    if u2 != lattes:
                        violations += 1

                # phi-equivariance of doubling and of (Nx, Dx), and
                # phi-invariance of u = x^3.
                xphi = beta * x % p
                if (xphi * xphi % p * xphi + b) % p != (y * y) % p:
                    violations += 1
                if pow(xphi, 3, p) != u:
                    violations += 1
                Nx_phi = xphi * ((pow(xphi, 3, p) - 8 * b) % p) % p
                Dx_phi = 4 * ((pow(xphi, 3, p) + b) % p) % p
                if Nx_phi != beta * Nx % p or Dx_phi != Dx:
                    violations += 1
                P2phi = double_point((xphi, y), 0, p)
                if P2phi != (beta * P2[0] % p, P2[1]):
                    violations += 1

        if affine_count + 1 != r:
            violations += 1
        if first_point is None or mul_point(r, first_point, 0, p) is not None:
            violations += 1

        curves_checked += 1
        curve_data.append((k, p, c_found, b, r, beta, affine_count))

    if curves_checked != 5:
        violations += 1

    result = {
        "ok": violations == 0,
        "task": "T-10773",
        "curves_checked": curves_checked,
        "tested_points": tested_points,
        "order_two_points": order_two_points,
        "max_k": max_k,
        "bit_sizes": "8,10,12,14,16",
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
