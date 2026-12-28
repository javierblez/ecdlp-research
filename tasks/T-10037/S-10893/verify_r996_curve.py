#!/usr/bin/env python3
"""Deterministic verifier for the R996-2 curve-level facts on a certified j=0 curve.

Curve: E: y^2 = x^3 + b over F_p with p = 1009, b = 11.
Certified data: #E(F_p) = r = 967 (prime, r > 3, r == 1 mod 6).
The curve has an order-3 endomorphism phi(x,y) = (beta*x, y) with beta a
primitive cube root of unity mod p.  On the cyclic group E(F_p) of prime order r,
phi is scalar multiplication by m with m^2 + m + 1 = 0 mod r and m != 1.
The verifier checks all of this from scratch with only the Python standard library.
"""
import json
import sys

p = 1009
b = 11
r = 967
violations = []


def fail(msg):
    violations.append(msg)


def add(P, Q):
    """Affine addition on y^2 = x^3 + b over F_p; None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        m = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(n, P):
    R = None
    while n:
        if n & 1:
            R = add(R, P)
        P = add(P, P)
        n >>= 1
    return R


def neg(P):
    return None if P is None else (P[0], (-P[1]) % p)


def on_curve(P):
    return P is None or (P[1] * P[1] - (P[0] * P[0] % p * P[0] + b)) % p == 0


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


def group():
    pts = []
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        for y in range(p):
            if (y * y - rhs) % p == 0:
                pts.append((x, y))
    return pts + [None]


def main():
    # 1. Exact point count and prime-order certification.
    pts = group()
    n_affine = len(pts) - 1
    if n_affine + 1 != r:
        fail(f"#E(F_p) = {n_affine + 1}, expected {r}")
    if not is_prime(r):
        fail(f"r = {r} is not prime")
    if r <= 3:
        fail(f"r = {r} is not > 3")
    if r % 6 != 1:
        fail(f"r = {r} is not 1 mod 6")

    # 2. Primitive cube root beta mod p.
    beta = None
    for x in range(2, p):
        if (x * x + x + 1) % p == 0:
            beta = x
            break
    if beta is None:
        fail("no primitive cube root of unity found mod p")
    else:
        if (beta * beta + beta + 1) % p != 0:
            fail("beta^2 + beta + 1 != 0")
        if pow(beta, 3, p) != 1:
            fail("beta^3 != 1")
        if beta == 1:
            fail("beta == 1")

    # 3. A point P of order r.  Since r is prime, any non-identity P with r*P = O works.
    P = next(Q for Q in pts if Q is not None)
    if mul(r, P) is not None:
        fail("r*P != O for the chosen P")
    if P == mul(r - 1, P):
        fail("P has order dividing r-1 (not a generator)")

    # 4. phi(P) = [m]P and m^2 + m + 1 = 0 mod r, m != 1.
    phi = lambda Q: None if Q is None else ((beta * Q[0]) % p, Q[1])
    phiP = phi(P)
    m = None
    for k in range(r):
        if mul(k, P) == phiP:
            m = k
            break
    if m is None:
        fail("could not find m with phi(P) = [m]P")
    else:
        if (m * m + m + 1) % r != 0:
            fail("m^2 + m + 1 != 0 mod r")
        if m == 1:
            fail("m == 1")
        if pow(m, 3, r) != 1:
            fail("m^3 != 1 mod r")

    # 5. phi acts as scalar m on every point of E(F_p), and phi^3 = id, phi != id.
    for Q in pts:
        if phi(Q) != mul(m, Q):
            fail(f"phi is not scalar m at Q={Q}")
            break
    if phi(P) == P:
        fail("phi is the identity on P")
    if phi(phi(phi(P))) != P:
        fail("phi^3 != id on P")

    # 6. G6 = <phi, -1> has order 6, every nonzero orbit has size 6, quotient size r/6.
    g6 = [None, phi(P), phi(phi(P)), neg(P), neg(phi(P)), neg(phi(phi(P)))]
    if len(set(g6)) != 6:
        fail("G6 orbit representative set does not have size 6")
    orbit_sizes = set()
    covered = set()
    for Q in pts:
        if Q is None:
            continue
        orb = set()
        for i in range(3):
            for j in range(2):
                z = Q
                for _ in range(i):
                    z = phi(z)
                for _ in range(j):
                    z = neg(z)
                orb.add(z)
        if len(orb) != 6:
            fail(f"orbit of {Q} has size {len(orb)}")
        orbit_sizes.add(len(orb))
        covered |= orb
    nonzero = set(Q for Q in pts if Q is not None)
    if covered != nonzero:
        fail(f"G6 orbits cover {len(covered)} nonzero points, expected {len(nonzero)}")
    if orbit_sizes != {6}:
        fail(f"unexpected orbit sizes {orbit_sizes}")
    if (r - 1) % 6 != 0 or (r - 1) // 6 != 161:
        fail(f"quotient size is not r/6 = 161")

    # 7. Abstract companion matrix for x^2 + x + 1 is non-scalar mod r.
    # M = [[0, -1], [1, -1]] has trace -1 and determinant 1, so char poly x^2 + x + 1.
    M = ((0, r - 1), (1, r - 1))
    tr = (M[0][0] + M[1][1]) % r
    det = (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % r
    if (tr * tr - 4 * det) % r != (-3) % r:
        fail("companion matrix discriminant is not -3")
    non_scalar = True
    for c in range(r):
        if M[0][0] == c % r and M[0][1] == 0 and M[1][0] == 0 and M[1][1] == c % r:
            non_scalar = False
            break
    if not non_scalar:
        fail("companion matrix is scalar")

    result = {
        "ok": len(violations) == 0,
        "violations": len(violations),
        "curve": {"p": p, "b": b, "r": r, "r_mod_6": r % 6},
        "beta": beta,
        "m": m,
        "m_mod_r": m % r if m is not None else None,
        "m2_plus_m_plus_1_mod_r": (m * m + m + 1) % r if m is not None else None,
        "orbit_size": 6,
        "quotient_size": (r - 1) // 6,
        "companion_matrix_non_scalar": non_scalar,
        "checks": [
            "#E(F_p)=967 prime > 3",
            "r == 1 mod 6",
            "beta^2 + beta + 1 == 0 and beta^3 == 1, beta != 1",
            "phi(P) == [m]P with m^2 + m + 1 == 0 mod r and m != 1",
            "phi acts as scalar m on all 966 nonzero points",
            "every nonzero G6 orbit has size 6 and quotient size 161",
            "companion matrix of x^2 + x + 1 is non-scalar mod r",
        ],
        "violations_detail": violations[:10],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if not violations else 1


if __name__ == "__main__":
    sys.exit(main())
