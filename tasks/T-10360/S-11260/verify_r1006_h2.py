#!/usr/bin/env python3
"""
Independent verifier for T-10360 (ECDLP.R1006.H2).

This script uses only the Python standard library.  It
  (1) expands the three polynomial identities symbolically as bivariate
      polynomials in Z[b, u] and compares exact coefficient dictionaries;
  (2) checks the exact rational-derivative identity
      N' D - N D' = 64 (u+b)^2 (u-8b)^2 (u^2+20bu-8b^2);
  (3) audits small prime-order j=0 curves E_b/F_p : y^2 = x^3 + b with
      p = 1 mod 6, r = #E_b(F_p) prime > 7: point counts, G6 orbits on
      E_b(F_p)\\{O}, the induced doubling map f_b(u)=N_b(u)/D_b(u) on
      u=x^3, finite fixed roots of N_b-u D_b in F_p, non-lifting of those
      roots to E_b(F_p), and the quadratic-residue identity (-3/p)=1.
The final stdout line is a compact JSON object; success requires ok=true.
"""

import json
import math

# ---------------------------------------------------------------------------
# Tiny exact bivariate polynomial arithmetic over Z for variables (b, u).
# A polynomial is a dict {(i, j): coeff} representing sum coeff * b^i * u^j.
# ---------------------------------------------------------------------------

def p_clean(poly):
    return {e: c for e, c in poly.items() if c != 0}

def p_const(c):
    return {(0, 0): c} if c else {}

def p_var_b():
    return {(1, 0): 1}

def p_var_u():
    return {(0, 1): 1}

def p_add(a, b):
    out = dict(a)
    for e, c in b.items():
        out[e] = out.get(e, 0) + c
    return p_clean(out)

def p_neg(a):
    return {e: -c for e, c in a.items()}

def p_sub(a, b):
    return p_add(a, p_neg(b))

def p_mul(a, b):
    out = {}
    for (i1, j1), c1 in a.items():
        for (i2, j2), c2 in b.items():
            e = (i1 + i2, j1 + j2)
            out[e] = out.get(e, 0) + c1 * c2
    return p_clean(out)

def p_pow(a, n):
    out = p_const(1)
    base = a
    while n:
        if n & 1:
            out = p_mul(out, base)
        base = p_mul(base, base)
        n >>= 1
    return out

def p_scale(a, c):
    return p_clean({e: c * v for e, v in a.items()})

def p_deriv_u(a):
    """Formal derivative d/du."""
    out = {}
    for (i, j), c in a.items():
        if j:
            out[(i, j - 1)] = c * j
    return p_clean(out)


def symbolic_checks():
    B = p_var_b()
    U = p_var_u()
    N = p_mul(U, p_pow(p_sub(U, p_scale(B, 8)), 3))          # u(u-8b)^3
    D = p_scale(p_pow(p_add(U, B), 3), 64)                   # 64(u+b)^3
    lhs_fixed = p_sub(N, p_mul(U, D))
    rhs_fixed = p_scale(
        p_mul(p_mul(U, p_add(U, p_scale(B, 4))),
              p_sub(p_sub(p_scale(p_pow(U, 2), 7), p_scale(p_mul(B, U), 4)),
                    p_neg(p_scale(p_pow(B, 2), 16)))),
        -9,
    )
    assert lhs_fixed == rhs_fixed, "fixed-point factorization failed symbolically"

    lhs_disc = p_sub(p_pow(p_scale(B, -4), 2), p_scale(p_pow(B, 2), 4 * 7 * 16))
    rhs_disc = p_scale(p_pow(p_scale(B, 12), 2), -3)
    assert lhs_disc == rhs_disc, "discriminant identity failed symbolically"

    X = p_sub(U, p_scale(B, 8))
    lhs_der = p_sub(
        p_mul(p_add(p_pow(X, 3), p_scale(p_mul(U, p_pow(X, 2)), 3)), p_add(U, B)),
        p_scale(p_mul(U, p_pow(X, 3)), 3),
    )
    rhs_der = p_mul(
        p_pow(X, 2),
        p_add(p_add(p_pow(U, 2), p_scale(p_mul(B, U), 20)), p_neg(p_scale(p_pow(B, 2), 8))),
    )
    assert lhs_der == rhs_der, "derivative numerator identity failed symbolically"

    # Exact rational derivative numerator N'D - ND' and denominator factor.
    ND_der = p_sub(p_mul(p_deriv_u(N), D), p_mul(N, p_deriv_u(D)))
    q = p_add(
        p_add(p_pow(U, 2), p_scale(p_mul(B, U), 20)),
        p_neg(p_scale(p_pow(B, 2), 8)),
    )
    expected = p_scale(
        p_mul(p_mul(p_pow(p_add(U, B), 2), p_pow(X, 2)), q), 64
    )
    assert ND_der == expected, "rational derivative numerator identity failed"
    return True


# ---------------------------------------------------------------------------
# Finite-field helpers and curve audit.
# ---------------------------------------------------------------------------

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

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def count_points_j0(p, b):
    """Exact #E_b(F_p) with E_b: y^2 = x^3 + b."""
    squares = {pow(y, 2, p) for y in range(p)}
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs in squares:
            cnt += 1 if rhs == 0 else 2
    return cnt

def affine_points_j0(p, b):
    squares = {}
    for y in range(p):
        squares.setdefault(pow(y, 2, p), []).append(y)
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        for y in squares.get(rhs, []):
            pts.append((x, y))
    return pts

def point_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)

def point_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = ((3 * x1 * x1) % p) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def f_b(u, b, p, field_mod=None):
    """f_b(u) = u(u-8b)^3 / (64(u+b)^3) in F_p; assumes u != -b."""
    num = u % p * pow((u - 8 * b) % p, 3, p) % p
    den = 64 * pow((u + b) % p, 3, p) % p
    assert den != 0
    return num * pow(den, p - 2, p) % p

def primitive_sixth_root(p):
    for g in range(2, p):
        if pow(g, 6, p) == 1 and all(pow(g, k, p) != 1 for k in (1, 2, 3)):
            return g
    raise AssertionError("no primitive sixth root found")

def audit_curve(p, b):
    N = count_points_j0(p, b)
    assert is_prime(N) and N > 7, (p, b, N)
    pts = affine_points_j0(p, b)
    assert len(pts) == N - 1, "point count mismatch"
    assert N % 2 == 1, "prime order > 7 must be odd"

    # (-3/p) = 1 for p = 1 mod 3, and p = 1 mod 6 for odd p.
    assert p % 6 == 1
    assert legendre(-3, p) == 1
    # The 7-torsion discriminant is -3*(12b)^2, a nonzero square when p>3,b!=0.
    disc = ((-4 * b) ** 2 - 4 * 7 * (16 * b * b)) % p
    assert disc == (-3 * (12 * b) ** 2) % p
    assert legendre(disc, p) == 1

    # Verify the G6 action (x,y) -> (g^2 x, g^3 y) has order 6 and free orbits.
    g = primitive_sixth_root(p)
    assert pow(g, 3, p) == p - 1
    point_set = set(pts)
    seen = set()
    orbits = []
    for P in pts:
        if P in seen:
            continue
        orbit = []
        for k in range(6):
            Q = ((pow(g, 2 * k, p) * P[0]) % p, (pow(g, 3 * k, p) * P[1]) % p)
            assert Q in point_set, "G6 automorphism does not preserve E(F_p)"
            orbit.append(Q)
        # For prime order r>7, b is a nonsquare so x!=0, hence orbit size 6.
        assert P[0] % p != 0, "x=0 would give a rational 3-torsion point"
        assert len(set(orbit)) == 6, "G6 orbit not free"
        for Q in orbit:
            seen.add(Q)
        orbits.append(orbit)
    assert len(seen) == len(pts)
    assert len(orbits) == (N - 1) // 6

    # u = x^3 identifies each G6 orbit and f_b(u(P)) = u([2]P).
    u_to_orbit = {}
    for idx, orbit in enumerate(orbits):
        us = {(x * x * x) % p for x, _ in orbit}
        assert len(us) == 1, "G6 orbit does not have constant x^3"
        u = next(iter(us))
        assert u not in u_to_orbit, "distinct orbits share x^3"
        u_to_orbit[u] = idx
        for P in orbit:
            P2 = point_add(P, P, p)
            assert P2 is not None
            u2 = (P2[0] ** 3) % p
            assert f_b(u, b, p) == u2, "f_b does not represent doubling"

    # No affine rational G6 orbit is fixed by doubling (r prime > 7).
    fixed_affine_points = 0
    for P in pts:
        u = (P[0] ** 3) % p
        if f_b(u, b, p) == u:
            fixed_affine_points += 1
    assert fixed_affine_points == 0, "an affine rational orbit is fixed"

    # Finite F_p roots of N_b - u D_b; none is an affine-orbit coordinate x^3.
    fixed_roots = []
    for u in range(p):
        if u == (-b) % p:
            continue
        if f_b(u, b, p) == u:
            fixed_roots.append(u)
    for u in fixed_roots:
        assert u not in u_to_orbit, "finite fixed root lifts to E(F_p)"
        in_factor = (
            u % p == 0
            or (u + 4 * b) % p == 0
            or (7 * u * u - 4 * b * u + 16 * b * b) % p == 0
        )
        assert in_factor, "fixed root does not satisfy claimed factorization"
    expected_root_count = 4 if p > 7 else 3
    assert len(fixed_roots) == expected_root_count, (p, fixed_roots)

    # Verify the derivative numerator/pole structure for p > 3.
    # Zeros of the derivative numerator: u=8b (double) and the roots of
    # q(u)=u^2+20bu-8b^2 (simple, possibly over F_{p^2}). The pole u=-b
    # is ramified of index 3.
    assert (64 + 160 - 8) * b * b % p != 0  # q(8b)=216 b^2 != 0 for p>3
    assert (729 * pow(b, 4, p)) % p != 0  # N(-b)=729 b^4 != 0 for p>3
    q_disc = ((20 * b) ** 2 - 4 * 1 * (-8 * b * b)) % p
    assert q_disc == (3 * (12 * b) ** 2) % p  # 432 b^2 = 3*(12b)^2
    assert legendre(q_disc, p) == legendre(3, p)
    q_roots = [u for u in range(p) if (u * u + 20 * b * u - 8 * b * b) % p == 0]
    assert len(q_roots) == (2 if legendre(3, p) == 1 else 0)
    assert (8 * b) % p not in q_roots

    return {
        "p": p,
        "b": b,
        "r": N,
        "G6_orbits": len(orbits),
        "fixed_finite_roots": fixed_roots,
        "fixed_affine_points": fixed_affine_points,
    }


def main():
    symbolic_checks()
    # Small primes p = 1 mod 6, including the p = 7 degenerate-leading-coefficient edge.
    primes = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127]
    curves = []
    for p in primes:
        if p % 3 != 1:
            continue
        for b in range(1, p):
            N = count_points_j0(p, b)
            if is_prime(N) and N > 7:
                curves.append(audit_curve(p, b))
                break
        else:
            raise AssertionError(f"no prime-order j=0 curve found for p={p}")
    summary = {
        "ok": True,
        "symbolic_identities": 4,
        "curves_audited": len(curves),
        "primes": [c["p"] for c in curves],
        "all_r_prime_gt_7": all(is_prime(c["r"]) and c["r"] > 7 for c in curves),
        "total_G6_orbits": sum(c["G6_orbits"] for c in curves),
        "all_fixed_affine_points_zero": all(c["fixed_affine_points"] == 0 for c in curves),
        "all_fixed_roots_lift": False,
    }
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
