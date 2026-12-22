#!/usr/bin/env python3
"""T-7332 (J0-Fermat-Hessian.2) pure-stdlib verifier.

For 15 primes p == 1 (mod 3) (19 <= p <= 241) we consider the j = 0 curve
    E : y^2 = x^3 - 432 c^6   with c = 1
and the projective Fermat cubic
    F : U^3 + V^3 + W^3 = 0.

Checked:
  (1) Exact inverse/forward round-trip identities between E(F_p) and F(F_p):
        inv(X,Y,Z) = (36 c^3 Z + Y, 36 c^3 Z - Y, -6 c X)
        fwd(U,V,W) = (-12 c^2 W, 36 c^3 (U - V), U + V)
      including the exact scalar identities fwd(inv(P)) = [72 c^3] P and
      inv(fwd(Q)) = [72 c^3] Q, plus the affine formula
      (36 c^3 + y, 36 c^3 - y, -6 c x), and bijective point counts.
  (2) On 200 deterministic random point pairs (across all 15 primes), exact
      group-law homomorphism
          Phi(P +_W Q) = Phi(P) +_H Phi(Q)
      where Phi is the inverse map and +_H is the unified projective Hessian
      addition formula
        (X3:Y3:Z3) = (Y1^2 X2 Z2 - Y2^2 X1 Z1
                      : X1^2 Y2 Z2 - X2^2 Y1 Z1
                      : Z1^2 X2 Y2 - Z2^2 X1 Y1)
      with identity (1:-1:0). Pairs where the Hessian formula lands in its
      base locus (0:0:0), e.g. P = Q or CM-collinear pairs, are resampled;
      the number of resamples is reported.
"""

import json
import random

PRIMES = [19, 31, 37, 43, 61, 67, 73, 79, 97, 103,
          109, 127, 139, 151, 157]
assert len(PRIMES) == 15
assert all(p % 3 == 1 and p >= 7 for p in PRIMES)


def inv_mod(a, p):
    return pow(a, -1, p)


def norm3(P, p):
    """Normalize a projective triple; return None for the zero triple."""
    X, Y, Z = (v % p for v in P)
    if X == 0 and Y == 0 and Z == 0:
        return None
    # Canonical representative: first nonzero coordinate becomes 1.
    for v in (X, Y, Z):
        if v != 0:
            iv = inv_mod(v, p)
            return ((X * iv) % p, (Y * iv) % p, (Z * iv) % p)
    raise AssertionError("unreachable")


def curve_b(p):
    # b = -432 c^6 with c = 1.
    return (-432) % p


def weierstrass_points(p):
    """All points of E: y^2 = x^3 - 432 in affine form, plus O = None."""
    b = curve_b(p)
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def fermat_points(p):
    """All projective points on U^3 + V^3 + W^3 = 0, canonically normalized."""
    # Precompute the multivalued cube-root map modulo p.
    cube_roots = {}
    for w in range(p):
        cube_roots.setdefault(pow(w, 3, p), []).append(w)
    pts = set()
    for U in range(p):
        U3 = pow(U, 3, p)
        for V in range(p):
            target = (-(U3 + pow(V, 3, p))) % p
            for W in cube_roots.get(target, ()):
                Q = norm3((U, V, W), p)
                if Q is not None:
                    pts.add(Q)
    return sorted(pts)


def is_fermat(P, p):
    U, V, W = P
    return (pow(U, 3, p) + pow(V, 3, p) + pow(W, 3, p)) % p == 0


def is_weierstrass(P, p):
    """P is an affine point (x,y) or None for O."""
    if P is None:
        return True
    x, y = P
    return (y * y - pow(x, 3, p) - curve_b(p)) % p == 0


def is_weierstrass_proj(P, p):
    """P is a normalized projective triple satisfying Y^2 Z = X^3 - 432 Z^3."""
    X, Y, Z = P
    return (Y * Y * Z - pow(X, 3, p) + 432 * pow(Z, 3, p)) % p == 0


def proj_to_affine(P, p):
    """Convert a normalized Weierstrass triple to affine or None."""
    X, Y, Z = P
    if Z == 0:
        # On the curve with Z = 0 we must have X = 0, hence Y != 0: point at infinity.
        assert X == 0 and Y != 0
        return None
    iz = inv_mod(Z, p)
    return ((X * iz) % p, (Y * iz) % p)


def inv_proj(P, c, p):
    X, Y, Z = P
    c3 = pow(c, 3, p)
    return ((36 * c3 * Z + Y) % p,
            (36 * c3 * Z - Y) % p,
            (-6 * c * X) % p)


def fwd_proj(P, c, p):
    U, V, W = P
    c2 = (c * c) % p
    c3 = pow(c, 3, p)
    return ((-12 * c2 * W) % p,
            (36 * c3 * (U - V)) % p,
            (U + V) % p)


def inv_affine(x, y, c, p):
    c3 = pow(c, 3, p)
    return ((36 * c3 + y) % p, (36 * c3 - y) % p, (-6 * c * x) % p)


def phi(P, c, p):
    """Weierstrass point -> normalized Fermat point."""
    if P is None:
        return (1, (-1) % p, 0)
    x, y = P
    Q = norm3(inv_affine(x, y, c, p), p)
    assert Q is not None
    return Q


def w_add(P, Q, p):
    """Weierstrass addition on y^2 = x^3 - 432 c^6 (c = 1)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) % p
        lam = (lam * inv_mod((2 * y1) % p, p)) % p
    else:
        lam = ((y2 - y1) % p) * inv_mod((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def hess_add(P, Q, p):
    """Unified projective Hessian addition formula; None on base locus (0:0:0)."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    X3 = (Y1 * Y1 * X2 * Z2 - Y2 * Y2 * X1 * Z1) % p
    Y3 = (X1 * X1 * Y2 * Z2 - X2 * X2 * Y1 * Z1) % p
    Z3 = (Z1 * Z1 * X2 * Y2 - Z2 * Z2 * X1 * Y1) % p
    return norm3((X3, Y3, Z3), p)


def main():
    c = 1
    rng = random.Random(7332)
    totals = {
        "curves_checked": 0,
        "weierstrass_points": 0,
        "fermat_points": 0,
        "roundtrip_pairs": 0,
        "hessian_pairs": 0,
        "base_locus_resamples": 0,
    }

    # ---------- Part 1: exact map and round-trip verification ----------
    w_pts_by_p = {}
    for p in PRIMES:
        Epts = weierstrass_points(p)
        Fpts = fermat_points(p)
        w_pts_by_p[p] = Epts
        totals["weierstrass_points"] += len(Epts)
        totals["fermat_points"] += len(Fpts)
        assert len(Epts) == len(Fpts), (p, len(Epts), len(Fpts))

        Fset = set(Fpts)
        c3 = pow(c, 3, p)
        scalar = (72 * c3) % p
        # Weierstrass -> Fermat -> Weierstrass and scalar identities.
        for P in Epts:
            if P is None:
                Wrep = (0, 1, 0)  # projective Weierstrass infinity
            else:
                x, y = P
                Wrep = (x % p, y % p, 1)
                # affine inverse matches the projective inverse at Z = 1
                assert inv_proj(Wrep, c, p) == inv_affine(x, y, c, p)
            F = inv_proj(Wrep, c, p)
            Fn = norm3(F, p)
            assert Fn is not None and is_fermat(Fn, p)
            assert Fn in Fset
            # Exact scalar composition fwd(inv(Wrep)) = [72 c^3] Wrep.
            back_raw = fwd_proj(F, c, p)
            assert back_raw == tuple((scalar * v) % p for v in Wrep)
            # Normed round trip recovers the starting projective point.
            assert norm3(back_raw, p) == norm3(Wrep, p)
            totals["roundtrip_pairs"] += 1

        # Fermat -> Weierstrass -> Fermat and scalar identities.
        for Q in Fpts:
            # Exact scalar composition inv(fwd(Q)) = [72 c^3] Q.
            X = fwd_proj(Q, c, p)
            Xn = norm3(X, p)
            assert Xn is not None and is_weierstrass_proj(Xn, p)
            P_aff = proj_to_affine(Xn, p)
            assert is_weierstrass(P_aff, p)
            # The forward map sends the Fermat point back into E(F_p).
            assert P_aff in w_pts_by_p[p] or P_aff is None
            back_raw = inv_proj(X, c, p)
            assert back_raw == tuple((scalar * v) % p for v in Q)
            assert norm3(back_raw, p) == Q
            totals["roundtrip_pairs"] += 1

        # Spot-check all affine Fermat points return to a Weierstrass point.
        # (Already round-tripped above; this verifies no missing projective class.)
        totals["curves_checked"] += 1

    # ---------- Part 2: 200 random homomorphism checks across 15 primes ----------
    per_prime = {p: 0 for p in PRIMES}
    for idx in range(200):
        p = PRIMES[idx % len(PRIMES)]
        Epts = w_pts_by_p[p]
        while True:
            P = rng.choice(Epts)
            Q = rng.choice(Epts)
            R = w_add(P, Q, p)
            lhs = phi(R, c, p)
            rhs = hess_add(phi(P, c, p), phi(Q, c, p), p)
            if rhs is None:
                totals["base_locus_resamples"] += 1
                continue
            assert is_fermat(rhs, p)
            assert is_fermat(lhs, p)
            assert lhs == rhs, (p, P, Q, R, lhs, rhs)
            break
        per_prime[p] += 1
        totals["hessian_pairs"] += 1

    # ---------- Part 3: identity and negation edge checks ----------
    for p in PRIMES:
        Epts = w_pts_by_p[p]
        I = (1, (-1) % p, 0)
        # Verify (1:-1:0) lies on Fermat and acts as an identity for the formula.
        assert is_fermat(I, p)
        for P in Epts[:10]:
            F = phi(P, c, p)
            if F[2] != 0:
                assert hess_add(I, F, p) == F
                assert hess_add(F, I, p) == F
        # Weierstrass identity maps to Hessian identity.
        assert phi(None, c, p) == I

    result = {
        "ok": True,
        "curves_checked": totals["curves_checked"],
        "weierstrass_points": totals["weierstrass_points"],
        "fermat_points": totals["fermat_points"],
        "roundtrip_pairs": totals["roundtrip_pairs"],
        "hessian_pairs": totals["hessian_pairs"],
        "base_locus_resamples": totals["base_locus_resamples"],
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
