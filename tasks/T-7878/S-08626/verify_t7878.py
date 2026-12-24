#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-7878 (J0-Twisted-Hessian.1 / R905).

Cross-checks over prime fields F_p (p == 1 mod 3):
  1. Birational isomorphism (U^3 + V^3 + a*W^3 = 0) <-> (Y^2*Z = X^3 - 432*a^2*Z^3)
     and exact 72*a round-trip projective scaling in both directions.
  2. Joye-Quisquater twisted-Hessian doubling preserves the cubic and matches
     affine short-Weierstrass elliptic-curve doubling [2]P on every point.
  3. Negation (U, V, W) -> (V, U, W) maps to (X, -Y, Z) and commutes with doubling
     up to overall projective sign -1: double(V, U, W) == (-V3, -U3, -W3).
  4. CM action (U, V, W) -> (U, V, omega*W) (omega^2 + omega + 1 == 0 mod p)
     preserves the cubic, maps to (omega*X, Y, Z), and commutes strictly with doubling.
  5. Neutral point O = (1, -1, 0) and rational 3-torsion points (1, -omega, 0), (1, -omega^2, 0).
"""
import json


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def find_omega(p: int) -> int:
    for g in range(2, p):
        w = pow(g, (p - 1) // 3, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            return w
    raise ValueError(f"No cube root of unity mod {p}")


def to_weierstrass(a: int, U: int, V: int, W: int, p: int):
    return ((-12 * a * W) % p, (36 * a * (U - V)) % p, (U + V) % p)


def from_weierstrass(a: int, X: int, Y: int, Z: int, p: int):
    return ((36 * a * Z + Y) % p, (36 * a * Z - Y) % p, (-6 * X) % p)


def hessian_double(a: int, U: int, V: int, W: int, p: int):
    u3 = pow(U, 3, p)
    v3 = pow(V, 3, p)
    aw3 = (a * pow(W, 3, p)) % p
    return (
        (V * (aw3 - u3)) % p,
        (U * (v3 - aw3)) % p,
        (W * (u3 - v3)) % p,
    )


def proj_eq(P, Q, p: int) -> bool:
    x1, y1, z1 = P
    x2, y2, z2 = Q
    return (
        (x1 * y2 - y1 * x2) % p == 0
        and (x1 * z2 - z1 * x2) % p == 0
        and (y1 * z2 - z1 * y2) % p == 0
        and any(c % p != 0 for c in P)
        and any(c % p != 0 for c in Q)
    )


def weierstrass_affine_double(x: int, y: int, b: int, p: int):
    if y % p == 0:
        return None
    lam = (3 * x * x * pow(2 * y, -1, p)) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    return (x2, y2)


def main() -> None:
    primes = [13, 19, 31, 37, 43, 61, 67, 73, 97, 103]
    assert all(is_prime(p) and p % 3 == 1 for p in primes)

    curves_tested = 0
    points_tested = 0
    map_checks = 0
    roundtrip_checks = 0
    double_curve_checks = 0
    double_weierstrass_checks = 0
    neg_checks = 0
    neg_comm_checks = 0
    cm_checks = 0
    cm_comm_checks = 0
    torsion_checks = 0
    violations = 0

    for p in primes:
        omega = find_omega(p)
        assert (omega * omega + omega + 1) % p == 0
        # Test 3 distinct nonzero parameters a mod p (both cubic and non-cubic)
        a_values = [1, 2, (p - 1) // 2]
        for a in a_values:
            a %= p
            if a == 0:
                continue
            curves_tested += 1
            b = (-432 * a * a) % p

            # Neutral point O = (1, -1, 0) and 3-torsion (1, -omega, 0), (1, -omega^2, 0)
            O_pt = (1, (p - 1) % p, 0)
            assert (pow(O_pt[0], 3, p) + pow(O_pt[1], 3, p) + a * pow(O_pt[2], 3, p)) % p == 0
            assert to_weierstrass(a, *O_pt, p) == (0, (72 * a) % p, 0)
            assert hessian_double(a, *O_pt, p) == O_pt
            for w_pow in (omega, (omega * omega) % p):
                T = (1, (-w_pow) % p, 0)
                assert (pow(T[0], 3, p) + pow(T[1], 3, p)) % p == 0
                Tw = to_weierstrass(a, *T, p)
                assert Tw[0] == 0 and Tw[2] != 0
                dT = hessian_double(a, *T, p)
                # [2]T == -T = (-w_pow, 1, 0) ~ (w_pow, -1, 0) for T=(1, -w_pow, 0)
                assert proj_eq(dT, (T[1], T[0], T[2]), p)
                torsion_checks += 1

            # Enumerate projective points on U^3 + V^3 + a*W^3 = 0 with W = 1 (plus W = 0)
            pts = [O_pt, (1, (-omega) % p, 0), (1, (-omega * omega) % p, 0)]
            cube_map = {}
            for v in range(p):
                cube_map.setdefault(pow(v, 3, p), []).append(v)
            for u in range(p):
                rhs = (-pow(u, 3, p) - a) % p
                for v in cube_map.get(rhs, []):
                    pts.append((u, v, 1))

            for U, V, W in pts:
                points_tested += 1
                if (pow(U, 3, p) + pow(V, 3, p) + a * pow(W, 3, p)) % p != 0:
                    violations += 1
                    continue

                # 1. Birational map + round-trip scaling by 72*a
                X, Y, Z = to_weierstrass(a, U, V, W, p)
                if (Y * Y * Z - (pow(X, 3, p) + b * pow(Z, 3, p))) % p != 0:
                    violations += 1
                map_checks += 1

                U2, V2, W2 = from_weierstrass(a, X, Y, Z, p)
                s = (72 * a) % p
                if (U2, V2, W2) != ((s * U) % p, (s * V) % p, (s * W) % p):
                    violations += 1
                X2, Y2, Z2 = to_weierstrass(a, U2, V2, W2, p)
                if (X2, Y2, Z2) != ((s * X) % p, (s * Y) % p, (s * Z) % p):
                    violations += 1
                roundtrip_checks += 1

                # 2. Joye-Quisquater doubling preserves curve & matches affine Weierstrass [2]P
                U3, V3, W3 = hessian_double(a, U, V, W, p)
                if (pow(U3, 3, p) + pow(V3, 3, p) + a * pow(W3, 3, p)) % p != 0:
                    violations += 1
                double_curve_checks += 1

                if Z != 0:
                    z_inv = pow(Z, -1, p)
                    ax, ay = (X * z_inv) % p, (Y * z_inv) % p
                    aff2 = weierstrass_affine_double(ax, ay, b, p)
                    dX, dY, dZ = to_weierstrass(a, U3, V3, W3, p)
                    if aff2 is None:
                        # 2-torsion point: [2]P = O = (0, *, 0)
                        if not (dX == 0 and dZ == 0 and dY != 0):
                            violations += 1
                    else:
                        if dZ == 0:
                            violations += 1
                        else:
                            dz_inv = pow(dZ, -1, p)
                            if ((dX * dz_inv) % p, (dY * dz_inv) % p) != aff2:
                                violations += 1
                    double_weierstrass_checks += 1

                # 3. Negation (U, V, W) -> (V, U, W) and exact -1 sign equivariance of doubling
                nX, nY, nZ = to_weierstrass(a, V, U, W, p)
                if (nX, nY, nZ) != (X, (-Y) % p, Z):
                    violations += 1
                neg_checks += 1

                dn = hessian_double(a, V, U, W, p)
                if dn != ((-V3) % p, (-U3) % p, (-W3) % p):
                    violations += 1
                neg_comm_checks += 1

                # 4. CM action (U, V, W) -> (U, V, omega*W)
                cW = (omega * W) % p
                if (pow(U, 3, p) + pow(V, 3, p) + a * pow(cW, 3, p)) % p != 0:
                    violations += 1
                cX, cY, cZ = to_weierstrass(a, U, V, cW, p)
                if (cX, cY, cZ) != ((omega * X) % p, Y, Z):
                    violations += 1
                cm_checks += 1

                dc = hessian_double(a, U, V, cW, p)
                if dc != (U3, V3, (omega * W3) % p):
                    violations += 1
                cm_comm_checks += 1

    result = {
        "task": "T-7878",
        "primes_tested": len(primes),
        "curves_tested": curves_tested,
        "points_tested": points_tested,
        "map_checks": map_checks,
        "roundtrip_checks": roundtrip_checks,
        "double_curve_checks": double_curve_checks,
        "double_weierstrass_checks": double_weierstrass_checks,
        "neg_checks": neg_checks,
        "neg_comm_checks": neg_comm_checks,
        "cm_checks": cm_checks,
        "cm_comm_checks": cm_comm_checks,
        "torsion_checks": torsion_checks,
        "violations": violations,
        "all_passed": violations == 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    assert violations == 0, f"Found {violations} violations"


if __name__ == "__main__":
    main()
