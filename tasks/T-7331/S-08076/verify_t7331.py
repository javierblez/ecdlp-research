#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-7331 (J0-Fermat-Hessian.1).

For the first 15 primes p == 1 (mod 3) in [19, 250] and c = 1:
  * Enumerate all projective points on the Fermat cubic
        F: U^3 + V^3 + W^3 = 0
    via the two affine charts W = 1 and (W = 0, V = 1).
  * Enumerate all projective points on the Weierstrass cubic
        E: Y^2 Z = X^3 - 432 c^6 Z^3
    (equivalently O plus affine points y^2 = x^3 - 432 c^6).
  * Apply the forward map
        Phi(U:V:W) = (-12 c^2 W : 36 c^3 (U - V) : U + V),
    check that every image satisfies the Weierstrass equation, and check
    that Phi is an exact bijection F(F_p) -> E(F_p) (same finite counts,
    full image equals E(F_p), no collisions).
  * Check the flex locus UVW = 0 on F has 9 points and maps bijectively
    onto the 9-point 3-torsion subgroup E[3] = {P : [3]P = O}.
  * Verify the exact projective infinity/flex bookkeeping: there are 3
    flexes with W = 0, mapping to the 3 points of E[3] with X = 0
    (namely O and the two points (0, +/-12 c^3 sqrt(-3))); exactly ONE
    projective point of F satisfies U + V = 0, namely (1 : -1 : 0), and
    it is the unique preimage of O under Phi.

The final stdout line is exactly {"ok": true}; diagnostics go to stderr.
"""

import json
import math
import sys


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_1_mod_3_in_range(lo: int = 19, hi: int = 250, count: int = 15):
    out = [p for p in range(lo, hi + 1) if p % 3 == 1 and is_prime(p)]
    assert len(out) >= count
    return out[:count]


def canon(P, p: int):
    """Canonical representative of a projective point over F_p."""
    X, Y, Z = P
    X %= p
    Y %= p
    Z %= p
    if X:
        inv = pow(X, -1, p)
        return (1, Y * inv % p, Z * inv % p)
    if Y:
        inv = pow(Y, -1, p)
        return (0, 1, Z * inv % p)
    if Z:
        return (0, 0, 1)
    raise ValueError("zero projective triple")


def fermat_points(p: int):
    """All projective points of U^3 + V^3 + W^3 = 0 over F_p."""
    pts = []
    cubes = [pow(u, 3, p) for u in range(p)]
    # Chart W = 1.
    for U in range(p):
        cu = cubes[U]
        for V in range(p):
            if (cu + cubes[V] + 1) % p == 0:
                pts.append((U, V, 1))
    # Line at infinity W = 0, chart V = 1.
    for U in range(p):
        if (cubes[U] + 1) % p == 0:
            pts.append((U, 1, 0))
    return pts


def forward(U: int, V: int, W: int, p: int, c: int = 1):
    """Phi(U:V:W) = (-12 c^2 W : 36 c^3 (U - V) : U + V) over F_p."""
    c2 = c * c % p
    c3 = c2 * c % p
    return ((-12 * c2 * W) % p, (36 * c3 * (U - V)) % p, (U + V) % p)


def e_affine_points(p: int, c: int = 1):
    """All affine F_p-points of y^2 = x^3 - 432 c^6."""
    b = (-432 * pow(c, 6, p)) % p
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            pts.append((x, 0))
        else:
            # p is odd; rhs is a nonzero square iff rhs^((p-1)/2) == 1.
            if pow(rhs, (p - 1) // 2, p) == 1:
                # p == 1 (mod 3) is odd, so sqrt via Tonelli-Shanks.
                y = mod_sqrt(rhs, p)
                pts.append((x, y))
                pts.append((x, (-y) % p))
    return pts


def mod_sqrt(a: int, p: int) -> int:
    """Tonelli-Shanks square root for odd prime p and nonzero square a."""
    a %= p
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    # Write p - 1 = q * 2^s with q odd.
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def ec_add(P, Q, p: int):
    """Affine short-Weierstrass addition on y^2 = x^3 + b; None is O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) % p * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def torsion_3(p: int, c: int = 1):
    """All E[3] points as (None for O) or (x, y); checks closure [3]P = O."""
    aff = e_affine_points(p, c)
    out = []
    for P in aff:
        P2 = ec_add(P, P, p)
        P3 = ec_add(P2, P, p)
        if P3 is None:
            out.append(P)
    # Sanity: O is in E[3] by definition, and every 3-torsion point negates
    # inside the same set.
    out_set = set(out)
    for P in list(out_set):
        assert ec_neg(P, p) in out_set
    return out


def tonelli_check(a: int, p: int, y: int) -> bool:
    return (y * y - a) % p == 0


def verify_prime(p: int, c: int = 1):
    b = (-432 * pow(c, 6, p)) % p
    ferm = fermat_points(p)
    ferm_set = set(ferm)
    assert len(ferm) == len(ferm_set)

    # Forward images are canonical projective points on E.
    images = []
    images_on_curve = 0
    for U, V, W in ferm:
        X, Y, Z = forward(U, V, W, p, c)
        # Projective Weierstrass equation Y^2 Z = X^3 - 432 c^6 Z^3.
        if (Y * Y * Z - (pow(X, 3, p) + b * pow(Z, 3, p))) % p == 0:
            images_on_curve += 1
        images.append(canon((X, Y, Z), p))
    image_set = set(images)

    # Full point set of E in canonical projective coordinates.
    e_aff = e_affine_points(p, c)
    e_set = {canon((x, y, 1), p) for x, y in e_aff}
    e_set.add(canon((0, 1, 0), p))
    assert len(e_set) == len(e_aff) + 1

    bijective = (
        images_on_curve == len(ferm)
        and len(image_set) == len(ferm)
        and image_set == e_set
        and len(ferm) == len(e_aff) + 1
    )

    # Flex locus on F: UVW = 0 (the Hessian of U^3+V^3+W^3 is 216*U*V*W).
    flexes = [(U, V, W) for U, V, W in ferm if (U * V * W) % p == 0]
    flex_images = [canon(forward(U, V, W, p, c), p) for U, V, W in flexes]
    flex_image_set = set(flex_images)

    torsion = torsion_3(p, c)
    torsion_set = {canon((x, y, 1), p) for x, y in torsion}
    torsion_set.add(canon((0, 1, 0), p))

    flex_bijection = (
        len(flexes) == 9
        and len(torsion_set) == 9
        and len(flex_image_set) == 9
        and flex_image_set == torsion_set
    )

    # Three flexes at infinity W = 0 map onto the X = 0 part of E[3].
    infinity_flexes = [(U, V, W) for U, V, W in flexes if W == 0]
    inf_images = {canon(forward(U, V, W, p, c), p) for U, V, W in infinity_flexes}
    x0_torsion = {P for P in torsion_set if P[0] == 0}
    infinity_flex_bijection = (
        len(infinity_flexes) == 3
        and len(inf_images) == 3
        and inf_images == x0_torsion
        and len(x0_torsion) == 3
    )

    # Unique projective point of F with U + V = 0, mapping to O = (0:1:0).
    uplusv_zero = [(U, V, W) for U, V, W in ferm if (U + V) % p == 0]
    o_point = canon((0, 1, 0), p)
    o_preimages = [
        (U, V, W) for (U, V, W), im in zip(ferm, images) if im == o_point
    ]
    unique_uplusv_zero_to_O = (
        len(uplusv_zero) == 1
        and uplusv_zero[0] == ((-1) % p, 1, 0)
        and canon(forward(*uplusv_zero[0], p, c), p) == o_point
        and len(o_preimages) == 1
    )

    ok = (
        bijective
        and flex_bijection
        and infinity_flex_bijection
        and unique_uplusv_zero_to_O
    )
    row = {
        "p": p,
        "fermat": len(ferm),
        "E": len(e_aff) + 1,
        "on_curve": images_on_curve,
        "distinct_images": len(image_set),
        "bijection": bijective,
        "flexes": len(flexes),
        "E3": len(torsion_set),
        "flex_to_E3": flex_bijection,
        "inf_flexes": len(infinity_flexes),
        "inf_flex_to_E3_X0": infinity_flex_bijection,
        "u_plus_v_zero": len(uplusv_zero),
        "unique_preimage_O": len(o_preimages) == 1,
        "unique_u_plus_v_zero_to_O": unique_uplusv_zero_to_O,
    }
    return ok, row


def main() -> int:
    primes = primes_1_mod_3_in_range()
    assert len(primes) == 15
    all_ok = True
    rows = []
    for p in primes:
        ok, row = verify_prime(p, 1)
        all_ok = all_ok and ok
        rows.append(row)
        print(
            "p={p:3d} |F|={fermat:3d} |E|={E:3d} on_curve={on_curve:3d} "
            "distinct={distinct_images:3d} bij={bijection} flex={flexes} "
            "E[3]={E3} flex~E3={flex_to_E3} infFlex={inf_flexes} "
            "inf~E3[X=0]={inf_flex_to_E3_X0} #{u_plus_v_zero}_U+V=0={u_plus_v_zero} "
            "unique_O_preimage={unique_preimage_O} "
            "u+v0->O={unique_u_plus_v_zero_to_O}".format(**row),
            file=sys.stderr,
        )
    summary = {
        "ok": all_ok,
        "primes": primes,
        "curves": len(rows),
        "bijections": sum(r["bijection"] for r in rows),
        "flex_to_E3": sum(r["flex_to_E3"] for r in rows),
        "inf_flex_to_E3_X0": sum(r["inf_flex_to_E3_X0"] for r in rows),
        "unique_u_plus_v_zero_to_O": sum(r["unique_u_plus_v_zero_to_O"] for r in rows),
        "total_fermat_points": sum(r["fermat"] for r in rows),
        "total_E_points": sum(r["E"] for r in rows),
        "note": "Exactly one projective point has U+V=0, namely (1:-1:0); the three flexes with W=0 map bijectively to the three X=0 points of E[3] (O and two affine points), and all nine flexes map bijectively to E[3].",
    }
    print(json.dumps(summary, sort_keys=True), file=sys.stderr)
    print(json.dumps({"ok": all_ok}))
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
