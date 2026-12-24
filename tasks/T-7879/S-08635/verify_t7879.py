#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7879: twisted-Hessian group law
and birational ECDLP equivalence on BLS12-381 G1.

Constructs the explicit birational map between E: y^2 = x^3 + 4 over the
BLS12-381 base field p and U^3 + V^3 + a W^3 = 0 where a^2 = -4/432 mod p.
Implements Joye-Quisquater doubling and the rotated unified twisted-Hessian
addition law, then checks 200 deterministic points and 50 deterministic
scalars.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Algebraic equivalence /
constant-factor model experiment only; no o(sqrt(r)) claim.
"""
import json
import random


# --- Inline BLS12-381 parameters ---
Z = -0xD201000000010000
R = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
P = ((Z - 1) ** 2 * R) // 3 + Z
GX = 0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB
GY = 0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1
G = (GX, GY)


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def w_on_curve(Pt):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (x * x * x + 4)) % P == 0


def w_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


def w_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def w_mul(k, Pt):
    res = None
    cur = Pt
    while k > 0:
        if k & 1:
            res = w_add(res, cur)
        cur = w_add(cur, cur)
        k >>= 1
    return res


def find_sqrt_neg_three():
    # P mod 4 = 3 so sqrt works via exponent (P+1)/4.
    s = pow((-3) % P, (P + 1) // 4, P)
    assert (s * s + 3) % P == 0
    return s


def find_cube_root_unity():
    for g in range(2, 1000):
        w = pow(g, (P - 1) // 3, P)
        if w != 1 and (w * w + w + 1) % P == 0:
            return w
    raise RuntimeError("cube root unity not found")


A = None
OMEGA = None


def init_params():
    global A, OMEGA
    # a^2 = -4/432 mod P
    val = (-4 * pow(432, -1, P)) % P
    sqrt_minus3 = find_sqrt_neg_three()
    a = (sqrt_minus3 * pow(18, -1, P)) % P
    assert (a * a - val) % P == 0
    assert (-432 * a * a - 4) % P == 0
    assert pow(a, (P - 1) // 3, P) != 1  # non-cube => complete rotated law
    A = a
    OMEGA = find_cube_root_unity()


def w_to_h(Pt):
    """Birational map W=(x,y) -> H=(U,V,W) = (36a+y, 36a-y, -6x)."""
    if Pt is None:
        return (1, -1, 0)
    x, y = Pt
    return ((36 * A + y) % P, (36 * A - y) % P, (-6 * x) % P)


def h_to_w(H):
    """Inverse birational map H=(U,V,W) -> W affine point using
    (X,Y,Z)=(-12aW, 36a(U-V), U+V)."""
    U, V, W = H
    X = (-12 * A * W) % P
    Y = (36 * A * (U - V)) % P
    Z = (U + V) % P
    if Z == 0:
        return None
    invZ = pow(Z, -1, P)
    return ((X * invZ) % P, (Y * invZ) % P)


def h_on_curve(H):
    U, V, W = H
    return (pow(U, 3, P) + pow(V, 3, P) + A * pow(W, 3, P)) % P == 0


def h_double(H):
    """Joye-Quisquater twisted-Hessian doubling."""
    U, V, W = H
    u3 = pow(U, 3, P)
    v3 = pow(V, 3, P)
    aw3 = (A * pow(W, 3, P)) % P
    return (
        (V * (aw3 - u3)) % P,
        (U * (v3 - aw3)) % P,
        (W * (u3 - v3)) % P,
    )


def h_add(H1, H2):
    """Unified rotated twisted-Hessian addition law (complete since a is a
    non-cube).  The standard coordinates are (X,Y,Z) = (W,U,V)."""
    U1, V1, W1 = H1
    U2, V2, W2 = H2
    X1, Y1, Z1 = W1, U1, V1
    X2, Y2, Z2 = W2, U2, V2
    X3 = (Z2 * Z2 * X1 * Z1 - Y1 * Y1 * X2 * Y2) % P
    Y3 = (Y2 * Y2 * Y1 * Z1 - A * X1 * X1 * X2 * Z2) % P
    Z3 = (A * X2 * X2 * X1 * Y1 - Z1 * Z1 * Y2 * Z2) % P
    return (Y3 % P, Z3 % P, X3 % P)


def h_neg(H):
    U, V, W = H
    return (V, U, W)


def proj_eq(H1, H2):
    x1, y1, z1 = H1
    x2, y2, z2 = H2
    return (
        (x1 * y2 - y1 * x2) % P == 0
        and (x1 * z2 - z1 * x2) % P == 0
        and (y1 * z2 - z1 * y2) % P == 0
        and any(c % P != 0 for c in H1)
        and any(c % P != 0 for c in H2)
    )


def h_mul(k, H):
    res = (1, -1, 0)
    cur = H
    while k > 0:
        if k & 1:
            res = h_add(res, cur)
        cur = h_add(cur, cur)
        k >>= 1
    return res


def main():
    init_params()
    violations = 0
    # Parameter certification
    p_is_prime = is_probable_prime(P)
    r_is_prime = is_probable_prime(R)
    g_on_curve = w_on_curve(G)
    rG_is_zero = w_mul(R, G) is None
    if not (p_is_prime and r_is_prime and g_on_curve and rG_is_zero):
        violations += 1
    if not (P.bit_length() == 381 and R.bit_length() == 255):
        violations += 1
    if (OMEGA * OMEGA + OMEGA + 1) % P != 0:
        violations += 1

    # 201 deterministic multiples P_i = [i]G (i=1..201) for 200 test points.
    w_pts = [None]
    cur = G
    for _ in range(201):
        w_pts.append(cur)
        cur = w_add(cur, G)

    roundtrip_checks = 200
    roundtrip_matches = 0
    w_to_h_to_w_matches = 0
    h_to_w_to_h_matches = 0
    addition_checks = 200
    addition_matches = 0
    doubling_checks = 200
    doubling_matches = 0
    jq_double_matches = 0
    unified_self_add_matches = 0
    cm_checks = 200
    cm_matches = 0
    neg_checks = 200
    neg_matches = 0

    H_G = w_to_h(G)
    for i in range(1, 201):
        Wpt = w_pts[i]
        Hpt = w_to_h(Wpt)
        if not h_on_curve(Hpt):
            violations += 1

        # (1) Exact round trips W -> H -> W and H -> W -> H
        Wback = h_to_w(Hpt)
        if Wback == Wpt:
            w_to_h_to_w_matches += 1
        else:
            violations += 1
        Hback = w_to_h(Wback)
        if Hback == Hpt:
            h_to_w_to_h_matches += 1
        else:
            violations += 1
        if Wback == Wpt and Hback == Hpt:
            roundtrip_matches += 1

        # (2a) Addition homomorphism: P_i + G = P_{i+1}
        Wsum = w_pts[i + 1]
        Hsum_expected = w_to_h(Wsum)
        Hsum_got = h_add(Hpt, H_G)
        if proj_eq(Hsum_got, Hsum_expected):
            addition_matches += 1
        else:
            violations += 1

        # (2b) Doubling homomorphism: Joye formula and unified self-add
        W2 = w_add(Wpt, Wpt)
        H2_expected = w_to_h(W2)
        H2_jq = h_double(Hpt)
        H2_add = h_add(Hpt, Hpt)
        if proj_eq(H2_jq, H2_expected):
            jq_double_matches += 1
        else:
            violations += 1
        if proj_eq(H2_add, H2_expected):
            unified_self_add_matches += 1
        else:
            violations += 1
        if proj_eq(H2_jq, H2_expected) and proj_eq(H2_add, H2_expected):
            doubling_matches += 1

        # (3) CM action and negation
        x, y = Wpt
        Pcm = ((OMEGA * x) % P, y)
        Hcm = w_to_h(Pcm)
        U, V, Wc = Hpt
        if w_on_curve(Pcm) and Hcm == (U, V, (OMEGA * Wc) % P):
            cm_matches += 1
        else:
            violations += 1
        Pneg = (x, (-y) % P)
        Hneg = w_to_h(Pneg)
        if Hneg == h_neg(Hpt):
            neg_matches += 1
        else:
            violations += 1

    # (3b) 50 deterministic random scalars k in [1, r-1]
    rng = random.Random(78792026)
    scalar_checks = 50
    scalar_matches = 0
    scalar_inverses_ok = 0
    for _ in range(scalar_checks):
        k = rng.randrange(1, R)
        Wk = w_mul(k, G)
        Hk_expected = w_to_h(Wk)
        Hk_got = h_mul(k, H_G)
        if proj_eq(Hk_got, Hk_expected):
            scalar_matches += 1
        else:
            violations += 1
        # Also check negative scalar relation via [k](-G); ensures group law sign
        Wneg_k = w_mul(k, w_neg(G))
        Hneg_k = h_mul(k, w_to_h(w_neg(G)))
        if proj_eq(Hneg_k, w_to_h(Wneg_k)):
            scalar_inverses_ok += 1
        else:
            violations += 1

    out = {
        "ok": violations == 0 and roundtrip_matches == roundtrip_checks
        and addition_matches == addition_checks
        and doubling_matches == doubling_checks
        and scalar_matches == scalar_checks
        and cm_matches == cm_checks and neg_matches == neg_checks,
        "violations": violations,
        "p_bits": P.bit_length(),
        "r_bits": R.bit_length(),
        "bls12_381_parameters_inline": True,
        "p_prime_verified": p_is_prime,
        "r_prime_verified": r_is_prime,
        "g_on_curve_verified": g_on_curve,
        "rG_is_infinity_verified": rG_is_zero,
        "a_squared_relation_verified": (-432 * A * A - 4) % P == 0,
        "a_is_non_cube_complete_law": pow(A, (P - 1) // 3, P) != 1,
        "omega_verified": (OMEGA * OMEGA + OMEGA + 1) % P == 0,
        "points_tested": 200,
        "roundtrip_checks": roundtrip_checks,
        "roundtrip_matches": roundtrip_matches,
        "w_to_h_to_w_matches": w_to_h_to_w_matches,
        "h_to_w_to_h_matches": h_to_w_to_h_matches,
        "addition_hom_checks": addition_checks,
        "addition_hom_matches": addition_matches,
        "doubling_hom_checks": doubling_checks,
        "doubling_hom_matches": doubling_matches,
        "jq_doubling_matches": jq_double_matches,
        "unified_self_add_matches": unified_self_add_matches,
        "scalar_checks": scalar_checks,
        "scalar_matches": scalar_matches,
        "scalar_neg_matches": scalar_inverses_ok,
        "cm_checks": cm_checks,
        "cm_matches": cm_matches,
        "neg_checks": neg_checks,
        "neg_matches": neg_matches,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7879 twisted-Hessian BLS12-381: roundtrip={roundtrip_matches}/{roundtrip_checks}, "
        f"add={addition_matches}/{addition_checks}, dbl={doubling_matches}/{doubling_checks}, "
        f"scalar={scalar_matches}/{scalar_checks}, cm={cm_matches}/{cm_checks}, "
        f"neg={neg_matches}/{neg_checks}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
