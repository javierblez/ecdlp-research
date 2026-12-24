#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8165 (ECDLP.R355.H1):
RFC 9380 Simplified SWU master identity g(t * x1) = t^3 * g(x1) on NIST P-256 (a = -3, Z = -10).

Verifies:
1. Exact FIPS 186-4 NIST P-256 parameters (p, a = -3 mod p, b, prime order r, G)
   and RFC 9380 Section 8.2 constant Z = -10 mod p:
   - p % 4 == 3, Z is a non-square mod p, exceptional point g(b / (Z * a)) is a square mod p,
   - G on curve and genuinely unreduced binary Jacobian [r]G = O and [r - 1]G = -G.
2. Across 50 deterministic random non-exceptional inputs u in F_p:
   - Exact linear relation a * (t^2 + t) * x1 = -b * (t^2 + t + 1) (mod p) for t = Z * u^2;
   - Exact H1 master identity g(t * x1) = t^3 * g(x1) (mod p) and g(x2) = Z * (Z*u^3)^2 * g(x1);
   - Opposite Legendre symbols legendre(g(x1)) * legendre(g(x2)) == -1 (exact branch exclusivity);
   - Mapped point (x, y) lies on NIST P-256, matches RFC 9380 sign convention sgn0(y) == sgn0(u),
     and satisfies unreduced [r]P = O.
3. Also verifies the RFC 9380 exceptional input u = 0 maps cleanly to a valid NIST P-256 point
   with x = b / (Z * a) mod p.
"""

import hashlib
import json

P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = (P - 3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
Z = (P - 10) % P


def g_eval(x):
    return (pow(x, 3, P) + A * x + B) % P


def on_p256(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - g_eval(x)) % P == 0


def legendre(a):
    a %= P
    if a == 0:
        return 0
    v = pow(a, (P - 1) // 2, P)
    return 1 if v == 1 else -1


def sqrt_p3mod4(a):
    a %= P
    y = pow(a, (P + 1) // 4, P)
    if (y * y - a) % P == 0:
        return y
    return None


def sgn0(x):
    return x & 1


def jac_dbl(pt):
    X1, Y1, Z1 = pt
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0)
    # a = -3 Jacobian doubling (3M + 5S)
    delta = (Z1 * Z1) % P
    gamma = (Y1 * Y1) % P
    beta = (X1 * gamma) % P
    alpha = (3 * ((X1 - delta) % P) * ((X1 + delta) % P)) % P
    X3 = (alpha * alpha - 8 * beta) % P
    Z3 = (((Y1 + Z1) * (Y1 + Z1)) - gamma - delta) % P
    Y3 = (alpha * (4 * beta - X3) - 8 * gamma * gamma) % P
    return (X3, Y3, Z3)


def jac_add(p1, p2):
    X1, Y1, Z1 = p1
    X2, Y2, Z2 = p2
    if Z1 == 0:
        return p2
    if Z2 == 0:
        return p1
    Z1Z1 = (Z1 * Z1) % P
    Z2Z2 = (Z2 * Z2) % P
    U1 = (X1 * Z2Z2) % P
    U2 = (X2 * Z1Z1) % P
    S1 = (Y1 * Z2 % P * Z2Z2) % P
    S2 = (Y2 * Z1 % P * Z1Z1) % P
    if U1 == U2:
        if S1 == S2:
            return jac_dbl(p1)
        return (1, 1, 0)
    H = (U2 - U1) % P
    I = ((2 * H) * (2 * H)) % P
    J = (H * I) % P
    r = (2 * (S2 - S1)) % P
    V = (U1 * I) % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * S1 * J) % P
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H) % P
    return (X3, Y3, Z3)


def jac_to_affine(pt):
    X, Y, Z_ = pt
    if Z_ == 0:
        return None
    invZ = pow(Z_, P - 2, P)
    invZ2 = (invZ * invZ) % P
    invZ3 = (invZ2 * invZ) % P
    return ((X * invZ2) % P, (Y * invZ3) % P)


def smul_unreduced(k, pt):
    """Unreduced binary Jacobian scalar multiplication (never reduces k mod R)."""
    assert k >= 0
    acc = (1, 1, 0)
    cur = (pt[0], pt[1], 1)
    n = k
    while n > 0:
        if n & 1:
            acc = jac_add(acc, cur)
        cur = jac_dbl(cur)
        n >>= 1
    return jac_to_affine(acc)


def map_to_curve_simple_swu(u):
    """RFC 9380 Section 6.6.2 Simplified SWU map for NIST P-256."""
    u %= P
    invA = pow(A, P - 2, P)
    t = (Z * u * u) % P
    denom = (t * t + t) % P
    if denom == 0:
        x1 = (B * pow((Z * A) % P, P - 2, P)) % P
        gx1 = g_eval(x1)
        y = sqrt_p3mod4(gx1)
        assert y is not None
        if sgn0(u) != sgn0(y):
            y = (-y) % P
        return (x1, y), {"exceptional": True, "branch": 1, "t": t, "x1": x1, "x2": None}

    x1 = ((-B * invA) % P * (1 + pow(denom, P - 2, P))) % P
    x2 = (t * x1) % P
    gx1 = g_eval(x1)
    gx2 = g_eval(x2)
    y1 = sqrt_p3mod4(gx1)
    if y1 is not None:
        x, y, branch = x1, y1, 1
    else:
        y2 = sqrt_p3mod4(gx2)
        assert y2 is not None
        x, y, branch = x2, y2, 2
    if sgn0(u) != sgn0(y):
        y = (-y) % P
    return (x, y), {
        "exceptional": False,
        "branch": branch,
        "t": t,
        "x1": x1,
        "x2": x2,
        "gx1": gx1,
        "gx2": gx2,
    }


def main():
    G = (GX, GY)
    assert P % 4 == 3
    assert legendre(Z) == -1
    assert on_p256(G)
    rG = smul_unreduced(R, G)
    rm1G = smul_unreduced(R - 1, G)
    assert rG is None
    assert rm1G == (GX, (-GY) % P)

    # Verify RFC 9380 exceptional point u = 0
    exc_pt, exc_meta = map_to_curve_simple_swu(0)
    assert exc_meta["exceptional"] is True
    assert on_p256(exc_pt)
    assert smul_unreduced(R, exc_pt) is None

    n_tests = 50
    lin_rel_ok = 0
    h1_master_ok = 0
    twist_ratio_ok = 0
    opposite_legendre_ok = 0
    on_curve_ok = 0
    sgn0_ok = 0
    order_r_ok = 0
    branch1_count = 0
    branch2_count = 0

    for idx in range(n_tests):
        dig = hashlib.sha256(f"T-8165-P256-SWU-{idx}".encode()).digest()
        u = (int.from_bytes(dig, "big") % (P - 1)) + 1
        t = (Z * u * u) % P
        assert (t * t + t) % P != 0

        pt, meta = map_to_curve_simple_swu(u)
        assert not meta["exceptional"]
        x1, x2, gx1, gx2 = meta["x1"], meta["x2"], meta["gx1"], meta["gx2"]

        # Check linear relation a*(t^2 + t)*x1 == -b*(t^2 + t + 1) mod p
        lhs_lin = (A * (t * t + t) % P * x1) % P
        rhs_lin = (-B * (t * t + t + 1)) % P
        assert lhs_lin == rhs_lin
        lin_rel_ok += 1

        # Check H1 master identity g(t*x1) == t^3 * g(x1) mod p
        assert gx2 == (pow(t, 3, P) * gx1) % P
        h1_master_ok += 1

        # Check non-square twist ratio g(x2) == Z * (Z*u^3)^2 * g(x1) mod p
        zu3 = (Z * pow(u, 3, P)) % P
        assert gx2 == (Z * zu3 * zu3 % P * gx1) % P
        twist_ratio_ok += 1

        # Check opposite Legendre symbols (exact branch exclusivity)
        leg1 = legendre(gx1)
        leg2 = legendre(gx2)
        assert leg1 * leg2 == -1
        opposite_legendre_ok += 1

        # Check output point on NIST P-256, sign convention, and unreduced [r]P = O
        assert on_p256(pt)
        on_curve_ok += 1
        assert sgn0(pt[1]) == sgn0(u)
        sgn0_ok += 1
        assert smul_unreduced(R, pt) is None
        order_r_ok += 1

        if meta["branch"] == 1:
            branch1_count += 1
        else:
            branch2_count += 1

    result = {
        "task_id": "T-8165",
        "theorem": "ECDLP.R355.H1",
        "curve": "NIST-P256",
        "a_mod_p": -3,
        "z_param": -10,
        "p_mod_4": P % 4,
        "z_is_non_square": legendre(Z) == -1,
        "basepoint_on_curve": on_p256(G),
        "unreduced_rG_eq_O": rG is None,
        "unreduced_rm1G_eq_negG": rm1G == (GX, (-GY) % P),
        "exceptional_u0_on_curve": on_p256(exc_pt),
        "inputs_tested": n_tests,
        "linear_relation_ok": lin_rel_ok,
        "h1_master_identity_ok": h1_master_ok,
        "twist_ratio_ok": twist_ratio_ok,
        "opposite_legendre_ok": opposite_legendre_ok,
        "mapped_points_on_curve_ok": on_curve_ok,
        "sgn0_match_ok": sgn0_ok,
        "mapped_points_unreduced_rP_O": order_r_ok,
        "branch1_selected": branch1_count,
        "branch2_selected": branch2_count,
        "violations": 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
