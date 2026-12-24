#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8185 (ECDLP.R389J0.H2):
KSS18 group-order factorization P(x) + 21 - 3*T(x) = (x^2 + 5*x + 7)*R(x),
exact G1 cofactor h1(x) = (343/21)*(x^2 + 5*x + 7), and point-order annihilation
[h1 * r] P = O on concrete KSS18 prime curves E : y^2 = x^3 + b.

Verifies:
1. Polynomial identity H2 across 401 integer seeds x in [-200, 200] plus mod-21
   integrality (x = 21*k - 7) and 3 | r(x) obstruction (x = 21*k + 7).
2. Two concrete KSS18 prime curves inline:
   - KSS18-82: x = -1750, b = 3  (82-bit prime p, 57-bit prime r, h1 = 49878031)
   - KSS18-81: x = -1540, b = 22 (81-bit prime p, 56-bit prime r, h1 = 38610481)
   On both curves:
   - Certifies primality of p and r, exact p + 1 - t = h1 * r, exact Cornacchia
     j = 0 norm 28*P(x) - 3*T(x)^2 = (5*x^4 + 14*x^3 + 94*x + 259)^2, and exact
     embedding degree k = 18 (r | Phi_18(p) and p^d != 1 mod r for d in {1,2,3,6,9}).
   - Samples 25 deterministic on-curve points per curve (50 total) and checks:
     * genuinely unreduced binary scalar multiplication [h1 * r] P = O and [h1*r - 1] P = -P;
     * cofactor clearing Q = [h1] P lies in G1 = E[r] with unreduced [r] Q = O and [r - 1] Q = -Q
       for every nontrivial Q != O.
"""

import hashlib
import json


def kss18_P(x):
    return (
        x**8 + 5 * x**7 + 7 * x**6 + 37 * x**5 + 188 * x**4
        + 259 * x**3 + 343 * x**2 + 1763 * x + 2401
    )


def kss18_T(x):
    return x**4 + 16 * x + 7


def kss18_R(x):
    return x**6 + 37 * x**3 + 343


def kss18_Y(x):
    return 5 * x**4 + 14 * x**3 + 94 * x + 259


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_on_curve(pt, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def jac_dbl_j0(pt, p):
    X1, Y1, Z1 = pt
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0)
    A = (X1 * X1) % p
    B = (Y1 * Y1) % p
    C = (B * B) % p
    D = (4 * X1 * B) % p
    E = (3 * A) % p
    F = (E * E) % p
    X3 = (F - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = (2 * Y1 * Z1) % p
    return (X3, Y3, Z3)


def jac_add(p1, p2, p):
    X1, Y1, Z1 = p1
    X2, Y2, Z2 = p2
    if Z1 == 0:
        return p2
    if Z2 == 0:
        return p1
    Z1Z1 = (Z1 * Z1) % p
    Z2Z2 = (Z2 * Z2) % p
    U1 = (X1 * Z2Z2) % p
    U2 = (X2 * Z1Z1) % p
    S1 = (Y1 * Z2 % p * Z2Z2) % p
    S2 = (Y2 * Z1 % p * Z1Z1) % p
    if U1 == U2:
        if S1 == S2:
            return jac_dbl_j0(p1, p)
        return (1, 1, 0)
    H = (U2 - U1) % p
    I = ((2 * H) * (2 * H)) % p
    J = (H * I) % p
    r = (2 * (S2 - S1)) % p
    V = (U1 * I) % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * S1 * J) % p
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H) % p
    return (X3, Y3, Z3)


def jac_to_affine(pt, p):
    X, Y, Z = pt
    if Z == 0:
        return None
    invZ = pow(Z, p - 2, p)
    invZ2 = (invZ * invZ) % p
    invZ3 = (invZ2 * invZ) % p
    return ((X * invZ2) % p, (Y * invZ3) % p)


def smul_unreduced(k, pt, p):
    """Unreduced binary Jacobian scalar multiplication (never reduces k)."""
    assert k >= 0
    acc = (1, 1, 0)
    cur = (pt[0], pt[1], 1)
    n = k
    while n > 0:
        if n & 1:
            acc = jac_add(acc, cur, p)
        cur = jac_dbl_j0(cur, p)
        n >>= 1
    return jac_to_affine(acc, p)


def verify_kss18_curve(label, x_seed, b_coeff, n_points):
    Pval = kss18_P(x_seed)
    Tval = kss18_T(x_seed)
    Rval = kss18_R(x_seed)
    Yval = kss18_Y(x_seed)
    assert Pval % 21 == 0 and Tval % 7 == 0 and Rval % 343 == 0
    assert 28 * Pval - 3 * Tval * Tval == Yval * Yval
    assert Pval + 21 - 3 * Tval == (x_seed * x_seed + 5 * x_seed + 7) * Rval

    p = Pval // 21
    t = Tval // 7
    r = Rval // 343
    assert is_prime(p) and is_prime(r)
    assert (x_seed * x_seed + 5 * x_seed + 7) % 3 == 0
    h1 = 49 * ((x_seed * x_seed + 5 * x_seed + 7) // 3)
    assert 21 * h1 == 343 * (x_seed * x_seed + 5 * x_seed + 7)
    N = p + 1 - t
    assert N == h1 * r

    # Verify exact embedding degree k = 18: Phi_18(p) = p^6 - p^3 + 1 = 0 mod r,
    # and p^d != 1 mod r for every proper divisor d of 18.
    p3 = pow(p, 3, r)
    p6 = (p3 * p3) % r
    assert (p6 - p3 + 1) % r == 0
    assert pow(p, 18, r) == 1
    for d in (1, 2, 3, 6, 9):
        assert pow(p, d, r) != 1

    # Sample n_points deterministic affine points on E_b(F_p)
    points_ok = 0
    nontrivial_g1_ok = 0
    ctr = 0
    while points_ok < n_points:
        dig = hashlib.sha256(f"T-8185-{label}-{ctr}".encode()).digest()
        ctr += 1
        px = int.from_bytes(dig, "big") % p
        y = sqrt_mod((pow(px, 3, p) + b_coeff) % p, p)
        if y is None or y == 0:
            continue
        pt = (px, y)
        assert ec_on_curve(pt, b_coeff, p)
        # Unreduced full group-order annihilation [h1 * r]P = O and [h1*r - 1]P = -P
        assert smul_unreduced(N, pt, p) is None
        assert smul_unreduced(N - 1, pt, p) == ec_neg(pt, p)
        # Cofactor clearing Q = [h1]P into prime-order subgroup G1 = E[r]
        Q = smul_unreduced(h1, pt, p)
        if Q is not None:
            assert ec_on_curve(Q, b_coeff, p)
            assert smul_unreduced(r, Q, p) is None
            assert smul_unreduced(r - 1, Q, p) == ec_neg(Q, p)
            nontrivial_g1_ok += 1
        points_ok += 1

    return {
        "p_str": str(p),
        "r_str": str(r),
        "t_str": str(t),
        "h1": h1,
        "p_bits": p.bit_length(),
        "r_bits": r.bit_length(),
        "points_annihilated": points_ok,
        "nontrivial_g1_points": nontrivial_g1_ok,
    }


def main():
    # 1. Polynomial H2 identity sweep + mod-21 integrality checks
    poly_checks = 0
    for x in range(-200, 201):
        assert kss18_P(x) + 21 - 3 * kss18_T(x) == (x * x + 5 * x + 7) * kss18_R(x)
        poly_checks += 1
    mod21_ok = 0
    for k in range(-50, 51):
        x14 = 21 * k - 7
        assert kss18_P(x14) % 21 == 0 and kss18_T(x14) % 7 == 0
        assert kss18_R(x14) % 343 == 0 and (x14 * x14 + 5 * x14 + 7) % 3 == 0
        x7 = 21 * k + 7
        assert kss18_R(x7) % 1029 == 0
        mod21_ok += 1

    # 2. Verify two concrete KSS18 prime curves (25 points each = 50 total)
    c1 = verify_kss18_curve("KSS18-82", -1750, 3, 25)
    c2 = verify_kss18_curve("KSS18-81", -1540, 22, 25)

    result = {
        "task_id": "T-8185",
        "theorem": "ECDLP.R389J0.H2",
        "poly_h2_checks_ok": poly_checks,
        "mod21_integrality_checks_ok": mod21_ok,
        "kss18_82_seed": -1750,
        "kss18_82_b": 3,
        "kss18_82_p": c1["p_str"],
        "kss18_82_r": c1["r_str"],
        "kss18_82_h1": c1["h1"],
        "kss18_82_p_bits": c1["p_bits"],
        "kss18_82_r_bits": c1["r_bits"],
        "kss18_82_points_h1rP_eq_O": c1["points_annihilated"],
        "kss18_82_nontrivial_g1_rQ_eq_O": c1["nontrivial_g1_points"],
        "kss18_81_seed": -1540,
        "kss18_81_b": 22,
        "kss18_81_p": c2["p_str"],
        "kss18_81_r": c2["r_str"],
        "kss18_81_h1": c2["h1"],
        "kss18_81_p_bits": c2["p_bits"],
        "kss18_81_r_bits": c2["r_bits"],
        "kss18_81_points_h1rP_eq_O": c2["points_annihilated"],
        "kss18_81_nontrivial_g1_rQ_eq_O": c2["nontrivial_g1_points"],
        "embedding_degree_18_verified_curves": 2,
        "total_points_annihilated": c1["points_annihilated"] + c2["points_annihilated"],
        "violations": 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
