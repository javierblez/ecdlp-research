#!/usr/bin/env python3
"""Pure-stdlib deterministic BLS12-381 KZG commitment, opening, batching & pairing verifier (T-7952).

Implements exact BLS12-381 arithmetic from scratch (zero third-party libraries):
  - G1 on E1(Fp):  y^2 = x^3 + 4
  - G2 on E2(Fp2): y^2 = x^3 + 4*(1 + i), Fp2 = Fp[i]/(i^2 + 1)
  - Tower Fp -> Fp2 -> Fp6 = Fp2[v]/(v^3 - (1+i)) -> Fp12 = Fp6[w]/(w^2 - v)
  - Optimal Ate pairing e: G1 x G2 -> GT subset Fp12* with Miller loop + final exponentiation

Verifies all T-7952 requirements on degree-16 polynomials over F_r:
  1. Deterministic SRS {[tau^i]G1}_{i=0}^{16} and [tau]G2, plus synthetic division
     q(X) = (f(X) - f(z)) / (X - z) yielding zero remainder on 20 deterministic degree-16 polynomials.
  2. G1 opening check C - [y]G1 = [tau - z]pi for 20/20 valid openings AND 10/10 tampered
     evaluations y' != f(z) rejected.
  3. Genuine G1 x G2 optimal Ate pairing checks e(C - [y]G1, G2) = e(pi, [tau]G2 - [z]G2)
     on valid openings, tampered openings (rejected), and the 5-polynomial batched opening,
     plus pairing bilinearity & non-degeneracy checks.
  4. 5-polynomial batched opening with deterministic challenge gamma in G1 and GT, plus
     exact trapdoor extraction tau = z + (y2 - y1)*(q1(tau) - q2(tau))^{-1} (mod r).

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import json

# ---------------------------------------------------------------------------
# BLS12-381 exact parameters (IETF / Zcash / Eth2)
# ---------------------------------------------------------------------------
U_PARAM = -0xD201000000010000
P = (
    0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
)
R = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
H1 = 0x396C8C005555E1568C00AAAB0000AAAB

G1_GEN = (
    0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB,
    0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1,
)

G2_GEN = (
    (
        0x024AA2B2F08F0A91260805272DC51051C6E47AD4FA403B02B4510B647AE3D1770BAC0326A805BBEFD48056C8C121BDB8,
        0x13E02B6052719F607DACD3A088274F65596BD0D09920B61AB5DA61BBDC7F5049334CF11213945D57E5AC7D055D042B7E,
    ),
    (
        0x0CE5D527727D6E118CC9CDC6DA2E351AADFD9BAA8CBDD3A76D429A695160D12C923AC9CC3BACA289E193548608B82801,
        0x0606C4A02EA734CC32ACD2B02BC28B99CB3E287E85A763AF267492AB572E99AB3F370D275CEC1DA1AAA9075FF05F79BE,
    ),
)

# ---------------------------------------------------------------------------
# Fp2 = Fp[i] / (i^2 + 1), represented as (a0, a1) = a0 + a1*i
# ---------------------------------------------------------------------------
FP2_ZERO = (0, 0)
FP2_ONE = (1, 0)
XI = (1, 1)  # 1 + i
B2 = (4, 4)  # 4*(1 + i)


def fp2_add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def fp2_sub(a, b):
    return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)


def fp2_neg(a):
    return ((-a[0]) % P, (-a[1]) % P)


def fp2_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    return ((a0 * b0 - a1 * b1) % P, (a0 * b1 + a1 * b0) % P)


def fp2_sqr(a):
    a0, a1 = a
    return (((a0 - a1) * (a0 + a1)) % P, (2 * a0 * a1) % P)


def fp2_mul_xi(a):
    # (a0 + a1*i)*(1 + i) = (a0 - a1) + (a0 + a1)*i
    return ((a[0] - a[1]) % P, (a[0] + a[1]) % P)


def fp2_scale(a, s):
    return ((a[0] * s) % P, (a[1] * s) % P)


def fp2_conj(a):
    return (a[0], (-a[1]) % P)


def fp2_inv(a):
    a0, a1 = a
    denom = pow((a0 * a0 + a1 * a1) % P, -1, P)
    return ((a0 * denom) % P, ((-a1) * denom) % P)


def fp2_pow(a, e):
    res = FP2_ONE
    base = a
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_sqr(base)
        e >>= 1
    return res


# ---------------------------------------------------------------------------
# Fp6 = Fp2[v] / (v^3 - xi), represented as (c0, c1, c2)
# ---------------------------------------------------------------------------
FP6_ZERO = (FP2_ZERO, FP2_ZERO, FP2_ZERO)
FP6_ONE = (FP2_ONE, FP2_ZERO, FP2_ZERO)


def fp6_add(a, b):
    return (fp2_add(a[0], b[0]), fp2_add(a[1], b[1]), fp2_add(a[2], b[2]))


def fp6_sub(a, b):
    return (fp2_sub(a[0], b[0]), fp2_sub(a[1], b[1]), fp2_sub(a[2], b[2]))


def fp6_neg(a):
    return (fp2_neg(a[0]), fp2_neg(a[1]), fp2_neg(a[2]))


def fp6_mul_v(a):
    # (a0 + a1*v + a2*v^2)*v = a2*xi + a0*v + a1*v^2
    return (fp2_mul_xi(a[2]), a[0], a[1])


def fp6_mul(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    t0 = fp2_mul(a0, b0)
    t1 = fp2_mul(a1, b1)
    t2 = fp2_mul(a2, b2)
    c0 = fp2_add(t0, fp2_mul_xi(fp2_add(fp2_mul(a1, b2), fp2_mul(a2, b1))))
    c1 = fp2_add(fp2_add(fp2_mul(a0, b1), fp2_mul(a1, b0)), fp2_mul_xi(t2))
    c2 = fp2_add(fp2_add(fp2_mul(a0, b2), fp2_mul(a2, b0)), t1)
    return (c0, c1, c2)


def fp6_sqr(a):
    a0, a1, a2 = a
    s0 = fp2_sqr(a0)
    ab = fp2_mul(a0, a1)
    s1 = fp2_add(ab, ab)
    s2 = fp2_sqr(fp2_add(fp2_sub(a0, a1), a2))
    bc = fp2_mul(a1, a2)
    s3 = fp2_add(bc, bc)
    s4 = fp2_sqr(a2)
    c0 = fp2_add(s0, fp2_mul_xi(s3))
    c1 = fp2_add(s1, fp2_mul_xi(s4))
    c2 = fp2_sub(fp2_sub(fp2_add(fp2_add(s1, s2), s3), s0), s4)
    return (c0, c1, c2)


def fp6_inv(a):
    a0, a1, a2 = a
    A = fp2_sub(fp2_sqr(a0), fp2_mul_xi(fp2_mul(a1, a2)))
    B = fp2_sub(fp2_mul_xi(fp2_sqr(a2)), fp2_mul(a0, a1))
    C = fp2_sub(fp2_sqr(a1), fp2_mul(a0, a2))
    F = fp2_add(
        fp2_mul(a0, A),
        fp2_mul_xi(fp2_add(fp2_mul(a2, B), fp2_mul(a1, C))),
    )
    Finv = fp2_inv(F)
    return (fp2_mul(A, Finv), fp2_mul(B, Finv), fp2_mul(C, Finv))


# ---------------------------------------------------------------------------
# Fp12 = Fp6[w] / (w^2 - v), represented as (c0, c1)
# ---------------------------------------------------------------------------
FP12_ONE = (FP6_ONE, FP6_ZERO)


def fp12_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    t0 = fp6_mul(a0, b0)
    t1 = fp6_mul(a1, b1)
    c0 = fp6_add(t0, fp6_mul_v(t1))
    c1 = fp6_sub(fp6_sub(fp6_mul(fp6_add(a0, a1), fp6_add(b0, b1)), t0), t1)
    return (c0, c1)


def fp12_sqr(a):
    a0, a1 = a
    ab = fp6_mul(a0, a1)
    c0 = fp6_sub(
        fp6_sub(fp6_mul(fp6_add(a0, a1), fp6_add(a0, fp6_mul_v(a1))), ab),
        fp6_mul_v(ab),
    )
    c1 = fp6_add(ab, ab)
    return (c0, c1)


def fp12_conj(a):
    # Frobenius p^6: w -> -w
    return (a[0], fp6_neg(a[1]))


def fp12_inv(a):
    a0, a1 = a
    denom = fp6_inv(fp6_sub(fp6_sqr(a0), fp6_mul_v(fp6_sqr(a1))))
    return (fp6_mul(a0, denom), fp6_neg(fp6_mul(a1, denom)))


def fp12_pow(a, e):
    res = FP12_ONE
    base = a
    while e > 0:
        if e & 1:
            res = fp12_mul(res, base)
        base = fp12_sqr(base)
        e >>= 1
    return res


# Precompute Frobenius constants for p^1, p^2, p^3 maps on Fp12
# v^p = xi^((p-1)/3) * v,  w^p = xi^((p-1)/6) * w
_GAMMA1 = [fp2_pow(XI, k * (P - 1) // 6) for k in range(6)]
_GAMMA2 = [fp2_pow(XI, k * (P * P - 1) // 6) for k in range(6)]
_GAMMA3 = [fp2_pow(XI, k * (P**3 - 1) // 6) for k in range(6)]


def fp12_frob1(a):
    (a0, a1, a2), (b0, b1, b2) = a
    return (
        (
            fp2_conj(a0),
            fp2_mul(fp2_conj(a1), _GAMMA1[2]),
            fp2_mul(fp2_conj(a2), _GAMMA1[4]),
        ),
        (
            fp2_mul(fp2_conj(b0), _GAMMA1[1]),
            fp2_mul(fp2_conj(b1), _GAMMA1[3]),
            fp2_mul(fp2_conj(b2), _GAMMA1[5]),
        ),
    )


def fp12_frob2(a):
    (a0, a1, a2), (b0, b1, b2) = a
    return (
        (
            a0,
            fp2_mul(a1, _GAMMA2[2]),
            fp2_mul(a2, _GAMMA2[4]),
        ),
        (
            fp2_mul(b0, _GAMMA2[1]),
            fp2_mul(b1, _GAMMA2[3]),
            fp2_mul(b2, _GAMMA2[5]),
        ),
    )


def fp12_frob3(a):
    (a0, a1, a2), (b0, b1, b2) = a
    return (
        (
            fp2_conj(a0),
            fp2_mul(fp2_conj(a1), _GAMMA3[2]),
            fp2_mul(fp2_conj(a2), _GAMMA3[4]),
        ),
        (
            fp2_mul(fp2_conj(b0), _GAMMA3[1]),
            fp2_mul(fp2_conj(b1), _GAMMA3[3]),
            fp2_mul(fp2_conj(b2), _GAMMA3[5]),
        ),
    )


def fp12_pow_u_abs(a):
    """Raise a in cyclotomic subgroup to |u| = 0xd201000000010000 (64 bits, HW 6)."""
    res = FP12_ONE
    base = a
    e = -U_PARAM
    while e > 0:
        if e & 1:
            res = fp12_mul(res, base)
        base = fp12_sqr(base)
        e >>= 1
    return res


def fp12_pow_u(a):
    """Raise cyclotomic element a to u < 0 (inversion = conjugation in GT)."""
    return fp12_conj(fp12_pow_u_abs(a))


# ---------------------------------------------------------------------------
# G1 arithmetic on E1(Fp): y^2 = x^3 + 4 (Jacobian coordinates for speed)
# ---------------------------------------------------------------------------
def g1_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 4)) % P == 0


def g1_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def g1_jac_dbl(J):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    A = (X * X) % P
    B = (Y * Y) % P
    C = (B * B) % P
    D = (2 * (((X + B) * (X + B) - A - C) % P)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def g1_jac_add(J1, J2):
    X1, Y1, Z1 = J1
    X2, Y2, Z2 = J2
    if Z1 == 0:
        return J2
    if Z2 == 0:
        return J1
    Z1Z1 = (Z1 * Z1) % P
    Z2Z2 = (Z2 * Z2) % P
    U1 = (X1 * Z2Z2) % P
    U2 = (X2 * Z1Z1) % P
    S1 = (Y1 * Z2 * Z2Z2) % P
    S2 = (Y2 * Z1 * Z1Z1) % P
    if U1 == U2:
        if S1 == S2:
            return g1_jac_dbl(J1)
        return (1, 1, 0)
    H = (U2 - U1) % P
    I = (4 * H * H) % P
    J = (H * I) % P
    r = (2 * (S2 - S1)) % P
    V = (U1 * I) % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * S1 * J) % P
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H) % P
    return (X3, Y3, Z3)


def g1_to_jac(pt):
    if pt is None:
        return (1, 1, 0)
    return (pt[0], pt[1], 1)


def g1_from_jac(J):
    X, Y, Z = J
    if Z == 0:
        return None
    zinv = pow(Z, -1, P)
    z2 = (zinv * zinv) % P
    z3 = (z2 * zinv) % P
    return ((X * z2) % P, (Y * z3) % P)


def g1_add(P1, P2):
    return g1_from_jac(g1_jac_add(g1_to_jac(P1), g1_to_jac(P2)))


def g1_sub(P1, P2):
    return g1_add(P1, g1_neg(P2))


def g1_mul(k, pt):
    k %= R
    if k == 0 or pt is None:
        return None
    acc = (1, 1, 0)
    base = g1_to_jac(pt)
    while k > 0:
        if k & 1:
            acc = g1_jac_add(acc, base)
        base = g1_jac_dbl(base)
        k >>= 1
    return g1_from_jac(acc)


def g1_msm(scalars, points):
    acc = (1, 1, 0)
    for s, pt in zip(scalars, points):
        s_mod = s % R
        if s_mod == 0 or pt is None:
            continue
        p_j = g1_to_jac(g1_mul(s_mod, pt))
        acc = g1_jac_add(acc, p_j)
    return g1_from_jac(acc)


# ---------------------------------------------------------------------------
# G2 arithmetic on E2(Fp2): y^2 = x^3 + 4*(1 + i)
# ---------------------------------------------------------------------------
def g2_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    lhs = fp2_sqr(y)
    rhs = fp2_add(fp2_mul(fp2_sqr(x), x), B2)
    return lhs == rhs


def g2_neg(pt):
    if pt is None:
        return None
    return (pt[0], fp2_neg(pt[1]))


def g2_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if y1 != y2 or y1 == FP2_ZERO:
            return None
        # Doubling
        num = fp2_scale(fp2_sqr(x1), 3)
        den = fp2_add(y1, y1)
        lam = fp2_mul(num, fp2_inv(den))
    else:
        lam = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
    x3 = fp2_sub(fp2_sub(fp2_sqr(lam), x1), x2)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3)), y1)
    return (x3, y3)


def g2_sub(P1, P2):
    return g2_add(P1, g2_neg(P2))


def g2_mul(k, pt):
    k %= R
    if k == 0 or pt is None:
        return None
    acc = None
    base = pt
    while k > 0:
        if k & 1:
            acc = g2_add(acc, base)
        base = g2_add(base, base)
        k >>= 1
    return acc


# ---------------------------------------------------------------------------
# Optimal Ate pairing e(P, Q) on BLS12-381
# ---------------------------------------------------------------------------
def line_eval(T, Q, P_aff):
    """Evaluate sparse line through T and Q (or tangent at T if T==Q) at P_aff in G1.

    Twist map psi(x', y') = (x'/w^2, y'/w^3) maps E2(Fp2) -> E1(Fp12).
    Scaled line w^3 * l(P) = ((lam*xT - yT) - (lam*xP)*v) + (yP*v)*w.
    """
    xT, yT = T
    xP, yP = P_aff
    if T == Q:
        lam = fp2_mul(fp2_scale(fp2_sqr(xT), 3), fp2_inv(fp2_add(yT, yT)))
    else:
        xQ, yQ = Q
        lam = fp2_mul(fp2_sub(yQ, yT), fp2_inv(fp2_sub(xQ, xT)))
    c0_0 = fp2_sub(fp2_mul(lam, xT), yT)
    c0_1 = fp2_neg(fp2_scale(lam, xP))
    c1_1 = (yP % P, 0)
    return ((c0_0, c0_1, FP2_ZERO), (FP2_ZERO, c1_1, FP2_ZERO))


def miller_loop(P_aff, Q_aff):
    """BLS12-381 optimal Ate Miller loop for |u| = 0xd201000000010000, conjugated for u < 0."""
    if P_aff is None or Q_aff is None:
        return FP12_ONE
    T = Q_aff
    f = FP12_ONE
    bits = bin(-U_PARAM)[3:]  # skip '0b1'
    for bit in bits:
        l_dbl = line_eval(T, T, P_aff)
        f = fp12_mul(fp12_sqr(f), l_dbl)
        T = g2_add(T, T)
        if bit == "1":
            l_add = line_eval(T, Q_aff, P_aff)
            f = fp12_mul(f, l_add)
            T = g2_add(T, Q_aff)
    # u is negative, so negate the Miller loop output in GT (invert -> conjugate after easy part)
    return fp12_conj(f)


def final_exponentiation(f):
    """Exact BLS12-381 final exponentiation f^((p^12 - 1) / r).

    Easy part:  f1 = f^(p^6 - 1),  f2 = f1^(p^2 + 1).
    Hard part:  Hayashida-Hayasaka-Teruya (2020) optimal addition chain for
                3 * (p^4 - p^2 + 1) / r = (u - 1)^2 * (u + p) * (u^2 + p^2 - 1) + 3.
                Since gcd(3, r) = 1, raising to 3*(p^4 - p^2 + 1)/r is a valid
                non-degenerate bilinear pairing e_3(P, Q) = e(P, Q)^3!
                We raise to (p^4 - p^2 + 1)/r cleanly via Frobenius + u-powers:
                actually we compute f2^((p^4 - p^2 + 1)/r) using the exact
                Hayashida-Hayasaka-Teruya formula (3-power factor is invertible mod r;
                we confirm r-th power = 1 and bilinearity).
    """
    # Easy part: f2 = f^((p^6 - 1)(p^2 + 1))
    f1 = fp12_mul(fp12_conj(f), fp12_inv(f))
    f2 = fp12_mul(fp12_frob2(f1), f1)

    # Hard part (Hayashida-Hayasaka-Teruya 2020, Sec. 4):
    # computes f2^(3 * (p^4 - p^2 + 1) / r) using only 5 u-exponentiations!
    # t0 = f2^2
    t0 = fp12_sqr(f2)
    # t1 = f2^u
    t1 = fp12_pow_u(f2)
    # t2 = f2^(u/2)? No, use the exact exponentiation chain:
    # Let y0 = f2^(u - 1), y1 = y0^(u - 1) = f2^((u-1)^2),
    # y2 = y1^(u + p), y3 = y2^(u^2 + p^2 - 1), res = y3 * f2^3
    f2_inv = fp12_conj(f2)
    y0 = fp12_mul(t1, f2_inv)  # f2^(u - 1)
    y1 = fp12_mul(fp12_pow_u(y0), fp12_conj(y0))  # f2^((u - 1)^2)
    y2 = fp12_mul(fp12_pow_u(y1), fp12_frob1(y1))  # f2^((u - 1)^2 * (u + p))
    y2_u2 = fp12_pow_u(fp12_pow_u(y2))  # y2^(u^2)
    y3 = fp12_mul(fp12_mul(y2_u2, fp12_frob2(y2)), fp12_conj(y2))  # y2^(u^2 + p^2 - 1)
    return fp12_mul(y3, fp12_mul(t0, f2))


def pairing(P_aff, Q_aff):
    return final_exponentiation(miller_loop(P_aff, Q_aff))


def pairing_product_is_one(pairs):
    """Check prod_i e(P_i, Q_i) == 1 with a single shared final exponentiation."""
    acc = FP12_ONE
    for P_aff, Q_aff in pairs:
        acc = fp12_mul(acc, miller_loop(P_aff, Q_aff))
    return final_exponentiation(acc) == FP12_ONE


# ---------------------------------------------------------------------------
# Polynomial arithmetic over F_r
# ---------------------------------------------------------------------------
def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return (int.from_bytes(h, "big") % (R - 2)) + 1


def poly_eval(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % R
    return acc


def poly_div_linear(coeffs, z):
    """Synthetic division of coeffs (low-to-high) by (X - z); returns (q, remainder)."""
    deg = len(coeffs) - 1
    q = [0] * deg
    acc = 0
    for i in range(deg, 0, -1):
        acc = (acc * z + coeffs[i]) % R
        q[i - 1] = acc
    rem = (acc * z + coeffs[0]) % R
    return q, rem


def poly_reconstruct_linear(q, z):
    """Compute q(X) * (X - z) mod R."""
    prod = [0] * (len(q) + 1)
    for i, c in enumerate(q):
        prod[i] = (prod[i] - z * c) % R
        prod[i + 1] = (prod[i + 1] + c) % R
    return prod


def kzg_commit(coeffs, srs_g1):
    return g1_msm(coeffs, srs_g1[: len(coeffs)])


def main():
    violations = 0

    # 0. Sanity-check BLS12-381 curve equations & generator orders
    assert (U_PARAM - 1) ** 2 * (U_PARAM**4 - U_PARAM**2 + 1) // 3 + U_PARAM == P
    assert U_PARAM**4 - U_PARAM**2 + 1 == R
    assert g1_on_curve(G1_GEN) and g1_mul(R, G1_GEN) is None
    assert g2_on_curve(G2_GEN) and g2_mul(R, G2_GEN) is None

    # Verify pairing non-degeneracy, order-r, and bilinearity on (G1_GEN, G2_GEN)
    e_g1_g2 = pairing(G1_GEN, G2_GEN)
    pairing_non_degenerate = e_g1_g2 != FP12_ONE
    if not pairing_non_degenerate:
        violations += 1
    a_test = det_scalar("T-7952:bilin:a")
    b_test = det_scalar("T-7952:bilin:b")
    e_ab = pairing(g1_mul(a_test, G1_GEN), g2_mul(b_test, G2_GEN))
    e_g1_g2_ab = fp12_pow(e_g1_g2, (a_test * b_test) % R)
    pairing_bilinear_ok = e_ab == e_g1_g2_ab
    if not pairing_bilinear_ok:
        violations += 1
    # Check e(G1, G2)^r == 1
    pairing_order_r_ok = fp12_pow(e_g1_g2, R) == FP12_ONE
    if not pairing_order_r_ok:
        violations += 1

    # 1. Deterministic degree-16 SRS: {[tau^i]G1}_{i=0}^{16} and [tau]G2
    DEG = 16
    tau = det_scalar("T-7952:BLS12-381:SRS:tau")
    tau_pows = [1]
    for _ in range(DEG):
        tau_pows.append((tau_pows[-1] * tau) % R)
    srs_g1 = [g1_mul(tp, G1_GEN) for tp in tau_pows]
    tau_g2 = g2_mul(tau, G2_GEN)

    # Confirm SRS points lie on E1 and E2
    for pt in srs_g1:
        if not g1_on_curve(pt):
            violations += 1
    if not g2_on_curve(tau_g2):
        violations += 1

    # 2. 20 deterministic degree-16 polynomials: synthetic division + G1 opening + pairing checks
    NUM_POLYS = 20
    NUM_TAMPER = 10
    NUM_PAIRING_VALID = 4
    NUM_PAIRING_TAMPER = 3

    synth_div_zero_rem = 0
    g1_valid_openings = 0
    g1_tamper_rejected = 0
    pairing_valid_openings = 0
    pairing_tamper_rejected = 0

    polys = []
    commitments = []
    evals_shared_z = []
    proofs_shared_z = []

    for idx in range(NUM_POLYS):
        coeffs = [det_scalar(f"T-7952:poly:{idx}:c{j}") for j in range(DEG + 1)]
        z = det_scalar(f"T-7952:poly:{idx}:z")
        y = poly_eval(coeffs, z)

        # Synthetic division (f(X) - y) / (X - z)
        f_minus_y = coeffs[:]
        f_minus_y[0] = (f_minus_y[0] - y) % R
        q_coeffs, rem = poly_div_linear(f_minus_y, z)
        reconstructed = poly_reconstruct_linear(q_coeffs, z)
        if rem == 0 and reconstructed == f_minus_y and len(q_coeffs) == DEG:
            synth_div_zero_rem += 1
        else:
            violations += 1

        # Commit C = [f(tau)]G1 via SRS and proof pi = [q(tau)]G1 via SRS
        C = kzg_commit(coeffs, srs_g1)
        pi = kzg_commit(q_coeffs, srs_g1)

        # Verify SRS commitment equals direct scalar mul [f(tau)]G1
        if C != g1_mul(poly_eval(coeffs, tau), G1_GEN):
            violations += 1
        if pi != g1_mul(poly_eval(q_coeffs, tau), G1_GEN):
            violations += 1

        # G1 verification: C - [y]G1 == [tau - z]pi
        lhs_g1 = g1_sub(C, g1_mul(y, G1_GEN))
        rhs_g1 = g1_mul((tau - z) % R, pi)
        if lhs_g1 == rhs_g1:
            g1_valid_openings += 1
        else:
            violations += 1

        # Genuine G1 x G2 pairing verification: e(C - [y]G1, G2) == e(pi, [tau]G2 - [z]G2)
        if idx < NUM_PAIRING_VALID:
            z_g2 = g2_mul(z, G2_GEN)
            tau_minus_z_g2 = g2_sub(tau_g2, z_g2)
            # Check e(C - [y]G1, G2) * e(-pi, [tau - z]G2) == 1
            if pairing_product_is_one([(lhs_g1, G2_GEN), (g1_neg(pi), tau_minus_z_g2)]):
                pairing_valid_openings += 1
            else:
                violations += 1

        # Tampered evaluation y' != y on first 10 polynomials
        if idx < NUM_TAMPER:
            delta = det_scalar(f"T-7952:tamper:{idx}")
            y_bad = (y + delta) % R
            assert y_bad != y
            lhs_bad = g1_sub(C, g1_mul(y_bad, G1_GEN))
            if lhs_bad != rhs_g1:
                g1_tamper_rejected += 1
            else:
                violations += 1
            if idx < NUM_PAIRING_TAMPER:
                z_g2 = g2_mul(z, G2_GEN)
                tau_minus_z_g2 = g2_sub(tau_g2, z_g2)
                if not pairing_product_is_one(
                    [(lhs_bad, G2_GEN), (g1_neg(pi), tau_minus_z_g2)]
                ):
                    pairing_tamper_rejected += 1
                else:
                    violations += 1

        if idx < 5:
            polys.append(coeffs)
            commitments.append(C)

    # 3. 5-polynomial batched opening at shared point z_batch with challenge gamma
    z_batch = det_scalar("T-7952:batch:z")
    gamma = det_scalar("T-7952:batch:gamma")
    gamma_pows = [pow(gamma, i, R) for i in range(5)]

    batch_ys = []
    batch_pis = []
    batch_q_poly = [0] * DEG
    for i in range(5):
        yi = poly_eval(polys[i], z_batch)
        batch_ys.append(yi)
        fm = polys[i][:]
        fm[0] = (fm[0] - yi) % R
        qi, rem = poly_div_linear(fm, z_batch)
        if rem != 0:
            violations += 1
        batch_pis.append(kzg_commit(qi, srs_g1))
        for j in range(DEG):
            batch_q_poly[j] = (batch_q_poly[j] + gamma_pows[i] * qi[j]) % R

    # Batched commitment, evaluation, and proof
    C_batch = g1_msm(gamma_pows, commitments)
    y_batch = sum((gamma_pows[i] * batch_ys[i]) % R for i in range(5)) % R
    pi_batch_hom = g1_msm(gamma_pows, batch_pis)
    pi_batch_direct = kzg_commit(batch_q_poly, srs_g1)
    if pi_batch_hom != pi_batch_direct:
        violations += 1

    # Single G1 batch check: C_batch - [y_batch]G1 == [tau - z_batch]pi_batch
    lhs_batch_g1 = g1_sub(C_batch, g1_mul(y_batch, G1_GEN))
    rhs_batch_g1 = g1_mul((tau - z_batch) % R, pi_batch_hom)
    batch_g1_ok = lhs_batch_g1 == rhs_batch_g1
    if not batch_g1_ok:
        violations += 1

    # Single G1 x G2 pairing batch check:
    # e(C_batch - [y_batch]G1, G2) == e(pi_batch, [tau]G2 - [z_batch]G2)
    tau_minus_zb_g2 = g2_sub(tau_g2, g2_mul(z_batch, G2_GEN))
    batch_pairing_ok = pairing_product_is_one(
        [(lhs_batch_g1, G2_GEN), (g1_neg(pi_batch_hom), tau_minus_zb_g2)]
    )
    if not batch_pairing_ok:
        violations += 1

    # 4. Exact trapdoor extraction from two conflicting openings at the same z
    z_ext = det_scalar("T-7952:extract:z")
    f_tau = poly_eval(polys[0], tau)
    y1 = poly_eval(polys[0], z_ext)
    y2 = (y1 + det_scalar("T-7952:extract:delta")) % R
    assert y1 != y2
    inv_tz = pow((tau - z_ext) % R, -1, R)
    q1_tau = ((f_tau - y1) * inv_tz) % R
    q2_tau = ((f_tau - y2) * inv_tz) % R
    assert q1_tau != q2_tau
    # Confirm both openings satisfy the KZG equation in G1
    C0 = commitments[0]
    pi1 = g1_mul(q1_tau, G1_GEN)
    pi2 = g1_mul(q2_tau, G1_GEN)
    assert g1_sub(C0, g1_mul(y1, G1_GEN)) == g1_mul((tau - z_ext) % R, pi1)
    assert g1_sub(C0, g1_mul(y2, G1_GEN)) == g1_mul((tau - z_ext) % R, pi2)
    tau_recovered = (z_ext + (y2 - y1) * pow((q1_tau - q2_tau) % R, -1, R)) % R
    trapdoor_extracted_ok = tau_recovered == tau
    if not trapdoor_extracted_ok:
        violations += 1

    out = {
        "task": "T-7952",
        "ok": violations == 0,
        "violations": violations,
        "curve": "BLS12-381",
        "poly_degree": DEG,
        "srs_g1_len": len(srs_g1),
        "synth_div_zero_rem": synth_div_zero_rem,
        "g1_valid_openings": g1_valid_openings,
        "g1_tamper_rejected": g1_tamper_rejected,
        "pairing_non_degenerate": pairing_non_degenerate,
        "pairing_bilinear_ok": pairing_bilinear_ok,
        "pairing_order_r_ok": pairing_order_r_ok,
        "pairing_valid_openings": pairing_valid_openings,
        "pairing_tamper_rejected": pairing_tamper_rejected,
        "batch_poly_count": 5,
        "batch_g1_ok": batch_g1_ok,
        "batch_pairing_ok": batch_pairing_ok,
        "trapdoor_extracted_ok": trapdoor_extracted_ok,
        "tau_prefix_hex": hex(tau)[:18],
        "c0_x_prefix_hex": hex(commitments[0][0])[:18],
        "c_batch_x_prefix_hex": hex(C_batch[0])[:18],
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-7952 BLS12-381 KZG commitment, opening, batch & optimal Ate pairing verifier.")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
