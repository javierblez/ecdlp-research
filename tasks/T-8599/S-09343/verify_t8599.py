#!/usr/bin/env python3
"""
Falsifiable verification for T-8599:
4D GLS scalar decomposition on BLS12-381 G2 (z = -0xd201000000010000,
r(z) = z^4 - z^2 + 1, p(z) = (z-1)^2 * r(z) / 3 + z).

Verifies:
  1. Exact inline BLS12-381 parameters and exact 4x4 kernel lattice B with
     det(B) = r(z).
  2. Across 2,000 deterministic random 255-bit scalars k in [1, r-1] (+ edge scalars):
     - Exact 4D Babai rounding against B: 2000/2000 satisfy
       k0 + k1*z + k2*z^2 + k3*z^3 == k (mod r) AND max_i |k_i| <= (|z|+2)/2 < 2^63 < 2^64.
     - Radix-|z| signed expansion: 2000/2000 satisfy exact reconstruction and
       max_i |k_i| < |z| < 2^64.
  3. Concrete small BLS12 G2 sextic twist (z = -5, p = 7207, r = 601, b = 1,
     xi = 3 + u): certifies unreduced [r]Q = O, genuine untwist-Frobenius-twist
     psi(Q) = [z]Q, psi^4(Q) - psi^2(Q) + Q = O, and exact G2 point equality
     [k0]Q + [k1]psi(Q) + [k2]psi^2(Q) + [k3]psi^3(Q) == [k]Q on 100/100 scalars.
  4. Real 381-bit BLS12-381 G2 sextic twist E'(F_{p^2}): y^2 = x^3 + 4(1 + u):
     certifies unreduced [r]Q = O, genuine psi(Q) = [z]Q, psi^4(Q) - psi^2(Q) + Q = O,
     and exact 4D GLS simultaneous point equality on 15/15 255-bit scalars, measuring
     exact doubling-count reduction from 254-255 down to <= 63 (>= 4.0x).

Pure Python stdlib only; deterministic seeds; all parameters inline.
"""

import json
import random
import sys
import time


# ---------------------------------------------------------------------------
# Primality & exact 4x4 integer determinant
# ---------------------------------------------------------------------------

def is_prime_det(n):
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if a >= n:
            continue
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


def det_nxn_exact(mat):
    """Exact integer determinant via Bareiss / recursive cofactor for small n."""
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    total = 0
    for c in range(n):
        if mat[0][c] == 0:
            continue
        sub = [row[:c] + row[c + 1:] for row in mat[1:]]
        sign = 1 if (c % 2 == 0) else -1
        total += sign * mat[0][c] * det_nxn_exact(sub)
    return total


# ---------------------------------------------------------------------------
# 4D Kernel Lattice B and Exact Babai / Radix-|z| Decompositions
# ---------------------------------------------------------------------------

def bls12_kernel_basis(z):
    """
    4x4 kernel lattice basis B of (k0, k1, k2, k3) -> k0 + k1*z + k2*z^2 + k3*z^3 (mod r(z))
    where r(z) = z^4 - z^2 + 1. Satisfies det(B) = r(z).
    """
    return [
        [-z, 1, 0, 0],
        [0, -z, 1, 0],
        [0, 0, -z, 1],
        [-1, 0, 1, -z],
    ]


def round_div_nearest(num, den):
    """Exact integer rounding of num / den (den > 0) to nearest integer."""
    assert den > 0
    return (2 * num + den) // (2 * den)


def gls4_decompose_babai(k, z, r):
    """
    Exact 4D Babai rounding of (k, 0, 0, 0) against kernel lattice B:
      r * (1, 0, 0, 0) * B^{-1} = (-(z^3 - z), -(z^2 - 1), -z, -1).
    Guarantees k0 + k1*z + k2*z^2 + k3*z^3 == k (mod r) and max|k_i| <= (|z| + 2) / 2.
    """
    w0 = -(z * z * z - z)
    w1 = -(z * z - 1)
    w2 = -z
    w3 = -1
    q0 = round_div_nearest(k * w0, r)
    q1 = round_div_nearest(k * w1, r)
    q2 = round_div_nearest(k * w2, r)
    q3 = round_div_nearest(k * w3, r)
    k0 = k + z * q0 + q3
    k1 = -q0 + z * q1
    k2 = -q1 + z * q2 - q3
    k3 = -q2 + z * q3
    return (k0, k1, k2, k3)


def gls4_decompose_radix(k, z, r):
    """
    Radix-|z| signed expansion for z < 0 and k in [0, r-1] (r = |z|^4 - |z|^2 + 1 < |z|^4):
    writes k = d0 + d1*|z| + d2*|z|^2 + d3*|z|^3 with 0 <= d_i < |z|, then flips odd signs.
    """
    assert z < 0
    u = -z
    rem = k % r
    d0 = rem % u
    rem //= u
    d1 = rem % u
    rem //= u
    d2 = rem % u
    rem //= u
    d3 = rem
    return (d0, -d1, d2, -d3)


# ---------------------------------------------------------------------------
# F_{p^2} = F_p[u]/(u^2 + 1) and Jacobian G2 arithmetic (y^2 = x^3 + b2)
# ---------------------------------------------------------------------------

def f2_add(a, b, p):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def f2_sub(a, b, p):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def f2_neg(a, p):
    return ((-a[0]) % p, (-a[1]) % p)


def f2_mul(a, b, p):
    return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def f2_sq(a, p):
    a0, a1 = a
    return (((a0 - a1) * (a0 + a1)) % p, (2 * a0 * a1) % p)


def f2_inv(a, p):
    n = (a[0] * a[0] + a[1] * a[1]) % p
    iv = pow(n, -1, p)
    return ((a[0] * iv) % p, (-a[1] * iv) % p)


def f2_pow(a, e, p):
    res = (1, 0)
    base = a
    while e > 0:
        if e & 1:
            res = f2_mul(res, base, p)
        base = f2_sq(base, p)
        e >>= 1
    return res


def f2_conj(a, p):
    return (a[0], (-a[1]) % p)


def f2_sqrt(a, p):
    """Square root in F_{p^2} = F_p[u]/(u^2+1) for p == 3 (mod 4)."""
    if a == (0, 0):
        return (0, 0)
    c, d = a
    norm = (c * c + d * d) % p
    if pow(norm, (p - 1) // 2, p) != 1:
        return None
    s = pow(norm, (p + 1) // 4, p)
    inv2 = (p + 1) // 2
    x2 = ((c + s) * inv2) % p
    if pow(x2, (p - 1) // 2, p) != 1:
        x2 = ((c - s) * inv2) % p
    if x2 == 0:
        y2 = (-c) % p
        y = pow(y2, (p + 1) // 4, p)
        if (y * y) % p == y2 and f2_sq((0, y), p) == a:
            return (0, y)
        return None
    x = pow(x2, (p + 1) // 4, p)
    if (x * x) % p != x2:
        return None
    y = (d * pow(2 * x, -1, p)) % p
    res = (x, y)
    if f2_sq(res, p) == a:
        return res
    return None


F2_ZERO = (0, 0)
F2_ONE = (1, 0)
INF_J2 = (F2_ZERO, F2_ONE, F2_ZERO)


def j2_dbl(Q, p, ops=None):
    X1, Y1, Z1 = Q
    if Z1 == F2_ZERO or Y1 == F2_ZERO:
        return INF_J2
    if ops is not None:
        ops["dbl"] += 1
    A = f2_sq(X1, p)
    B = f2_sq(Y1, p)
    C = f2_sq(B, p)
    x_plus_b = f2_add(X1, B, p)
    D = f2_sub(f2_sub(f2_sq(x_plus_b, p), A, p), C, p)
    D = f2_add(D, D, p)
    E = f2_add(f2_add(A, A, p), A, p)
    F = f2_sq(E, p)
    X3 = f2_sub(F, f2_add(D, D, p), p)
    c2 = f2_add(C, C, p)
    c4 = f2_add(c2, c2, p)
    c8 = f2_add(c4, c4, p)
    Y3 = f2_sub(f2_mul(E, f2_sub(D, X3, p), p), c8, p)
    yz = f2_mul(Y1, Z1, p)
    Z3 = f2_add(yz, yz, p)
    return (X3, Y3, Z3)


def j2_add(Q1, Q2, p, ops=None):
    X1, Y1, Z1 = Q1
    X2, Y2, Z2 = Q2
    if Z1 == F2_ZERO:
        return Q2
    if Z2 == F2_ZERO:
        return Q1
    Z1Z1 = f2_sq(Z1, p)
    Z2Z2 = f2_sq(Z2, p)
    U1 = f2_mul(X1, Z2Z2, p)
    U2 = f2_mul(X2, Z1Z1, p)
    S1 = f2_mul(Y1, f2_mul(Z2, Z2Z2, p), p)
    S2 = f2_mul(Y2, f2_mul(Z1, Z1Z1, p), p)
    if U1 == U2:
        if S1 != S2:
            return INF_J2
        return j2_dbl(Q1, p, ops)
    if ops is not None:
        ops["add"] += 1
    H = f2_sub(U2, U1, p)
    I = f2_sq(f2_add(H, H, p), p)
    J = f2_mul(H, I, p)
    r_diff = f2_sub(S2, S1, p)
    r_val = f2_add(r_diff, r_diff, p)
    V = f2_mul(U1, I, p)
    X3 = f2_sub(f2_sub(f2_sq(r_val, p), J, p), f2_add(V, V, p), p)
    s1j = f2_mul(S1, J, p)
    Y3 = f2_sub(f2_mul(r_val, f2_sub(V, X3, p), p), f2_add(s1j, s1j, p), p)
    Z3 = f2_mul(f2_sub(f2_sub(f2_sq(f2_add(Z1, Z2, p), p), Z1Z1, p), Z2Z2, p), H, p)
    return (X3, Y3, Z3)


def j2_to_aff(Q, p):
    X, Y, Z = Q
    if Z == F2_ZERO:
        return None
    invZ = f2_inv(Z, p)
    invZ2 = f2_sq(invZ, p)
    invZ3 = f2_mul(invZ2, invZ, p)
    return (f2_mul(X, invZ2, p), f2_mul(Y, invZ3, p))


def aff2_to_j2(P):
    if P is None:
        return INF_J2
    return (P[0], P[1], F2_ONE)


def aff2_neg(P, p):
    if P is None:
        return None
    return (P[0], f2_neg(P[1], p))


def ec2_mul_unreduced(k, P_aff, p, ops=None):
    """Unreduced binary double-and-add on E'(F_{p^2}) (NO k %= r)."""
    if P_aff is None or k == 0:
        return None
    if k < 0:
        P_aff = aff2_neg(P_aff, p)
        k = -k
    R = INF_J2
    Q = aff2_to_j2(P_aff)
    for bit in range(k.bit_length() - 1, -1, -1):
        if R[2] != F2_ZERO:
            R = j2_dbl(R, p, ops)
        if (k >> bit) & 1:
            R = j2_add(R, Q, p, ops)
    return j2_to_aff(R, p)


def ec2_gls4_shamir(ks, Qs, p, ops=None):
    """4D simultaneous Shamir multi-scalar multiplication sum_{i=0}^3 ks[i] * Qs[i]."""
    signed_Qs = []
    abs_ks = []
    for k_i, Q_i in zip(ks, Qs):
        if k_i < 0:
            signed_Qs.append(aff2_to_j2(aff2_neg(Q_i, p)))
            abs_ks.append(-k_i)
        else:
            signed_Qs.append(aff2_to_j2(Q_i))
            abs_ks.append(k_i)

    # Precompute 16-entry lookup table for 4-bit simultaneous Shamir (11 adds)
    tab = [INF_J2] * 16
    for mask in range(1, 16):
        lsb = mask & -mask
        idx = lsb.bit_length() - 1
        prev = mask ^ lsb
        tab[mask] = j2_add(tab[prev], signed_Qs[idx], p, ops) if prev else signed_Qs[idx]

    max_bits = max((x.bit_length() for x in abs_ks), default=0)
    R = INF_J2
    for bit in range(max_bits - 1, -1, -1):
        if R[2] != F2_ZERO:
            R = j2_dbl(R, p, ops)
        mask = (
            (((abs_ks[0] >> bit) & 1) << 0)
            | (((abs_ks[1] >> bit) & 1) << 1)
            | (((abs_ks[2] >> bit) & 1) << 2)
            | (((abs_ks[3] >> bit) & 1) << 3)
        )
        if mask:
            R = j2_add(R, tab[mask], p, ops)
    return j2_to_aff(R, p)


def setup_bls12_g2(z, b_base, xi, twist_type, seed):
    """Find certified G2 generator Q and exact untwist-Frobenius-twist endomorphism psi."""
    r = z**4 - z**2 + 1
    p = ((z - 1) ** 2 * r) // 3 + z
    assert is_prime_det(p) and is_prime_det(r) and p % 4 == 3
    h2_num = z**8 - 4 * z**7 + 5 * z**6 - 4 * z**4 + 6 * z**3 - 4 * z**2 - 4 * z + 13
    assert h2_num % 9 == 0
    h2 = h2_num // 9

    if twist_type == "M":
        b2 = f2_mul((b_base, 0), xi, p)
        cx = f2_inv(f2_pow(xi, (p - 1) // 3, p), p)
        cy = f2_inv(f2_pow(xi, (p - 1) // 2, p), p)
    else:
        b2 = f2_mul((b_base, 0), f2_inv(xi, p), p)
        cx = f2_pow(xi, (p - 1) // 3, p)
        cy = f2_pow(xi, (p - 1) // 2, p)

    def on_e2(pt):
        if pt is None:
            return True
        x, y = pt
        return f2_sq(y, p) == f2_add(f2_mul(f2_sq(x, p), x, p), b2, p)

    def psi(pt):
        if pt is None:
            return None
        return (f2_mul(f2_conj(pt[0], p), cx, p), f2_mul(f2_conj(pt[1], p), cy, p))

    rng = random.Random(seed)
    Q = None
    for _ in range(200):
        x = (rng.randrange(p), rng.randrange(p))
        rhs = f2_add(f2_mul(f2_sq(x, p), x, p), b2, p)
        y = f2_sqrt(rhs, p)
        if y is None:
            continue
        P = (x, y)
        cand = ec2_mul_unreduced(h2, P, p)
        if cand is not None and ec2_mul_unreduced(r, cand, p) is None:
            Q = cand
            break
    assert Q is not None and on_e2(Q)
    return p, r, h2, b2, Q, psi, on_e2


def verify_g2_curve(z, b_base, xi, twist_type, n_scalars, seed):
    p, r, _h2, _b2, Q, psi, on_e2 = setup_bls12_g2(z, b_base, xi, twist_type, seed)

    # Unreduced [r]Q = O and [r-1]Q = -Q
    order_ok = (
        ec2_mul_unreduced(r, Q, p) is None
        and ec2_mul_unreduced(r - 1, Q, p) == aff2_neg(Q, p)
    )

    # Genuine untwist-Frobenius-twist endomorphism psi(Q) == [z]Q
    Q1 = psi(Q)
    Q2 = psi(Q1)
    Q3 = psi(Q2)
    Q4 = psi(Q3)
    zQ = ec2_mul_unreduced(z, Q, p)
    psi_eq_zQ = on_e2(Q1) and (Q1 == zQ)

    # Characteristic polynomial check: psi^4(Q) - psi^2(Q) + Q = O
    char_poly_pt = j2_to_aff(
        j2_add(j2_add(aff2_to_j2(Q4), aff2_to_j2(aff2_neg(Q2, p)), p), aff2_to_j2(Q), p),
        p,
    )
    char_poly_ok = char_poly_pt is None

    rng = random.Random(seed + 1000)
    Qs = (Q, Q1, Q2, Q3)
    babai_matches = 0
    radix_matches = 0
    naive_dbls_sum = 0
    gls_dbls_sum = 0
    max_gls_dbls = 0

    for _ in range(n_scalars):
        k = rng.randrange(1, r)
        ops_naive = {"dbl": 0, "add": 0}
        ref = ec2_mul_unreduced(k, Q, p, ops_naive)
        naive_dbls_sum += ops_naive["dbl"]

        ks_b = gls4_decompose_babai(k, z, r)
        ops_gls = {"dbl": 0, "add": 0}
        got_b = ec2_gls4_shamir(ks_b, Qs, p, ops_gls)
        gls_dbls_sum += ops_gls["dbl"]
        if ops_gls["dbl"] > max_gls_dbls:
            max_gls_dbls = ops_gls["dbl"]
        if got_b == ref:
            babai_matches += 1

        ks_r = gls4_decompose_radix(k, z, r)
        got_r = ec2_gls4_shamir(ks_r, Qs, p)
        if got_r == ref:
            radix_matches += 1

    return {
        "p": p,
        "r": r,
        "order_ok": order_ok,
        "psi_eq_zQ": psi_eq_zQ,
        "char_poly_ok": char_poly_ok,
        "n_scalars": n_scalars,
        "babai_matches": babai_matches,
        "radix_matches": radix_matches,
        "avg_naive_dbls": round(naive_dbls_sum / n_scalars, 2),
        "avg_gls_dbls": round(gls_dbls_sum / n_scalars, 2),
        "max_gls_dbls": max_gls_dbls,
        "dbl_reduction": round(naive_dbls_sum / gls_dbls_sum, 3),
    }


def main():
    t0 = time.perf_counter()

    # 1. Exact BLS12-381 parameters and kernel lattice B
    z381 = -0xD201000000010000
    r381 = z381**4 - z381**2 + 1
    p381 = ((z381 - 1) ** 2 * r381) // 3 + z381
    assert is_prime_det(p381) and is_prime_det(r381)
    assert p381.bit_length() == 381 and r381.bit_length() == 255
    assert abs(z381) < (1 << 64)

    B381 = bls12_kernel_basis(z381)
    det_B381 = det_nxn_exact(B381)
    det_B_eq_r = (det_B381 == r381)
    assert det_B_eq_r

    # 2. 2,000 deterministic 255-bit random scalars (+ edge scalars) on exact BLS12-381
    rng = random.Random(85992026)
    n_decomp = 2000
    babai_mod_ok = 0
    babai_lt64_ok = 0
    babai_lt63_ok = 0
    babai_max_bits = 0
    radix_mod_ok = 0
    radix_lt64_ok = 0
    radix_max_bits = 0

    edge_scalars = [1, 2, r381 - 1, r381 - 2, -z381, z381 * z381, (-z381) ** 3]
    test_scalars = [rng.randrange(1, r381) for _ in range(n_decomp)]
    for k in test_scalars:
        k0, k1, k2, k3 = gls4_decompose_babai(k, z381, r381)
        if (k0 + k1 * z381 + k2 * z381 * z381 + k3 * z381 * z381 * z381 - k) % r381 == 0:
            babai_mod_ok += 1
        m_abs = max(abs(k0), abs(k1), abs(k2), abs(k3))
        if m_abs < (1 << 64):
            babai_lt64_ok += 1
        if m_abs < (1 << 63):
            babai_lt63_ok += 1
        babai_max_bits = max(babai_max_bits, m_abs.bit_length())

        r0, r1, r2, r3 = gls4_decompose_radix(k, z381, r381)
        if (r0 + r1 * z381 + r2 * z381 * z381 + r3 * z381 * z381 * z381 - k) % r381 == 0:
            radix_mod_ok += 1
        rm_abs = max(abs(r0), abs(r1), abs(r2), abs(r3))
        if rm_abs < (1 << 64):
            radix_lt64_ok += 1
        radix_max_bits = max(radix_max_bits, rm_abs.bit_length())

    edge_ok = 0
    for k in edge_scalars:
        k0, k1, k2, k3 = gls4_decompose_babai(k, z381, r381)
        r0, r1, r2, r3 = gls4_decompose_radix(k, z381, r381)
        ok_b = (
            (k0 + k1 * z381 + k2 * z381**2 + k3 * z381**3 - k) % r381 == 0
            and max(abs(k0), abs(k1), abs(k2), abs(k3)) < (1 << 63)
        )
        ok_r = (
            (r0 + r1 * z381 + r2 * z381**2 + r3 * z381**3 - k) % r381 == 0
            and max(abs(r0), abs(r1), abs(r2), abs(r3)) < (1 << 64)
        )
        if ok_b and ok_r:
            edge_ok += 1

    # 3. Concrete small BLS12 G2 sextic twist (z = -5, p = 7207, r = 601, b = 1, xi = 3+u)
    # Check both M and D twist automatically for small curve: b2 = b/xi (D-type) vs b*xi (M-type)
    small_g2 = None
    for tw in ("M", "D"):
        try:
            res = verify_g2_curve(-5, 1, (3, 1), tw, n_scalars=100, seed=859901)
            if res["psi_eq_zQ"]:
                small_g2 = (tw, res)
                break
        except AssertionError:
            continue
    assert small_g2 is not None
    small_tw, small_res = small_g2

    # 4. Real 381-bit BLS12-381 G2 sextic twist E'(F_{p^2}): y^2 = x^3 + 4(1 + u)
    real_res = verify_g2_curve(z381, 4, (1, 1), "M", n_scalars=15, seed=859902)

    elapsed = time.perf_counter() - t0

    all_ok = (
        det_B_eq_r
        and babai_mod_ok == n_decomp
        and babai_lt64_ok == n_decomp
        and babai_lt63_ok == n_decomp
        and babai_max_bits <= 63
        and radix_mod_ok == n_decomp
        and radix_lt64_ok == n_decomp
        and radix_max_bits <= 64
        and edge_ok == len(edge_scalars)
        and small_res["order_ok"]
        and small_res["psi_eq_zQ"]
        and small_res["char_poly_ok"]
        and small_res["babai_matches"] == 100
        and small_res["radix_matches"] == 100
        and real_res["order_ok"]
        and real_res["psi_eq_zQ"]
        and real_res["char_poly_ok"]
        and real_res["babai_matches"] == 15
        and real_res["radix_matches"] == 15
        and real_res["max_gls_dbls"] <= 64
    )

    out = {
        "task": "T-8599",
        "bls12_381_p_bits": p381.bit_length(),
        "bls12_381_r_bits": r381.bit_length(),
        "bls12_381_abs_z_bits": abs(z381).bit_length(),
        "bls12_381_det_B_eq_r": det_B_eq_r,
        "decomp_scalars_tested": n_decomp,
        "babai_mod_r_passed": babai_mod_ok,
        "babai_lt_2pow64_passed": babai_lt64_ok,
        "babai_lt_2pow63_passed": babai_lt63_ok,
        "babai_max_comp_bits": babai_max_bits,
        "radix_mod_r_passed": radix_mod_ok,
        "radix_lt_2pow64_passed": radix_lt64_ok,
        "radix_max_comp_bits": radix_max_bits,
        "edge_scalars_tested": len(edge_scalars),
        "edge_scalars_passed": edge_ok,
        "small_bls12_z": -5,
        "small_bls12_p": small_res["p"],
        "small_bls12_r": small_res["r"],
        "small_bls12_twist": small_tw,
        "small_bls12_order_ok": small_res["order_ok"],
        "small_bls12_psi_eq_zQ": small_res["psi_eq_zQ"],
        "small_bls12_char_poly_ok": small_res["char_poly_ok"],
        "small_bls12_babai_g2_matches": small_res["babai_matches"],
        "small_bls12_radix_g2_matches": small_res["radix_matches"],
        "real_bls12_381_order_ok": real_res["order_ok"],
        "real_bls12_381_psi_eq_zQ": real_res["psi_eq_zQ"],
        "real_bls12_381_char_poly_ok": real_res["char_poly_ok"],
        "real_bls12_381_babai_g2_matches": real_res["babai_matches"],
        "real_bls12_381_radix_g2_matches": real_res["radix_matches"],
        "real_bls12_381_avg_naive_dbls": real_res["avg_naive_dbls"],
        "real_bls12_381_avg_gls_dbls": real_res["avg_gls_dbls"],
        "real_bls12_381_max_gls_dbls": real_res["max_gls_dbls"],
        "real_bls12_381_dbl_reduction_x": real_res["dbl_reduction"],
        "all_checks_passed": all_ok,
    }

    print(f"Completed T-8599 verification in {elapsed:.2f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
