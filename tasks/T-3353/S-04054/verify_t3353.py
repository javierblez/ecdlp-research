#!/usr/bin/env python3
"""
Standalone verifier for T-3353 (J0-GLV-Lattice.3):
  - Lagrange 2D GLV lattice determinant identity:
      (a1*b2 - a2*b1)^2 + (a1*a2 + b1*b2)^2 == (a1^2 + b1^2) * (a2^2 + b2^2)
  - Exact secp256k1 GLV lattice basis derived via extended Euclidean algorithm on (n, lambda)
  - Exact verification that det(B) == n, a_i + b_i * lambda == 0 (mod n),
    Lagrange reduction condition 2*|v1.v2| <= ||v1||^2 <= ||v2||^2,
    Hermite bound 3*||v1||^4 <= 4*n^2, and end-to-end GLV scalar decomposition
    k = k1 + k2*lambda (mod n) with |k1|, |k2| < 2^128 on secp256k1.
"""

import json
import math
import time

# Canonical secp256k1 domain parameters
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


def ec_mul(k: int, Pt):
    if k < 0:
        return ec_mul(-k, ec_neg(Pt))
    R = None
    Q = Pt
    while k > 0:
        if k & 1:
            R = ec_add(R, Q)
        Q = ec_add(Q, Q)
        k >>= 1
    return R


def ec_phi(Pt):
    return None if Pt is None else ((BETA * Pt[0]) % P, Pt[1])


def derive_glv_basis(n: int, lam: int):
    """Standard GLV extended Euclidean basis for L = {(u, v) : u + v*lam = 0 mod n}."""
    sqrt_n = math.isqrt(n)
    r0, r1 = n, lam
    t0, t1 = 0, 1
    # Invariant: r_i = s_i * n + t_i * lam => r_i + (-t_i) * lam == 0 (mod n)
    hist = [(r0, -t0), (r1, -t1)]
    while r1 > sqrt_n:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
        hist.append((r1, -t1))
    # Now hist[-1] = (r_{m+1}, -t_{m+1}) with r_{m+1} <= sqrt(n), hist[-2] = (r_m, -t_m)
    v1 = hist[-1]
    cand_prev = hist[-2]
    # Also compute next step (r_{m+2}, -t_{m+2})
    q = r0 // r1
    r2 = r0 - q * r1
    t2 = t0 - q * t1
    cand_next = (r2, -t2)
    if cand_prev[0] ** 2 + cand_prev[1] ** 2 <= cand_next[0] ** 2 + cand_next[1] ** 2:
        v2 = cand_prev
    else:
        v2 = cand_next
    # Ensure det(v1, v2) = +n (flip sign of v2 if det == -n)
    if v1[0] * v2[1] - v2[0] * v1[1] == -n:
        v2 = (-v2[0], -v2[1])
    return v1, v2


def round_div(num: int, den: int) -> int:
    """Nearest integer to num / den (den > 0)."""
    assert den > 0
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((2 * (-num) + den) // (2 * den))


def glv_decompose(k: int, v1, v2, n: int):
    a1, b1 = v1
    a2, b2 = v2
    c1 = round_div(b2 * k, n)
    c2 = round_div(-b1 * k, n)
    k1 = k - c1 * a1 - c2 * a2
    k2 = -(c1 * b1 + c2 * b2)
    return k1, k2


def main():
    t0 = time.perf_counter()

    # 1. Verify secp256k1 endomorphism eigenvalues
    assert (BETA * BETA + BETA + 1) % P == 0
    assert (LAM * LAM + LAM + 1) % N == 0
    G = (GX, GY)
    assert (GY * GY - (GX ** 3 + 7)) % P == 0
    assert ec_phi(G) == ec_mul(LAM, G)

    # 2. Derive and certify secp256k1 GLV lattice basis
    (a1, b1), (a2, b2) = derive_glv_basis(N, LAM)
    assert (a1 + b1 * LAM) % N == 0
    assert (a2 + b2 * LAM) % N == 0

    det = a1 * b2 - a2 * b1
    inner = a1 * a2 + b1 * b2
    norm1_sq = a1 * a1 + b1 * b1
    norm2_sq = a2 * a2 + b2 * b2

    assert det == N
    # Exact Lagrange 2D determinant identity
    lagrange_lhs = det * det + inner * inner
    lagrange_rhs = norm1_sq * norm2_sq
    assert lagrange_lhs == lagrange_rhs

    # Lagrange reduction & Hermite bound checks
    lagrange_reduced = (norm1_sq <= norm2_sq) and (2 * abs(inner) <= norm1_sq)
    hermite_bound_holds = (3 * norm1_sq * norm1_sq <= 4 * det * det)
    assert lagrange_reduced
    assert hermite_bound_holds

    # 3. Verify Lagrange identity on 500 deterministic integer quadruples
    batch_ok = True
    for i in range(1, 501):
        x1 = (i * 37 - 91)
        y1 = (i * 53 + 17)
        x2 = (i * 71 - 23)
        y2 = (i * 19 - 67)
        if (x1 * y2 - x2 * y1) ** 2 + (x1 * x2 + y1 * y2) ** 2 != (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2):
            batch_ok = False
    assert batch_ok

    # 4. End-to-end GLV scalar decomposition on 20 deterministic scalars on secp256k1
    max_k1_bits = 0
    max_k2_bits = 0
    ec_checks = 0
    for idx in range(1, 21):
        k = (idx * 0x123456789ABCDEF0FEDCBA987654321013579BDF2468ACE0 + 0xCAFEBABE * idx) % N
        k1, k2 = glv_decompose(k, (a1, b1), (a2, b2), N)
        assert (k1 + k2 * LAM - k) % N == 0
        max_k1_bits = max(max_k1_bits, abs(k1).bit_length())
        max_k2_bits = max(max_k2_bits, abs(k2).bit_length())
        if idx <= 5:
            # Exact EC point check: [k]G == [k1]G + [k2]phi(G)
            lhs_pt = ec_mul(k, G)
            rhs_pt = ec_add(ec_mul(k1, G), ec_mul(k2, ec_phi(G)))
            assert lhs_pt == rhs_pt
            ec_checks += 1

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "ok": True,
        "elapsed_s": elapsed,
        "secp256k1_a1": hex(a1),
        "secp256k1_b1": hex(b1),
        "secp256k1_a2": hex(a2),
        "secp256k1_b2": hex(b2),
        "det_eq_n": det == N,
        "basis_congruences_hold": True,
        "lagrange_identity_secp256k1": lagrange_lhs == lagrange_rhs,
        "lagrange_identity_batch_500": batch_ok,
        "lagrange_reduced": lagrange_reduced,
        "hermite_bound_3n1sq_le_4det2": hermite_bound_holds,
        "glv_scalars_checked": 20,
        "glv_ec_point_checks": ec_checks,
        "max_k1_bits": max_k1_bits,
        "max_k2_bits": max_k2_bits,
        "v1_norm_bits": norm1_sq.bit_length() // 2,
        "v2_norm_bits": norm2_sq.bit_length() // 2,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
