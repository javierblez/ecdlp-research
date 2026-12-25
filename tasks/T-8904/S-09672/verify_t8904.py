#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8904 (ECDLP.R416J0.H3):
CM beta-equivariance of dbl-2009-l and madd-2007-bl in j = 0 Jacobian
space, and GLV two-scalar multiplication in Jacobian coordinates on
secp256k1.

Certifies secp256k1 parameters p, n, beta, lambda, G:
  beta^2 + beta + 1 = 0 mod p, lambda^2 + lambda + 1 = 0 mod n,
  beta^3 = 1, lambda^3 = 1, phi(G) = (beta*x_G, y_G) = [lambda]G, and
  unreduced [n]G = O, [n-1]G = -G.
Across 50 deterministic random point pairs verifies exact Jacobian
coordinate beta-equivariance:
  dbl-2009-l(beta*X, Y, Z) = (beta*X3, Y3, Z3),
  madd-2007-bl((beta*X1, Y1, Z1), (beta*x2, y2)) = (X3, Y3, beta*Z3),
plus affine scaling (beta*x_out, y_out).
Across 50 seeded random 256-bit scalars k in [1, n-1], computes a half-EEA
GLV decomposition k = k1 + k2*lambda (mod n), verifies the congruence, and
checks exact affine agreement of [k1]G + [k2]phi(G) = [k]G using Jacobian
scalar multiplication built from dbl-2009-l + madd-2007-bl.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
experiment only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import random
import sys
import time

P = (1 << 256) - (1 << 32) - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
SEED = 8904
PAIR_TRIALS = 50
SCALAR_TRIALS = 50


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_mul_unreduced(k, Pt):
    if Pt is None or k == 0:
        return None
    if k < 0:
        Pt = (Pt[0], (-Pt[1]) % P)
        k = -k
    res = None
    cur = Pt
    n = k
    while n > 0:
        if n & 1:
            res = aff_add(res, cur)
        cur = aff_add(cur, cur)
        n >>= 1
    return res


def dbl2009l(X, Y, Z):
    A = X * X % P
    B = Y * Y % P
    C = B * B % P
    D = 2 * ((X + B) * (X + B) - A - C) % P
    E = 3 * A % P
    F = E * E % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = 2 * Y * Z % P
    return (X3, Y3, Z3)


def madd2007Bl(X1, Y1, Z1, x2, y2):
    Z1Z1 = Z1 * Z1 % P
    U2 = x2 * Z1Z1 % P
    S2 = y2 * Z1 % P * Z1Z1 % P
    H = (U2 - X1) % P
    HH = H * H % P
    I = 4 * HH % P
    J = H * I % P
    r = 2 * (S2 - Y1) % P
    V = X1 * I % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * Y1 * J) % P
    Z3 = ((Z1 + H) * (Z1 + H) - Z1Z1 - HH) % P
    return (X3, Y3, Z3)


def jac_to_aff(J):
    X, Y, Z = J
    if Z % P == 0:
        return None
    zi = pow(Z, -1, P)
    z2 = zi * zi % P
    z3 = z2 * zi % P
    return (X * z2 % P, Y * z3 % P)


def jac_madd_safe(R, Q):
    X1, Y1, Z1 = R
    x2, y2 = Q
    Z1Z1 = Z1 * Z1 % P
    H = (x2 * Z1Z1 - X1) % P
    if H == 0:
        S2 = y2 * Z1 % P * Z1Z1 % P
        if S2 == Y1:
            return dbl2009l(X1, Y1, Z1)
        return None
    J = madd2007Bl(X1, Y1, Z1, x2, y2)
    if J[2] % P == 0:
        return None
    return J


def jac_mul(k, Pt):
    if Pt is None or k == 0:
        return None
    if k < 0:
        Pt = (Pt[0], (-Pt[1]) % P)
        k = -k
    R = None
    for bit in bin(k)[2:]:
        if R is not None:
            R = dbl2009l(*R)
            if R[2] % P == 0:
                R = None
        if bit == "1":
            if R is None:
                R = (Pt[0], Pt[1], 1)
            else:
                R = jac_madd_safe(R, Pt)
    return jac_to_aff(R)


def round_div(num, den):
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((-2 * num + den) // (2 * den))


def half_eea_glv_basis(n, lam):
    r0, r1 = n, lam
    t0, t1 = 0, 1
    sn = math.isqrt(n)
    while r1 >= sn:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    q_next = r0 // r1
    r2 = r0 - q_next * r1
    t2 = t0 - q_next * t1
    v1 = (r1, -t1)
    cand1 = (r0, -t0)
    cand2 = (r2, -t2)
    if (cand1[0] ** 2 + cand1[1] ** 2 <=
            cand2[0] ** 2 + cand2[1] ** 2):
        v2 = cand1
    else:
        v2 = cand2
    return v1, v2


def main():
    t0 = time.perf_counter()
    violations = 0

    # Secp256k1 and GLV certification.
    p_ok = (P == (1 << 256) - (1 << 32) - 977)
    g_on = (GY * GY - (GX * GX % P * GX + 7)) % P == 0
    beta_ok = ((BETA * BETA + BETA + 1) % P == 0 and
               pow(BETA, 3, P) == 1 and BETA != 1)
    lam_ok = ((LAM * LAM + LAM + 1) % N == 0 and
              pow(LAM, 3, N) == 1 and LAM != 1)
    nG = aff_mul_unreduced(N, G)
    nm1G = aff_mul_unreduced(N - 1, G)
    order_ok = (nG is None and nm1G == (GX, (-GY) % P))
    phiG = (BETA * GX % P, GY)
    phiG_ok = (phiG == aff_mul_unreduced(LAM, G))
    if not (p_ok and g_on and beta_ok and lam_ok and order_ok and phiG_ok):
        violations += 1

    # Half-EEA GLV lattice basis.
    v1, v2 = half_eea_glv_basis(N, LAM)
    v1x, v1y = v1
    v2x, v2y = v2
    det = v1x * v2y - v1y * v2x
    v1_norm2 = v1x * v1x + v1y * v1y
    basis_ok = (abs(det) == N and
                (v1x + v1y * LAM) % N == 0 and
                (v2x + v2y * LAM) % N == 0)
    if not basis_ok:
        violations += 1

    # 50 exact Jacobian beta-equivariance point-pair checks.
    pair_rng = random.Random(SEED * 31 + 1)
    dbl_equiv_ok = 0
    madd_equiv_ok = 0
    affine_scale_ok = 0
    pairs_done = 0
    while pairs_done < PAIR_TRIALS:
        a = pair_rng.randrange(1, N)
        b = pair_rng.randrange(1, N)
        if a == b or (a + b) % N == 0:
            continue
        P1 = jac_mul(a, G)
        P2 = jac_mul(b, G)
        if P1 is None or P2 is None or P1[0] == P2[0]:
            continue
        pairs_done += 1
        x1, y1 = P1
        x2, y2 = P2
        # dbl-2009-l equivariance on Jacobian representative of P1.
        J = dbl2009l(x1, y1, 1)
        Jb = dbl2009l(BETA * x1 % P, y1, 1)
        if Jb == (BETA * J[0] % P, J[1], J[2]):
            dbl_equiv_ok += 1
        else:
            violations += 1
        # madd-2007-bl equivariance on (beta X1,Y1,Z1)+(beta x2,y2).
        M = madd2007Bl(x1, y1, 1, x2, y2)
        Mb = madd2007Bl(BETA * x1 % P, y1, 1, BETA * x2 % P, y2)
        if Mb == (M[0], M[1], BETA * M[2] % P):
            madd_equiv_ok += 1
        else:
            violations += 1
        # Affine scaling: output affine of Mb equals (beta*x, y) of M.
        Ma = jac_to_aff(M)
        Mba = jac_to_aff(Mb)
        if Ma is not None and Mba is not None:
            if (Mba[0] == BETA * Ma[0] % P and Mba[1] == Ma[1]):
                affine_scale_ok += 1
            else:
                violations += 1
        else:
            violations += 1

    # 50 random 256-bit scalar GLV checks.
    scalar_rng = random.Random(SEED * 97 + 5)
    glv_cong_ok = 0
    glv_affine_ok = 0
    glv_scalars_done = 0
    scalar_bits = []
    while glv_scalars_done < SCALAR_TRIALS:
        k = scalar_rng.randrange(1, N)
        scalar_bits.append(k.bit_length())
        # Half-EEA Babai nearest-plane decomposition (k1,k2).
        b2 = round_div(-k * v1y, det)
        rx = k - b2 * v2x
        ry = -b2 * v2y
        b1 = round_div(rx * v1x + ry * v1y, v1_norm2)
        k1 = rx - b1 * v1x
        k2 = ry - b1 * v1y
        glv_scalars_done += 1
        if (k1 + k2 * LAM - k) % N == 0:
            glv_cong_ok += 1
        else:
            violations += 1
        Pk = jac_mul(k, G)
        Q1 = jac_mul(k1, G)
        Q2 = jac_mul(k2, phiG)
        combined = aff_add(Q1, Q2)
        if Pk is not None and combined == Pk:
            glv_affine_ok += 1
        else:
            violations += 1

    supported = (
        violations == 0
        and p_ok and g_on and beta_ok and lam_ok and order_ok
        and phiG_ok and basis_ok
        and pairs_done == PAIR_TRIALS
        and dbl_equiv_ok == PAIR_TRIALS
        and madd_equiv_ok == PAIR_TRIALS
        and affine_scale_ok == PAIR_TRIALS
        and glv_scalars_done == SCALAR_TRIALS
        and glv_cong_ok == SCALAR_TRIALS
        and glv_affine_ok == SCALAR_TRIALS
    )
    out = {
        "task": "T-8904",
        "theorem": "ECDLP.R416J0.H3",
        "seed": SEED,
        "p_hex": hex(P),
        "n_hex": hex(N),
        "beta_hex": hex(BETA),
        "lambda_hex": hex(LAM),
        "p_formula_ok": p_ok,
        "g_on_curve_ok": g_on,
        "beta_cube_root_ok": beta_ok,
        "lambda_cube_root_ok": lam_ok,
        "unreduced_nG_O_ok": nG is None,
        "unreduced_nm1G_neq_ok": nm1G == (GX, (-GY) % P),
        "phiG_eq_lambdaG_ok": phiG_ok,
        "half_eea_basis_ok": basis_ok,
        "pair_trials": PAIR_TRIALS,
        "dbl2009l_beta_equivariant_ok": dbl_equiv_ok,
        "madd2007bl_beta_equivariant_ok": madd_equiv_ok,
        "affine_beta_scaling_ok": affine_scale_ok,
        "glv_scalar_trials": SCALAR_TRIALS,
        "glv_congruence_ok": glv_cong_ok,
        "glv_affine_agreement_ok": glv_affine_ok,
        "glv_scalar_bits_min": min(scalar_bits),
        "glv_scalar_bits_max": max(scalar_bits),
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8904 verification in {elapsed:.3f}s; "
        f"dbl equiv {dbl_equiv_ok}/{PAIR_TRIALS}, madd equiv "
        f"{madd_equiv_ok}/{PAIR_TRIALS}, affine scale "
        f"{affine_scale_ok}/{PAIR_TRIALS}, GLV affine "
        f"{glv_affine_ok}/{SCALAR_TRIALS}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
