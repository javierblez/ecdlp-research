#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8300 (ECDLP.R398J0.H3):
beta^3 = 1 CM phi-equivariance of `madd-2007-bl` mixed addition on secp256k1.

Over secp256k1 (y^2 = x^3 + 7 mod p, prime order n) with canonical GLV cube
root of unity beta mod p and corresponding eigenvalue lambda mod n:
  1. Certifies G on secp256k1, genuinely unreduced [n]G = O (no k %= n),
     [n - 1]G = -G, beta^3 == 1 mod p (beta != 1), lambda^3 == 1 mod n
     (lambda != 1), and phi(G) == [lambda]G;
  2. Across 50 deterministic distinct point pairs (P1, P2) with P1 lifted to
     Jacobian (X1, Y1, Z1) using deterministic nontrivial Z1 and P2 affine:
       - Verifies madd-2007-bl(phi(P1), phi(P2)) == (X3, Y3, beta*Z3) mod p
         exact coordinate-wise (50/50);
       - Verifies madd-2007-bl(phi^2(P1), phi^2(P2)) == (X3, Y3, beta^2*Z3)
         exact coordinate-wise (50/50);
       - Verifies weighted-(2,3,1) Jacobian projective equivalence
         (X3, Y3, beta*Z3) ~ (beta*X3, Y3, Z3) and Jacobian curve equation;
       - Verifies affine decompression matches phi(P1 + P2) and [lambda](P1 + P2).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json

# secp256k1 (SEC 2) + canonical GLV endomorphism constants
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAMBDA = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

NUM_PAIRS = 50


def on_curve_aff(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def on_curve_jac(J):
    X, Y, Z = J
    Z2 = (Z * Z) % P
    Z6 = (Z2 * Z2 % P * Z2) % P
    return (Y * Y - (X * X * X + B * Z6)) % P == 0


def aff_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def aff_phi(pt, beta_pow=1):
    if pt is None:
        return None
    fac = pow(BETA, beta_pow, P)
    return ((fac * pt[0]) % P, pt[1])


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
        lam = (3 * x1 * x1 * pow(2 * y1 % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def jac_dbl_a0(J):
    X1, Y1, Z1 = J
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0)
    A = (X1 * X1) % P
    B_ = (Y1 * Y1) % P
    C = (B_ * B_) % P
    D = (2 * ((X1 + B_) * (X1 + B_) - A - C)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add_std(J1, J2):
    X1, Y1, Z1 = J1
    X2, Y2, Z2 = J2
    if Z1 == 0:
        return J2
    if Z2 == 0:
        return J1
    Z1_2 = (Z1 * Z1) % P
    Z2_2 = (Z2 * Z2) % P
    U1 = (X1 * Z2_2) % P
    U2 = (X2 * Z1_2) % P
    S1 = (Y1 * Z2_2 % P * Z2) % P
    S2 = (Y2 * Z1_2 % P * Z1) % P
    H = (U2 - U1) % P
    R = (S2 - S1) % P
    if H == 0:
        if R == 0:
            return jac_dbl_a0(J1)
        return (1, 1, 0)
    H2 = (H * H) % P
    H3 = (H2 * H) % P
    U1H2 = (U1 * H2) % P
    X3 = (R * R - H3 - 2 * U1H2) % P
    Y3 = (R * (U1H2 - X3) - S1 * H3) % P
    Z3 = (H * Z1 % P * Z2) % P
    return (X3, Y3, Z3)


def jac_to_aff(J):
    X, Y, Z = J
    if Z == 0:
        return None
    zinv = pow(Z, -1, P)
    zinv2 = (zinv * zinv) % P
    zinv3 = (zinv2 * zinv) % P
    return ((X * zinv2) % P, (Y * zinv3) % P)


def scalar_mul_unreduced(k: int, pt):
    """Unreduced binary double-and-add (NO k %= N)."""
    acc = (1, 1, 0)
    cur = (pt[0], pt[1], 1)
    while k > 0:
        if k & 1:
            acc = jac_add_std(acc, cur)
        cur = jac_dbl_a0(cur)
        k >>= 1
    return jac_to_aff(acc)


def madd_2007_bl(X1, Y1, Z1, x2, y2):
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 % P * Z1Z1) % P
    H = (U2 - X1) % P
    HH = (H * H) % P
    I = (4 * HH) % P
    J = (H * I) % P
    r = (2 * (S2 - Y1)) % P
    V = (X1 * I) % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * Y1 * J) % P
    Z3 = ((Z1 + H) * (Z1 + H) - Z1Z1 - HH) % P
    return (X3, Y3, Z3)


def det_scalar(label: str, mod_val: int) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (mod_val - 1))


def main():
    violations = 0
    G = (GX, GY)
    g_on = on_curve_aff(G)
    ng_is_o = scalar_mul_unreduced(N, G) is None
    nm1g_is_neg_g = scalar_mul_unreduced(N - 1, G) == aff_neg(G)

    beta_cube_1 = (pow(BETA, 3, P) == 1 and BETA != 1 and (BETA * BETA + BETA + 1) % P == 0)
    lam_cube_1 = (pow(LAMBDA, 3, N) == 1 and LAMBDA != 1 and (LAMBDA * LAMBDA + LAMBDA + 1) % N == 0)
    phi_G_eq_lam_G = (aff_phi(G, 1) == scalar_mul_unreduced(LAMBDA, G))
    if not (g_on and ng_is_o and nm1g_is_neg_g and beta_cube_1 and lam_cube_1 and phi_G_eq_lam_G):
        violations += 1

    BETA2 = (BETA * BETA) % P
    coord_phi_ok = 0
    coord_phi2_ok = 0
    jac_equiv_ok = 0
    curve_ok = 0
    affine_phi_ok = 0

    for idx in range(NUM_PAIRS):
        k1 = det_scalar(f"T-8300:k1:{idx}", N)
        k2 = det_scalar(f"T-8300:k2:{idx}", N)
        if k1 == k2 or (k1 + k2) % N == 0:
            k2 = (k2 + 1) % N or 1
        P1 = scalar_mul_unreduced(k1, G)
        P2 = scalar_mul_unreduced(k2, G)
        assert P1 is not None and P2 is not None and P1[0] != P2[0]
        x1, y1 = P1
        x2, y2 = P2

        Z1 = det_scalar(f"T-8300:Z1:{idx}", P)
        Z1_2 = (Z1 * Z1) % P
        Z1_3 = (Z1_2 * Z1) % P
        X1 = (x1 * Z1_2) % P
        Y1 = (y1 * Z1_3) % P

        X3, Y3, Z3 = madd_2007_bl(X1, Y1, Z1, x2, y2)
        Xp, Yp, Zp = madd_2007_bl((BETA * X1) % P, Y1, Z1, (BETA * x2) % P, y2)
        Xp2, Yp2, Zp2 = madd_2007_bl((BETA2 * X1) % P, Y1, Z1, (BETA2 * x2) % P, y2)

        if Xp == X3 and Yp == Y3 and Zp == (BETA * Z3) % P:
            coord_phi_ok += 1
        else:
            violations += 1

        if Xp2 == X3 and Yp2 == Y3 and Zp2 == (BETA2 * Z3) % P:
            coord_phi2_ok += 1
        else:
            violations += 1

        # Weighted (2,3,1) Jacobian equivalence: (Xp, Yp, Zp) ~ (BETA*X3, Y3, Z3)
        Z3_2 = (Z3 * Z3) % P
        Z3_3 = (Z3_2 * Z3) % P
        Zp_2 = (Zp * Zp) % P
        Zp_3 = (Zp_2 * Zp) % P
        if (
            (Xp * Z3_2 - (BETA * X3 % P) * Zp_2) % P == 0
            and (Yp * Z3_3 - Y3 * Zp_3) % P == 0
        ):
            jac_equiv_ok += 1
        else:
            violations += 1

        if on_curve_jac((X3, Y3, Z3)) and on_curve_jac((Xp, Yp, Zp)) and on_curve_jac((Xp2, Yp2, Zp2)):
            curve_ok += 1
        else:
            violations += 1

        P12_aff = aff_add(P1, P2)
        got_phi = jac_to_aff((Xp, Yp, Zp))
        got_phi2 = jac_to_aff((Xp2, Yp2, Zp2))
        if (
            Zp != 0
            and got_phi == aff_phi(P12_aff, 1)
            and got_phi2 == aff_phi(P12_aff, 2)
            and got_phi == aff_add(aff_phi(P1, 1), aff_phi(P2, 1))
        ):
            affine_phi_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8300",
        "theorem": "ECDLP.R398J0.H3",
        "curve": "secp256k1",
        "p_hex": hex(P),
        "n_hex": hex(N),
        "beta_hex": hex(BETA),
        "lambda_hex": hex(LAMBDA),
        "basepoint_on_curve": g_on,
        "basepoint_unreduced_nG_is_O": ng_is_o,
        "basepoint_nm1G_is_neg_G": nm1g_is_neg_g,
        "beta_cube_eq_1": beta_cube_1,
        "lambda_cube_eq_1": lam_cube_1,
        "phi_G_eq_lambda_G": phi_G_eq_lam_G,
        "pairs_tested": NUM_PAIRS,
        "coord_phi_equivariance_ok": coord_phi_ok,
        "coord_phi2_equivariance_ok": coord_phi2_ok,
        "jacobian_equiv_ok": jac_equiv_ok,
        "jac_curve_ok": curve_ok,
        "affine_phi_equivariance_ok": affine_phi_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and coord_phi_ok == NUM_PAIRS
            and coord_phi2_ok == NUM_PAIRS
            and jac_equiv_ok == NUM_PAIRS
            and curve_ok == NUM_PAIRS
            and affine_phi_ok == NUM_PAIRS
        ),
    }
    print(
        f"T-8300 secp256k1 madd-2007-bl phi-equivariance verifier: "
        f"phi={coord_phi_ok}/{NUM_PAIRS}, phi^2={coord_phi2_ok}/{NUM_PAIRS}, "
        f"affine={affine_phi_ok}/{NUM_PAIRS}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
