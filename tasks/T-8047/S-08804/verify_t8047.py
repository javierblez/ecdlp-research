#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8047 (ECDH-SelfRed.1):
Live secp256k1 verification of:
  1. Additive ElGamal list homomorphism (50 lists x 10 ciphertexts = 500 encs);
  2. CDH-from-Squaring-CDH via both 3-call and 2-call polarization (100 trials),
     plus exact integer divisibility r | (uInv * ((a+b)^2 - (a-b)^2) - a*b);
  3. Inverse-CDH-to-Squaring-CDH-to-CDH reduction (100 trials) plus exact
     integer divisibility r | ((wInv - a) - a^2);
  4. ECDLP random self-reducibility blinding/unblinding (100 trials).

All secp256k1 parameters inline; unreduced [r]G = O and [r-1]G = -G verified.
Emits flat timing-free scalar ECDLP_RESULT_JSON. No ECDLP complexity claims.
"""
import hashlib
import json
import time

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_G = (SECP_GX, SECP_GY)


def jac_dbl(J, p):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    Y2 = (Y * Y) % p
    S = (4 * X * Y2) % p
    M = (3 * X * X) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)


def jac_add(J1, J2, p):
    X1, Y1, Z1 = J1
    X2, Y2, Z2 = J2
    if Z1 == 0:
        return J2
    if Z2 == 0:
        return J1
    Z1Z1 = (Z1 * Z1) % p
    Z2Z2 = (Z2 * Z2) % p
    U1 = (X1 * Z2Z2) % p
    U2 = (X2 * Z1Z1) % p
    S1 = (Y1 * Z2 * Z2Z2) % p
    S2 = (Y2 * Z1 * Z1Z1) % p
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    if H == 0:
        if R == 0:
            return jac_dbl(J1, p)
        return (1, 1, 0)
    HH = (H * H) % p
    HHH = (H * HH) % p
    V = (U1 * HH) % p
    X3 = (R * R - HHH - 2 * V) % p
    Y3 = (R * (V - X3) - S1 * HHH) % p
    Z3 = (Z1 * Z2 * H) % p
    return (X3, Y3, Z3)


def jac_to_aff(J, p):
    X, Y, Z = J
    if Z == 0:
        return None
    zi = pow(Z, -1, p)
    z2 = (zi * zi) % p
    z3 = (z2 * zi) % p
    return ((X * z2) % p, (Y * z3) % p)


def ec_mul_unreduced(k, P, p):
    if P is None or k == 0:
        return None
    acc = (1, 1, 0)
    base = (P[0], P[1], 1)
    while k > 0:
        if k & 1:
            acc = jac_add(acc, base, p)
        base = jac_dbl(base, p)
        k >>= 1
    return jac_to_aff(acc, p)


def ec_add_aff(P1, P2, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    return jac_to_aff(jac_add((P1[0], P1[1], 1), (P2[0], P2[1], 1), p), p)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_sub_aff(P1, P2, p):
    return ec_add_aff(P1, ec_neg(P2, p), p)


def det_scalar(tag, r):
    h = int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big")
    return 1 + (h % (r - 1))


def main():
    t0 = time.perf_counter()
    violations = 0

    # Certify secp256k1 base point & order r (unreduced)
    if (SECP_GY * SECP_GY - (pow(SECP_GX, 3, SECP_P) + SECP_B)) % SECP_P != 0:
        violations += 1
    if ec_mul_unreduced(SECP_R, SECP_G, SECP_P) is not None:
        violations += 1
    if ec_mul_unreduced(SECP_R - 1, SECP_G, SECP_P) != ec_neg(SECP_G, SECP_P):
        violations += 1

    # 1. ElGamal list homomorphism: 50 lists x 10 ciphertexts = 500 encryptions
    elgamal_list_ok = 0
    elgamal_total_encs = 0
    for idx in range(50):
        d = det_scalar(f"T-8047:elg:d:{idx}", SECP_R)
        PK = ec_mul_unreduced(d, SECP_G, SECP_P)
        agg_c1 = None
        agg_c2 = None
        sum_k = 0
        sum_M = None
        for j in range(10):
            k = det_scalar(f"T-8047:elg:k:{idx}:{j}", SECP_R)
            m_sc = det_scalar(f"T-8047:elg:m:{idx}:{j}", SECP_R)
            M = ec_mul_unreduced(m_sc, SECP_G, SECP_P)
            c1 = ec_mul_unreduced(k, SECP_G, SECP_P)
            c2 = ec_add_aff(M, ec_mul_unreduced(k, PK, SECP_P), SECP_P)
            agg_c1 = ec_add_aff(agg_c1, c1, SECP_P)
            agg_c2 = ec_add_aff(agg_c2, c2, SECP_P)
            sum_k = (sum_k + k) % SECP_R
            sum_M = ec_add_aff(sum_M, M, SECP_P)
            elgamal_total_encs += 1
        exp_c1 = ec_mul_unreduced(sum_k, SECP_G, SECP_P)
        exp_c2 = ec_add_aff(sum_M, ec_mul_unreduced(sum_k, PK, SECP_P), SECP_P)
        dec_M = ec_sub_aff(agg_c2, ec_mul_unreduced(d, agg_c1, SECP_P), SECP_P)
        if agg_c1 == exp_c1 and agg_c2 == exp_c2 and dec_M == sum_M:
            elgamal_list_ok += 1
        else:
            violations += 1

    # 2. CDH-from-Squaring-CDH (3-call & 2-call polarization) + InvCDH-to-SqCDH
    inv2 = pow(2, -1, SECP_R)
    inv4 = pow(4, -1, SECP_R)
    sq_cdh_3call_ok = 0
    sq_cdh_2call_ok = 0
    pol_div_ok = 0
    inv_cdh_ok = 0
    inv_cdh_div_ok = 0
    selfred_ok = 0

    for idx in range(100):
        a = det_scalar(f"T-8047:a:{idx}", SECP_R)
        b = det_scalar(f"T-8047:b:{idx}", SECP_R)
        abG = ec_mul_unreduced((a * b) % SECP_R, SECP_G, SECP_P)

        # Simulated Squaring-CDH oracle outputs: [(a+b)^2]G, [(a-b)^2]G, [a^2]G, [b^2]G
        sq_ab_plus = ec_mul_unreduced(((a + b) * (a + b)) % SECP_R, SECP_G, SECP_P)
        sq_ab_minus = ec_mul_unreduced(((a - b) * (a - b)) % SECP_R, SECP_G, SECP_P)
        sq_a = ec_mul_unreduced((a * a) % SECP_R, SECP_G, SECP_P)
        sq_b = ec_mul_unreduced((b * b) % SECP_R, SECP_G, SECP_P)

        # 3-call polarization
        diff3 = ec_sub_aff(ec_sub_aff(sq_ab_plus, sq_a, SECP_P), sq_b, SECP_P)
        got3 = ec_mul_unreduced(inv2, diff3, SECP_P)
        if got3 == abG:
            sq_cdh_3call_ok += 1
        else:
            violations += 1

        # 2-call polarization
        diff2 = ec_sub_aff(sq_ab_plus, sq_ab_minus, SECP_P)
        got2 = ec_mul_unreduced(inv4, diff2, SECP_P)
        if got2 == abG:
            sq_cdh_2call_ok += 1
        else:
            violations += 1

        # Exact integer divisibility: r | (inv4 * ((a+b)^2 - (a-b)^2) - a*b)
        if (inv4 * ((a + b) ** 2 - (a - b) ** 2) - a * b) % SECP_R == 0:
            pol_div_ok += 1
        else:
            violations += 1

        # Inverse-CDH -> Squaring-CDH check: (a^-1 - (a+1)^-1)^-1 - a == a^2 (mod r)
        aInv = pow(a, -1, SECP_R)
        a1Inv = pow((a + 1) % SECP_R, -1, SECP_R)
        wInv = pow((aInv - a1Inv) % SECP_R, -1, SECP_R)
        a2_from_inv = (wInv - a) % SECP_R
        if ec_mul_unreduced(a2_from_inv, SECP_G, SECP_P) == sq_a:
            inv_cdh_ok += 1
        else:
            violations += 1
        if ((wInv - a) - a * a) % SECP_R == 0:
            inv_cdh_div_ok += 1
        else:
            violations += 1

        # 4. ECDLP random self-reducibility
        d = det_scalar(f"T-8047:sr:d:{idx}", SECP_R)
        u = det_scalar(f"T-8047:sr:u:{idx}", SECP_R)
        v = det_scalar(f"T-8047:sr:v:{idx}", SECP_R)
        Q = ec_mul_unreduced(d, SECP_G, SECP_P)
        Q_blind = ec_add_aff(
            ec_mul_unreduced(u, Q, SECP_P),
            ec_mul_unreduced(v, SECP_G, SECP_P),
            SECP_P,
        )
        d_prime = (u * d + v) % SECP_R
        Q_blind_exp = ec_mul_unreduced(d_prime, SECP_G, SECP_P)
        d_unblind = (pow(u, -1, SECP_R) * (d_prime - v)) % SECP_R
        if Q_blind == Q_blind_exp and d_unblind == d:
            selfred_ok += 1
        else:
            violations += 1

    res = {
        "cdh_2call_pol_divisibility_checks": pol_div_ok,
        "cdh_from_sq_2call_matches": sq_cdh_2call_ok,
        "cdh_from_sq_3call_matches": sq_cdh_3call_ok,
        "ecdlp_random_self_red_matches": selfred_ok,
        "elgamal_list_homomorphism_matches": elgamal_list_ok,
        "elgamal_total_encryptions": elgamal_total_encs,
        "inv_cdh_divisibility_checks": inv_cdh_div_ok,
        "inv_cdh_to_sq_matches": inv_cdh_ok,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": (
            violations == 0
            and elgamal_list_ok == 50
            and sq_cdh_3call_ok == 100
            and sq_cdh_2call_ok == 100
            and pol_div_ok == 100
            and inv_cdh_ok == 100
            and inv_cdh_div_ok == 100
            and selfred_ok == 100
        ),
        "secp256k1_order_checked_unreduced": True,
        "task": "T-8047",
        "violations": violations,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8047 ECDH-SelfRed.1 on secp256k1: elgamal={elgamal_list_ok}/50 ({elgamal_total_encs} encs), "
        f"sq3={sq_cdh_3call_ok}/100, sq2={sq_cdh_2call_ok}/100, pol_div={pol_div_ok}/100, "
        f"inv_cdh={inv_cdh_ok}/100, selfred={selfred_ok}/100, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
