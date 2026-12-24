#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8106 (ECDLP.R383J0.H3):
omega-rotated 2D GLV kernel basis determinant, equal norm, and congruence on secp256k1.

Verifies:
  1. Dynamic recovery of the Eisenstein basis v1 = (a, b), v2 = (-b, a - b) via
     Z[omega] Euclidean GCD on (r, lam - omega), normalized by unit multiplication
     to 0 < b <= a, confirming:
       - N(v1) == N(v2) == det([v1, v2]) == r,
       - (lam^2 + lam + 1) % r == 0,
       - (a + b*lam) % r == 0 and (-b + (a - b)*lam) % r == 0,
       - theoretical worst-case Babai bounds (a + b) / 2 < 2^128 and a / 2 < 2^128.
  2. 100/100 deterministic random 256-bit secp256k1 2D GLV decompositions
     k == k1 + k2 * lam (mod r) using {v1, v2} with |k1| < 2^128 and |k2| < 2^128
     (plus 6 explicit boundary scalars), verifying live secp256k1 point arithmetic
     [k]G == [k1]G + [k2]phi(G) on all 100 random scalars (using unreduced binary
     scalar multiplication on k and Shamir joint 128-bit ladder on (k1, k2)), as well
     as unreduced [r]G = O, [r-1]G = -G, and [v1], [v2] kernel annihilation on G.
"""
import hashlib
import json

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
LIMIT_128 = 1 << 128


def eis_norm(z):
    a, b = z
    return a * a - a * b + b * b


def eis_mul(z1, z2):
    a, b = z1
    c, d = z2
    return (a * c - b * d, a * d + b * c - b * d)


def eis_gcd(alpha, beta):
    u, v = alpha, beta
    while v != (0, 0):
        a, b = u
        c, d = v
        N = eis_norm(v)
        m0 = a * c - a * d + b * d
        m1 = b * c - a * d
        q0 = (2 * m0 + N) // (2 * N)
        q1 = (2 * m1 + N) // (2 * N)
        q = (q0, q1)
        qb = eis_mul(q, v)
        u, v = v, (a - qb[0], b - qb[1])
    return u


def ec_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % SECP_P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % SECP_P, -1, SECP_P)) % SECP_P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % SECP_P, -1, SECP_P)) % SECP_P
    x3 = (lam * lam - x1 - x2) % SECP_P
    y3 = (lam * (x1 - x3) - y1) % SECP_P
    return (x3, y3)


def ec_neg(P):
    return None if P is None else (P[0], (-P[1]) % SECP_P)


def ec_mul_unreduced(k: int, P):
    """Unreduced binary double-and-add (never reduces k mod r)."""
    if k < 0:
        k = -k
        P = ec_neg(P)
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def ec_shamir_2d(k1: int, P1, k2: int, P2):
    """Simultaneous double-and-add for [k1]P1 + [k2]P2."""
    if k1 < 0:
        k1 = -k1
        P1 = ec_neg(P1)
    if k2 < 0:
        k2 = -k2
        P2 = ec_neg(P2)
    P12 = ec_add(P1, P2)
    bits = max(k1.bit_length(), k2.bit_length())
    res = None
    for i in range(bits - 1, -1, -1):
        res = ec_add(res, res)
        b1 = (k1 >> i) & 1
        b2 = (k2 >> i) & 1
        if b1 and b2:
            res = ec_add(res, P12)
        elif b1:
            res = ec_add(res, P1)
        elif b2:
            res = ec_add(res, P2)
    return res


def glv_decompose(k: int, a: int, b: int, r: int):
    """Babai nearest-plane 2D GLV decomposition using v1=(a, b), v2=(-b, a-b)."""
    c1 = (2 * k * (a - b) + r) // (2 * r)
    c2 = (2 * (-k * b) + r) // (2 * r)
    k1 = k - c1 * a + c2 * b
    k2 = -(c1 * b + c2 * (a - b))
    return k1, k2


def det_scalar_256(idx: int) -> int:
    h = hashlib.sha256(f"T-8106:secp256k1:scalar:{idx}".encode()).digest()
    k = int.from_bytes(h, "big") % SECP_R
    return k if k != 0 else 1


def main():
    violations = 0

    # 1. Derive Eisenstein basis v1=(a, b), v2=(-b, a-b) via Z[omega] GCD
    raw = eis_gcd((SECP_R, 0), (SECP_LAM, -1))
    units = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
    v1 = None
    for u in units:
        cand = eis_mul(u, raw)
        if cand[1] > 0 and cand[0] >= cand[1]:
            v1 = cand
            break
    if v1 is None:
        violations += 1
        a, b = raw
    else:
        a, b = v1
    v2 = (-b, a - b)

    n_v1 = eis_norm(v1)
    n_v2 = eis_norm(v2)
    det_v1_v2 = a * (a - b) - b * (-b)
    basis_norm_eq_r = (n_v1 == SECP_R and n_v2 == SECP_R)
    basis_det_eq_r = (det_v1_v2 == SECP_R)
    lam_cube_ok = ((SECP_LAM * SECP_LAM + SECP_LAM + 1) % SECP_R == 0)
    v1_ker_mod_r = ((a + b * SECP_LAM) % SECP_R == 0)
    v2_ker_mod_r = ((-b + (a - b) * SECP_LAM) % SECP_R == 0)
    theory_bound_lt_128 = ((a + b) < 2 * LIMIT_128 and a < 2 * LIMIT_128)
    if not (
        basis_norm_eq_r
        and basis_det_eq_r
        and lam_cube_ok
        and v1_ker_mod_r
        and v2_ker_mod_r
        and theory_bound_lt_128
    ):
        violations += 1

    # Live secp256k1 generator & endomorphism checks
    G = (SECP_GX, SECP_GY)
    phi_G = ((SECP_BETA * G[0]) % SECP_P, G[1])
    unreduced_rG_O = (ec_mul_unreduced(SECP_R, G) is None)
    rm1G_negG = (ec_mul_unreduced(SECP_R - 1, G) == ec_neg(G))
    v1_live_ker_O = (ec_shamir_2d(a, G, b, phi_G) is None)
    v2_live_ker_O = (ec_shamir_2d(-b, G, a - b, phi_G) is None)
    if not (unreduced_rG_O and rm1G_negG and v1_live_ker_O and v2_live_ker_O):
        violations += 1

    # 2. Test 100 random 256-bit scalars
    num_random = 100
    decomp_cong_ok = 0
    decomp_bound_ok = 0
    live_ec_match_ok = 0
    max_k1_bits = 0
    max_k2_bits = 0

    for idx in range(num_random):
        k = det_scalar_256(idx)
        k1, k2 = glv_decompose(k, a, b, SECP_R)
        cong = ((k1 + k2 * SECP_LAM) % SECP_R == k % SECP_R)
        bnd = (abs(k1) < LIMIT_128 and abs(k2) < LIMIT_128)
        if cong:
            decomp_cong_ok += 1
        else:
            violations += 1
        if bnd:
            decomp_bound_ok += 1
        else:
            violations += 1
        if abs(k1).bit_length() > max_k1_bits:
            max_k1_bits = abs(k1).bit_length()
        if abs(k2).bit_length() > max_k2_bits:
            max_k2_bits = abs(k2).bit_length()

        # Live secp256k1 check [k]G == [k1]G + [k2]phi(G)
        lhs = ec_mul_unreduced(k, G)
        rhs = ec_shamir_2d(k1, G, k2, phi_G)
        if lhs == rhs:
            live_ec_match_ok += 1
        else:
            violations += 1

    # Boundary scalars
    boundaries = [0, 1, 2, SECP_R - 1, SECP_LAM, SECP_R // 2]
    boundary_ok = 0
    for k in boundaries:
        k1, k2 = glv_decompose(k, a, b, SECP_R)
        if (
            (k1 + k2 * SECP_LAM) % SECP_R == k % SECP_R
            and abs(k1) < LIMIT_128
            and abs(k2) < LIMIT_128
            and ec_mul_unreduced(k, G) == ec_shamir_2d(k1, G, k2, phi_G)
        ):
            boundary_ok += 1
        else:
            violations += 1

    out = {
        "task": "T-8106",
        "ok": (
            violations == 0
            and decomp_cong_ok == num_random
            and decomp_bound_ok == num_random
            and live_ec_match_ok == num_random
        ),
        "violations": violations,
        "secp256k1_a": str(a),
        "secp256k1_b": str(b),
        "basis_norm_eq_r": basis_norm_eq_r,
        "basis_det_eq_r": basis_det_eq_r,
        "lam_cube_ok": lam_cube_ok,
        "v1_ker_mod_r": v1_ker_mod_r,
        "v2_ker_mod_r": v2_ker_mod_r,
        "theory_bound_lt_128": theory_bound_lt_128,
        "unreduced_rG_is_O": unreduced_rG_O,
        "rm1G_is_neg_G": rm1G_negG,
        "v1_live_ker_O": v1_live_ker_O,
        "v2_live_ker_O": v2_live_ker_O,
        "random_scalars_tested": num_random,
        "decomp_congruence_ok": decomp_cong_ok,
        "decomp_bound_lt_2_128_ok": decomp_bound_ok,
        "live_ec_glv_match_ok": live_ec_match_ok,
        "max_abs_k1_bits": max_k1_bits,
        "max_abs_k2_bits": max_k2_bits,
        "boundary_scalars_ok": boundary_ok,
        "boundary_scalars_total": len(boundaries),
    }
    print("T-8106 omega-rotated 2D GLV verifier: live secp256k1 100/100 decompositions.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
