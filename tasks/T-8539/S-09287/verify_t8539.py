#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8539:
Meloni Co-Z Jacobian addition (ZADDU: 5M+2S, ZADDC: 6M+3S) and Co-Z Joye
double-add ladder on exact secp256k1.
"""

import json
import random

# Exact secp256k1 parameters
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)


def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def aff_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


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
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    return (x3, (lam * (x1 - x3) - y1) % P)


def aff_mul_unreduced(k: int, pt):
    """Exact binary double-and-add with NO modular reduction of k."""
    R = None
    Q = pt
    while k > 0:
        if k & 1:
            R = aff_add(R, Q)
        Q = aff_add(Q, Q)
        k >>= 1
    return R


def to_jac(pt, z: int):
    x, y = pt
    z2 = (z * z) % P
    z3 = (z2 * z) % P
    return ((x * z2) % P, (y * z3) % P, z % P)


def to_aff(J):
    X, Y, Z = J
    if Z % P == 0:
        return None
    iz = pow(Z, -1, P)
    iz2 = (iz * iz) % P
    iz3 = (iz2 * iz) % P
    return ((X * iz2) % P, (Y * iz3) % P)


def zaddu(P1, P2):
    """Meloni Co-Z addition with update: (P1 + P2, P1_tilde) sharing Z3.
    Strictly 5M + 2S (explicit Z3).
    """
    X1, Y1, Z = P1
    X2, Y2, Z2 = P2
    assert Z == Z2
    H = (X2 - X1) % P
    C = (H * H) % P                  # S1
    W1 = (X1 * C) % P                # M1
    W2 = (X2 * C) % P                # M2
    A1 = (Y1 * (W2 - W1)) % P        # M3
    R = (Y2 - Y1) % P
    D = (R * R) % P                  # S2
    X3 = (D - W1 - W2) % P
    Y3 = (R * (W1 - X3) - A1) % P    # M4
    Z3 = (Z * H) % P                 # M5
    return (X3, Y3, Z3), (W1, A1, Z3)


def zaddu_instrumented(P1, P2):
    """Instrumented Meloni ZADDU returning ((P1+P2, P1_tilde), M_count, S_count)."""
    m_cnt = 0
    s_cnt = 0
    X1, Y1, Z = P1
    X2, Y2, Z2 = P2
    assert Z == Z2
    H = (X2 - X1) % P
    C = (H * H) % P; s_cnt += 1
    W1 = (X1 * C) % P; m_cnt += 1
    W2 = (X2 * C) % P; m_cnt += 1
    A1 = (Y1 * (W2 - W1)) % P; m_cnt += 1
    R = (Y2 - Y1) % P
    D = (R * R) % P; s_cnt += 1
    X3 = (D - W1 - W2) % P
    Y3 = (R * (W1 - X3) - A1) % P; m_cnt += 1
    Z3 = (Z * H) % P; m_cnt += 1
    return ((X3, Y3, Z3), (W1, A1, Z3)), m_cnt, s_cnt


def zaddc(P1, P2):
    """Meloni Co-Z conjugate addition: (P1 + P2, P1 - P2) sharing Z3.
    Strictly 6M + 3S (explicit Z3).
    """
    X1, Y1, Z = P1
    X2, Y2, Z2 = P2
    assert Z == Z2
    H = (X2 - X1) % P
    C = (H * H) % P                        # S1
    W1 = (X1 * C) % P                      # M1
    W2 = (X2 * C) % P                      # M2
    A1 = (Y1 * (W2 - W1)) % P              # M3
    R = (Y2 - Y1) % P
    D = (R * R) % P                        # S2
    X3 = (D - W1 - W2) % P
    Y3 = (R * (W1 - X3) - A1) % P          # M4
    R_bar = (-(Y1 + Y2)) % P
    D_bar = (R_bar * R_bar) % P            # S3
    X3_bar = (D_bar - W1 - W2) % P
    Y3_bar = (R_bar * (W1 - X3_bar) - A1) % P  # M5
    Z3 = (Z * H) % P                       # M6
    return (X3, Y3, Z3), (X3_bar, Y3_bar, Z3)


def zaddc_instrumented(P1, P2):
    """Instrumented Meloni ZADDC returning ((P1+P2, P1-P2), M_count, S_count)."""
    m_cnt = 0
    s_cnt = 0
    X1, Y1, Z = P1
    X2, Y2, Z2 = P2
    assert Z == Z2
    H = (X2 - X1) % P
    C = (H * H) % P; s_cnt += 1
    W1 = (X1 * C) % P; m_cnt += 1
    W2 = (X2 * C) % P; m_cnt += 1
    A1 = (Y1 * (W2 - W1)) % P; m_cnt += 1
    R = (Y2 - Y1) % P
    D = (R * R) % P; s_cnt += 1
    X3 = (D - W1 - W2) % P
    Y3 = (R * (W1 - X3) - A1) % P; m_cnt += 1
    R_bar = (-(Y1 + Y2)) % P
    D_bar = (R_bar * R_bar) % P; s_cnt += 1
    X3_bar = (D_bar - W1 - W2) % P
    Y3_bar = (R_bar * (W1 - X3_bar) - A1) % P; m_cnt += 1
    Z3 = (Z * H) % P; m_cnt += 1
    return ((X3, Y3, Z3), (X3_bar, Y3_bar, Z3)), m_cnt, s_cnt


def dblu_affine_a0(pt):
    """Initial Co-Z doubling on a = 0 curve: returns (2*pt, pt_tilde) sharing Z = 2*y."""
    x, y = pt
    A = (x * x) % P
    B_sq = (y * y) % P
    C = (3 * A) % P
    Z2 = (2 * y) % P
    X_pt = (4 * x * B_sq) % P
    Y_pt = (8 * B_sq * B_sq) % P
    X_2p = (C * C - 2 * X_pt) % P
    Y_2p = (C * (X_pt - X_2p) - Y_pt) % P
    return (X_2p, Y_2p, Z2), (X_pt, Y_pt, Z2)


def coz_double_add(A, B):
    """Co-Z Joye double-add: (A, B) -> (2*A + B, B) sharing Z'', via ZADDU + ZADDC."""
    S, A_tilde = zaddu(A, B)         # S = A + B, A_tilde = A
    R_new, B_new = zaddc(S, A_tilde) # R_new = 2*A + B, B_new = B
    return R_new, B_new


def coz_joye_ladder(k: int, base_aff, trace_steps: int = 0):
    """Right-to-left Co-Z Joye double-add ladder for any k >= 3.
    For even k, evaluates odd k_eff = k + 1 via Co-Z ladder and subtracts base_aff.
    If trace_steps > 0, returns (result_aff, step_invariants_passed).
    """
    is_even = (k % 2 == 0)
    k_eff = k + 1 if is_even else k

    # Initialize Co-Z (3*P, P) from DBLU + ZADDU
    P2, P_tilde = dblu_affine_a0(base_aff)
    P3, P_t2 = zaddu(P_tilde, P2)  # P3 = 3*P, P_t2 = P sharing Z

    # Bit 1 selects (R0, R1) = (P, 3P) if k_1 == 0 else (3P, P)
    if (k_eff >> 1) & 1:
        R0, R1 = P3, P_t2
    else:
        R0, R1 = P_t2, P3

    L = k_eff.bit_length()
    invariants_ok = 0
    for i in range(2, L):
        bit = (k_eff >> i) & 1
        if bit == 0:
            R1, R0 = coz_double_add(R1, R0)
        else:
            R0, R1 = coz_double_add(R0, R1)
        if trace_steps > 0 and (i - 1) <= trace_steps:
            # Verify shared Z and algebraic Joye invariants at this step
            if R0[2] == R1[2] and R0[2] != 0:
                m_i = k_eff & ((1 << (i + 1)) - 1)
                a0 = to_aff(R0)
                a1 = to_aff(R1)
                if a0 == aff_mul_unreduced(m_i, base_aff) and aff_add(a0, a1) == aff_mul_unreduced(1 << (i + 1), base_aff):
                    invariants_ok += 1

    res = to_aff(R0)
    if is_even:
        res = aff_add(res, aff_neg(base_aff))
    return res, invariants_ok


def main() -> None:
    violations = 0
    rng = random.Random(20261225)

    # Certify secp256k1 inline (unreduced [N]G = O and [N - 1]G = -G)
    if not on_curve(G):
        violations += 1
    if aff_mul_unreduced(N, G) is not None:
        violations += 1
    if aff_mul_unreduced(N - 1, G) != aff_neg(G):
        violations += 1

    # Instrument ZADDU and ZADDC operation counts
    P_i = to_jac(G, 123456789)
    Q_i = to_jac(aff_add(G, G), 123456789)
    (U_sum, U_pt), zaddu_m, zaddu_s = zaddu_instrumented(P_i, Q_i)
    (C_sum, C_dif), zaddc_m, zaddc_s = zaddc_instrumented(P_i, Q_i)
    if (zaddu_m, zaddu_s) != (5, 2) or (zaddc_m, zaddc_s) != (6, 3):
        violations += 1
    if U_sum[2] != U_pt[2] or C_sum[2] != C_dif[2]:
        violations += 1

    # (a) & (b): 200 deterministic random pairs lifted to shared random nontrivial Z in F_p^*
    n_pairs = 200
    zaddu_shared_z_passed = 0
    zaddu_sum_passed = 0
    zaddu_update_passed = 0
    zaddc_shared_z_passed = 0
    zaddc_sum_passed = 0
    zaddc_diff_passed = 0

    for _ in range(n_pairs):
        k1 = rng.randrange(1, N - 1)
        k2 = rng.randrange(1, N - 1)
        while k1 == k2 or (k1 + k2) % N == 0:
            k2 = rng.randrange(1, N - 1)
        P_aff = aff_mul_unreduced(k1, G)
        Q_aff = aff_mul_unreduced(k2, G)
        z = rng.randrange(2, P)
        P_jac = to_jac(P_aff, z)
        Q_jac = to_jac(Q_aff, z)

        ref_sum = aff_add(P_aff, Q_aff)
        ref_diff = aff_add(P_aff, aff_neg(Q_aff))

        R_sum, P_tilde = zaddu(P_jac, Q_jac)
        if R_sum[2] == P_tilde[2] and R_sum[2] != 0:
            zaddu_shared_z_passed += 1
        else:
            violations += 1
        if to_aff(R_sum) == ref_sum:
            zaddu_sum_passed += 1
        else:
            violations += 1
        if to_aff(P_tilde) == P_aff:
            zaddu_update_passed += 1
        else:
            violations += 1

        C_p, C_m = zaddc(P_jac, Q_jac)
        if C_p[2] == C_m[2] and C_p[2] != 0:
            zaddc_shared_z_passed += 1
        else:
            violations += 1
        if to_aff(C_p) == ref_sum:
            zaddc_sum_passed += 1
        else:
            violations += 1
        if to_aff(C_m) == ref_diff:
            zaddc_diff_passed += 1
        else:
            violations += 1

    # (c) 100-step Co-Z Joye double-add ladder verifying Co-Z & Joye invariant at every step
    # Use a 102-bit odd scalar so the loop executes exactly 100 DA steps (i = 2..101)
    k_100 = (1 << 101) | (rng.getrandbits(100) << 1) | 1
    res_100, step_invariants_passed = coz_joye_ladder(k_100, G, trace_steps=100)
    ladder_100_final_ok = (res_100 == aff_mul_unreduced(k_100, G))
    if not ladder_100_final_ok or step_invariants_passed != 100:
        violations += 1

    # (d) 50 random 256-bit scalars (both odd and even in [2^255, N-1]) matching affine [k]G
    n_scalars = 50
    scalars_256_passed = 0
    for idx in range(n_scalars):
        k = rng.randrange(1 << 254, N - 2)
        # Ensure mix of odd and even scalars
        if idx % 2 == 0:
            k |= 1
        else:
            k &= ~1
        res_coz, _ = coz_joye_ladder(k, G)
        res_aff = aff_mul_unreduced(k, G)
        if res_coz == res_aff:
            scalars_256_passed += 1
        else:
            violations += 1

    result = {
        "task_id": "T-8539",
        "zaddu_M": zaddu_m,
        "zaddu_S": zaddu_s,
        "zaddc_M": zaddc_m,
        "zaddc_S": zaddc_s,
        "std_jac_add_M": 11,
        "std_jac_add_S": 5,
        "zaddu_M_saved_vs_11M5S": 11 - zaddu_m,
        "zaddu_S_saved_vs_11M5S": 5 - zaddu_s,
        "pairs_tested": n_pairs,
        "zaddu_shared_z_passed": zaddu_shared_z_passed,
        "zaddu_sum_passed": zaddu_sum_passed,
        "zaddu_update_passed": zaddu_update_passed,
        "zaddc_shared_z_passed": zaddc_shared_z_passed,
        "zaddc_sum_passed": zaddc_sum_passed,
        "zaddc_diff_passed": zaddc_diff_passed,
        "joye_100step_invariants_passed": step_invariants_passed,
        "joye_100step_final_ok": ladder_100_final_ok,
        "scalars_256b_tested": n_scalars,
        "scalars_256b_passed": scalars_256_passed,
        "violations": violations,
        "all_passed": violations == 0,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
