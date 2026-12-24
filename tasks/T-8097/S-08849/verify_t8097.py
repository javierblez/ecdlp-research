#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8097:
Barrett modular reduction (R = 2^512, mu = floor(R / p), q = (x * mu) >> 512,
r = x - q * p, single conditional subtraction) on:
1. NIST P-256 (p = 2^256 - 2^224 + 2^192 + 2^96 - 1):
   - 1000 deterministic random products a * b + 10 boundary cases (0, 1, p-1, (p-1)^2, etc.);
   - Zero % p or // p inside barrett_reduce;
   - Verifies 0 <= r < 2*p and exact match with x % p after at most one conditional subtraction;
   - Certifies NIST P-256 generator order [n]G = O & [n - 1]G = -G (unreduced) using Barrett mul.
2. secp256k1 (p = 2^256 - 2^32 - 977):
   - 1000 deterministic random products a * b + 10 boundary cases;
   - Verifies 0 <= r < 2*p and exact match with x % p after at most one conditional subtraction;
   - Certifies secp256k1 generator order [n]G = O & [n - 1]G = -G (unreduced) using Barrett mul.

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import time

R_SHIFT = 512
R_BARRETT = 1 << R_SHIFT

# --- NIST P-256 ---
P256_P = (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1
P256_A = P256_P - 3
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
P256_GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
P256_N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551

# --- secp256k1 ---
SECP_P = (1 << 256) - (1 << 32) - 977
SECP_A = 0
SECP_B = 7
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def barrett_reduce(x, p, mu):
    """Division-free Barrett reduction for 0 <= x < 2^512 (zero % p or // p).
    Returns (r_raw, r_final, did_cond_sub)."""
    q = (x * mu) >> R_SHIFT
    r_raw = x - q * p
    if r_raw >= p:
        return r_raw, r_raw - p, True
    return r_raw, r_raw, False


def det_field_elem(tag, p):
    h = int.from_bytes(hashlib.sha256(tag.encode("ascii")).digest(), "big")
    return h % p


def jac_dbl_barrett(J, a_curve, p, mu):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    _, Y2, _ = barrett_reduce(Y * Y, p, mu)
    _, S, _ = barrett_reduce(4 * X * Y2, p, mu)
    _, X2, _ = barrett_reduce(X * X, p, mu)
    if a_curve == 0:
        M = 3 * X2
        while M >= p:
            M -= p
    else:
        _, Z2, _ = barrett_reduce(Z * Z, p, mu)
        _, Z4, _ = barrett_reduce(Z2 * Z2, p, mu)
        _, M, _ = barrett_reduce(3 * X2 + a_curve * Z4, p, mu)
    _, M2, _ = barrett_reduce(M * M, p, mu)
    X3 = (M2 - 2 * S) % p
    _, Y4, _ = barrett_reduce(Y2 * Y2, p, mu)
    _, MY, _ = barrett_reduce(M * ((S - X3) % p), p, mu)
    Y3 = (MY - 8 * Y4) % p
    _, Z3, _ = barrett_reduce(2 * Y * Z, p, mu)
    return (X3, Y3, Z3)


def jac_madd_barrett(J, Q, a_curve, p, mu):
    if J is None or J[2] == 0:
        return (Q[0], Q[1], 1)
    X1, Y1, Z1 = J
    x2, y2 = Q
    _, Z1Z1, _ = barrett_reduce(Z1 * Z1, p, mu)
    _, U2, _ = barrett_reduce(x2 * Z1Z1, p, mu)
    _, Z1Z1Z1, _ = barrett_reduce(Z1 * Z1Z1, p, mu)
    _, S2, _ = barrett_reduce(y2 * Z1Z1Z1, p, mu)
    H = (U2 - X1) % p
    rv = (S2 - Y1) % p
    if H == 0:
        return jac_dbl_barrett(J, a_curve, p, mu) if rv == 0 else (1, 1, 0)
    _, HH, _ = barrett_reduce(H * H, p, mu)
    _, HHH, _ = barrett_reduce(H * HH, p, mu)
    _, V, _ = barrett_reduce(X1 * HH, p, mu)
    _, r2, _ = barrett_reduce(rv * rv, p, mu)
    X3 = (r2 - HHH - 2 * V) % p
    _, rVX, _ = barrett_reduce(rv * ((V - X3) % p), p, mu)
    _, Y1HHH, _ = barrett_reduce(Y1 * HHH, p, mu)
    Y3 = (rVX - Y1HHH) % p
    _, Z3, _ = barrett_reduce(Z1 * H, p, mu)
    return (X3, Y3, Z3)


def jac_to_aff_barrett(J, p, mu):
    if J is None or J[2] == 0:
        return None
    X, Y, Z = J
    zi = pow(Z, -1, p)
    _, z2, _ = barrett_reduce(zi * zi, p, mu)
    _, z3, _ = barrett_reduce(z2 * zi, p, mu)
    _, xa, _ = barrett_reduce(X * z2, p, mu)
    _, ya, _ = barrett_reduce(Y * z3, p, mu)
    return (xa, ya)


def ec_mul_unreduced_barrett(k, Pt, a_curve, p, mu):
    """Unreduced binary Jacobian ladder using Barrett reduction (never performs k %= n)."""
    if k == 0 or Pt is None:
        return None
    acc = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl_barrett(acc, a_curve, p, mu)
        if bit == "1":
            acc = jac_madd_barrett(acc, Pt, a_curve, p, mu)
    return jac_to_aff_barrett(acc, p, mu)


def test_curve_barrett(name, p, a_curve, b_curve, G, n_ord):
    violations = 0
    mu = R_BARRETT // p
    if not (mu * p <= R_BARRETT < (mu + 1) * p and p * p < R_BARRETT):
        violations += 1

    # 1000 deterministic random products a * b
    rand_ok = 0
    cond_subs = 0
    for i in range(1000):
        av = det_field_elem(f"T-8097:{name}:a:{i}", p)
        bv = det_field_elem(f"T-8097:{name}:b:{i}", p)
        x = av * bv
        r_raw, r_final, did_sub = barrett_reduce(x, p, mu)
        if did_sub:
            cond_subs += 1
        if 0 <= r_raw < 2 * p and 0 <= r_final < p and r_final == x % p:
            rand_ok += 1
        else:
            violations += 1

    # 10 adversarial boundary values in [0, R_BARRETT - 1] (includes exact multiples triggering cond-sub)
    boundary_xs = [
        0, 1, p - 1, p, p + 1, 2 * p - 1, 2 * p,
        (p - 1) * (p - 1), p * p - 1, R_BARRETT - 1,
    ]
    boundary_ok = 0
    boundary_subs = 0
    for x in boundary_xs:
        r_raw, r_final, did_sub = barrett_reduce(x, p, mu)
        if did_sub:
            boundary_subs += 1
        if 0 <= r_raw < 2 * p and 0 <= r_final < p and r_final == x % p:
            boundary_ok += 1
        else:
            violations += 1
    if boundary_subs == 0:
        violations += 1

    # Unreduced generator order check using Barrett multiplication
    order_ok = (
        (G[1] * G[1] - (pow(G[0], 3, p) + a_curve * G[0] + b_curve)) % p == 0
        and ec_mul_unreduced_barrett(n_ord, G, a_curve, p, mu) is None
        and ec_mul_unreduced_barrett(n_ord - 1, G, a_curve, p, mu) == (G[0], (-G[1]) % p)
    )
    if not order_ok:
        violations += 1

    return rand_ok, boundary_ok, cond_subs, order_ok, violations


def main():
    t0 = time.perf_counter()
    p256_rand, p256_bnd, p256_subs, p256_ord, p256_v = test_curve_barrett(
        "P256", P256_P, P256_A, P256_B, (P256_GX, P256_GY), P256_N
    )
    secp_rand, secp_bnd, secp_subs, secp_ord, secp_v = test_curve_barrett(
        "secp256k1", SECP_P, SECP_A, SECP_B, (SECP_GX, SECP_GY), SECP_N
    )
    violations = p256_v + secp_v

    res = {
        "barrett_shift_bits": R_SHIFT,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": (
            violations == 0
            and p256_rand == 1000
            and secp_rand == 1000
            and p256_bnd == 10
            and secp_bnd == 10
            and p256_ord
            and secp_ord
        ),
        "p256_barrett_order_checked_unreduced": p256_ord,
        "p256_boundary_exact": p256_bnd,
        "p256_cond_sub_count": p256_subs,
        "p256_random_exact": p256_rand,
        "p256_random_trials": 1000,
        "secp256k1_barrett_order_checked_unreduced": secp_ord,
        "secp256k1_boundary_exact": secp_bnd,
        "secp256k1_cond_sub_count": secp_subs,
        "secp256k1_random_exact": secp_rand,
        "secp256k1_random_trials": 1000,
        "task": "T-8097",
        "violations": violations,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8097 Barrett Reduction (R=2^{R_SHIFT}): "
        f"P-256={p256_rand}/1000 rand + {p256_bnd}/10 bnd (cond_subs={p256_subs}, unred_ord={p256_ord}); "
        f"secp256k1={secp_rand}/1000 rand + {secp_bnd}/10 bnd (cond_subs={secp_subs}, unred_ord={secp_ord}); "
        f"violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
