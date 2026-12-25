#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8661:
Okamoto 2-base identification protocol on exact certified secp256k1:
  - Public bases G and H = alpha * G for a known 256-bit trapdoor alpha in [1, n-1]
  - Public key Y = x1*G + x2*H, commitment A = r1*G + r2*H
  - Responses (s1, s2) = (r1 + c*x1, r2 + c*x2) mod n, verify s1*G + s2*H == A + c*Y
Across 50 deterministic keypairs:
  (a) 100% honest acceptance and 100% tampered-transcript rejection (4 tamper modes)
  (b) 2-transcript rewinding (c1 != c2) on the same commitment A extracts valid
      witness (x1*, x2*) with x1*G + x2*H == Y on 100% of trials
  (c) Alternate representation (x1', x2') = (x1 + alpha*t, x2 - t) mod n for the
      same public key Y is rewound to (x1'*, x2'*), and the witness-difference
      extractor (x1 - x1'*) * (x2'* - x2)^(-1) mod n recovers exact 256-bit
      alpha = log_G H (verified both numerically and via alpha_ext * G == H)
      on 100% of trials.
"""
import json
import random

# Exact secp256k1 parameters (y^2 = x^3 + 7 over F_p)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
NEG_G = (GX, (-GY) % P)


def is_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 7)) % P == 0


def jac_from_aff(pt):
    return None if pt is None else (pt[0], pt[1], 1)


def aff_from_jac(jpt):
    if jpt is None or jpt[2] == 0:
        return None
    X, Y, Z = jpt
    zi = pow(Z, P - 2, P)
    zi2 = (zi * zi) % P
    zi3 = (zi2 * zi) % P
    return ((X * zi2) % P, (Y * zi3) % P)


def jac_double(jpt):
    if jpt is None or jpt[1] == 0 or jpt[2] == 0:
        return None
    X1, Y1, Z1 = jpt
    A = (X1 * X1) % P
    B = (Y1 * Y1) % P
    C = (B * B) % P
    D = (4 * X1 * B) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    X1, Y1, Z1 = p1
    X2, Y2, Z2 = p2
    Z1Z1 = (Z1 * Z1) % P
    Z2Z2 = (Z2 * Z2) % P
    U1 = (X1 * Z2Z2) % P
    U2 = (X2 * Z1Z1) % P
    S1 = (Y1 * Z2 * Z2Z2) % P
    S2 = (Y2 * Z1 * Z1Z1) % P
    if U1 == U2:
        if S1 == S2:
            return jac_double(p1)
        return None
    H = (U2 - U1) % P
    I = (4 * H * H) % P
    J = (H * I) % P
    r = (2 * (S2 - S1)) % P
    V = (U1 * I) % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * S1 * J) % P
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H) % P
    return (X3, Y3, Z3)


def aff_add(p1, p2):
    return aff_from_jac(jac_add(jac_from_aff(p1), jac_from_aff(p2)))


def scalar_mul_unreduced(k: int, pt):
    """Exact unreduced MSB-first binary double-and-add (never reduces k mod n)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        pt = (pt[0], (-pt[1]) % P)
        k = -k
    base = jac_from_aff(pt)
    bits = bin(k)[2:]
    acc = base
    for ch in bits[1:]:
        acc = jac_double(acc)
        if ch == "1":
            acc = jac_add(acc, base)
    return aff_from_jac(acc)


def shamir_mul2(k1: int, p1, k2: int, p2):
    """Exact Shamir simultaneous double-and-add for k1*p1 + k2*p2 (k1, k2 >= 0)."""
    if k1 == 0:
        return scalar_mul_unreduced(k2, p2)
    if k2 == 0:
        return scalar_mul_unreduced(k1, p1)
    j1 = jac_from_aff(p1)
    j2 = jac_from_aff(p2)
    j12 = jac_add(j1, j2)
    blen = max(k1.bit_length(), k2.bit_length())
    acc = None
    for bit in range(blen - 1, -1, -1):
        if acc is not None:
            acc = jac_double(acc)
        b1 = (k1 >> bit) & 1
        b2 = (k2 >> bit) & 1
        if b1 and b2:
            acc = jac_add(acc, j12)
        elif b1:
            acc = jac_add(acc, j1)
        elif b2:
            acc = jac_add(acc, j2)
    return aff_from_jac(acc)


def okamoto_verify(Y, A, c: int, s1: int, s2: int, H) -> bool:
    if not (is_on_curve(Y) and is_on_curve(A)):
        return False
    lhs = shamir_mul2(s1, G, s2, H)
    rhs = aff_add(A, scalar_mul_unreduced(c, Y))
    return lhs == rhs


def okamoto_extract(c1: int, s1_1: int, s2_1: int, c2: int, s1_2: int, s2_2: int):
    inv_dc = pow((c1 - c2) % N, N - 2, N)
    x1_star = ((s1_1 - s1_2) * inv_dc) % N
    x2_star = ((s2_1 - s2_2) * inv_dc) % N
    return x1_star, x2_star


def main() -> None:
    violations = 0
    rng = random.Random(20268661)

    # 1. Certify secp256k1 generator G (unreduced [n]G = O, [n-1]G = -G)
    g_on_curve = 1 if is_on_curve(G) else 0
    ng = scalar_mul_unreduced(N, G)
    nm1g = scalar_mul_unreduced(N - 1, G)
    g_order_ok = 1 if (ng is None and nm1g == NEG_G) else 0
    if not (g_on_curve and g_order_ok):
        violations += 1

    # 2. Construct second base H = alpha * G for a known 256-bit trapdoor alpha
    alpha = rng.randrange(1, N)
    H = scalar_mul_unreduced(alpha, G)
    h_on_curve = 1 if (H is not None and is_on_curve(H)) else 0
    nh = scalar_mul_unreduced(N, H)
    h_order_ok = 1 if (nh is None and H != G) else 0
    if not (h_on_curve and h_order_ok):
        violations += 1

    n_trials = 50
    honest_accept = 0
    tamper_s1_reject = 0
    tamper_s2_reject = 0
    tamper_c_reject = 0
    tamper_a_reject = 0
    rewind_valid_witness_ok = 0
    rewind_exact_witness_ok = 0
    alt_rep_same_y_ok = 0
    alt_rep_honest_accept = 0
    alt_rewind_valid_witness_ok = 0
    alt_rep_distinct_ok = 0
    log_g_h_exact_ok = 0
    log_g_h_curve_check_ok = 0

    for _ in range(n_trials):
        # Generate keypair (x1, x2) and public key Y = x1*G + x2*H
        x1 = rng.randrange(1, N)
        x2 = rng.randrange(1, N)
        Y = shamir_mul2(x1, G, x2, H)
        if Y is None or not is_on_curve(Y):
            violations += 1
            continue

        # Prover commitment A = r1*G + r2*H
        r1 = rng.randrange(1, N)
        r2 = rng.randrange(1, N)
        A = shamir_mul2(r1, G, r2, H)

        # Two distinct challenges c1 != c2
        c1 = rng.randrange(1, N)
        c2 = rng.randrange(1, N)
        while c2 == c1:
            c2 = rng.randrange(1, N)

        s1_1 = (r1 + c1 * x1) % N
        s2_1 = (r2 + c1 * x2) % N
        s1_2 = (r1 + c2 * x1) % N
        s2_2 = (r2 + c2 * x2) % N

        # (a) Honest transcript verification
        if okamoto_verify(Y, A, c1, s1_1, s2_1, H) and okamoto_verify(Y, A, c2, s1_2, s2_2, H):
            honest_accept += 1
        else:
            violations += 1

        # (a) Tampered transcripts (4 modes)
        if not okamoto_verify(Y, A, c1, (s1_1 + 1) % N, s2_1, H):
            tamper_s1_reject += 1
        else:
            violations += 1
        if not okamoto_verify(Y, A, c1, s1_1, (s2_1 + 1) % N, H):
            tamper_s2_reject += 1
        else:
            violations += 1
        if not okamoto_verify(Y, A, (c1 + 1) % N, s1_1, s2_1, H):
            tamper_c_reject += 1
        else:
            violations += 1
        if not okamoto_verify(Y, aff_add(A, G), c1, s1_1, s2_1, H):
            tamper_a_reject += 1
        else:
            violations += 1

        # (b) Rewinding witness extraction from (c1, s1_1, s2_1) and (c2, s1_2, s2_2)
        x1_star, x2_star = okamoto_extract(c1, s1_1, s2_1, c2, s1_2, s2_2)
        if shamir_mul2(x1_star, G, x2_star, H) == Y:
            rewind_valid_witness_ok += 1
        else:
            violations += 1
        if (x1_star, x2_star) == (x1, x2):
            rewind_exact_witness_ok += 1
        else:
            violations += 1

        # (c) Alternate representation (x1', x2') = (x1 + alpha*t, x2 - t) mod n
        t = rng.randrange(1, N)
        x1_alt = (x1 + alpha * t) % N
        x2_alt = (x2 - t) % N
        Y_alt = shamir_mul2(x1_alt, G, x2_alt, H)
        if Y_alt == Y:
            alt_rep_same_y_ok += 1
        else:
            violations += 1

        # Rewind a prover holding the alternate representation (x1', x2') on the same Y
        r1_alt = rng.randrange(1, N)
        r2_alt = rng.randrange(1, N)
        A_alt = shamir_mul2(r1_alt, G, r2_alt, H)
        ca1 = rng.randrange(1, N)
        ca2 = rng.randrange(1, N)
        while ca2 == ca1:
            ca2 = rng.randrange(1, N)
        sa1_1 = (r1_alt + ca1 * x1_alt) % N
        sa2_1 = (r2_alt + ca1 * x2_alt) % N
        sa1_2 = (r1_alt + ca2 * x1_alt) % N
        sa2_2 = (r2_alt + ca2 * x2_alt) % N

        if okamoto_verify(Y, A_alt, ca1, sa1_1, sa2_1, H) and okamoto_verify(Y, A_alt, ca2, sa1_2, sa2_2, H):
            alt_rep_honest_accept += 1
        else:
            violations += 1

        x1_ext, x2_ext = okamoto_extract(ca1, sa1_1, sa2_1, ca2, sa1_2, sa2_2)
        if shamir_mul2(x1_ext, G, x2_ext, H) == Y:
            alt_rewind_valid_witness_ok += 1
        else:
            violations += 1

        if (x1_ext, x2_ext) != (x1_star, x2_star) and x2_ext != x2_star:
            alt_rep_distinct_ok += 1
        else:
            violations += 1
            continue

        # Witness-difference extractor: log_G H = (x1* - x1_ext) * (x2_ext - x2*)^(-1) mod n
        alpha_ext = ((x1_star - x1_ext) * pow((x2_ext - x2_star) % N, N - 2, N)) % N
        if alpha_ext == alpha:
            log_g_h_exact_ok += 1
        else:
            violations += 1
        if scalar_mul_unreduced(alpha_ext, G) == H:
            log_g_h_curve_check_ok += 1
        else:
            violations += 1

    res = {
        "alpha_hex": hex(alpha),
        "alt_rep_distinct_ok": alt_rep_distinct_ok,
        "alt_rep_honest_accept": alt_rep_honest_accept,
        "alt_rep_same_y_ok": alt_rep_same_y_ok,
        "alt_rewind_valid_witness_ok": alt_rewind_valid_witness_ok,
        "g_on_curve": g_on_curve,
        "g_order_ok": g_order_ok,
        "h_on_curve": h_on_curve,
        "h_order_ok": h_order_ok,
        "honest_accept": honest_accept,
        "log_g_h_curve_check_ok": log_g_h_curve_check_ok,
        "log_g_h_exact_ok": log_g_h_exact_ok,
        "n_trials": n_trials,
        "rewind_exact_witness_ok": rewind_exact_witness_ok,
        "rewind_valid_witness_ok": rewind_valid_witness_ok,
        "tamper_a_reject": tamper_a_reject,
        "tamper_c_reject": tamper_c_reject,
        "tamper_s1_reject": tamper_s1_reject,
        "tamper_s2_reject": tamper_s2_reject,
        "total_tamper_reject": tamper_s1_reject + tamper_s2_reject + tamper_c_reject + tamper_a_reject,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
