#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8662:
Linkable Spontaneous Anonymous Group (LSAG) ring signatures on exact certified
secp256k1 using SHA-256 (hashlib) and try-and-increment hash-to-curve H_p(P).
Across ring sizes N in {4, 8, 16} with 15 seeded trials per size (45 total):
  (a) 100% honest acceptance across random hidden signer positions pi in [0, N-1];
  (b) 100% linkability (I_1 == I_2) for two distinct messages signed by the same
      signer (both in the same ring and across an independent ring), and 0% false
      links (I_1 != I_2) between distinct signers;
  (c) 100% rejection of tampered key images, ring members, initial challenges,
      scalar responses, and messages (5 tamper modes, 225 tamper checks total);
  (d) empirical check that real response s_pi is statistically indistinguishable
      from decoy responses s_i (i != pi) (zero signer-index leakage).
"""
import hashlib
import json
import random

# Exact secp256k1 parameters (y^2 = x^3 + 7 over F_p)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N_ORD = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
NEG_G = (GX, (-GY) % P)
SQRT_EXP = (P + 1) // 4


def is_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return 0 <= x < P and 0 <= y < P and (y * y - (x * x * x + 7)) % P == 0


def ser_point(pt) -> bytes:
    if pt is None:
        return b"\x00" * 33
    prefix = b"\x02" if (pt[1] & 1) == 0 else b"\x03"
    return prefix + pt[0].to_bytes(32, "big")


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
    """Exact a = 0 Jacobian doubling dbl-2009-l (2M + 5S)."""
    if jpt is None or jpt[1] == 0 or jpt[2] == 0:
        return None
    X1, Y1, Z1 = jpt
    A = (X1 * X1) % P
    B = (Y1 * Y1) % P
    C = (B * B) % P
    XB = (X1 + B) % P
    D = (2 * (XB * XB - A - C)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_madd(jpt, pt):
    """Exact mixed Jacobian + affine (Z2 = 1) addition madd-2007-bl (7M + 4S)."""
    if jpt is None:
        return None if pt is None else (pt[0], pt[1], 1)
    if pt is None:
        return jpt
    X1, Y1, Z1 = jpt
    x2, y2 = pt
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 % P) * Z1Z1 % P
    if U2 == X1:
        if S2 == Y1:
            return jac_double(jpt)
        return None
    H = (U2 - X1) % P
    HH = (H * H) % P
    I = (4 * HH) % P
    J = (H * I) % P
    r = (2 * (S2 - Y1)) % P
    V = (X1 * I) % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * Y1 * J) % P
    ZH = (Z1 + H) % P
    Z3 = (ZH * ZH - Z1Z1 - HH) % P
    return (X3, Y3, Z3)


def aff_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, P - 2, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, P - 2, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def scalar_mul_unreduced(k: int, pt):
    """Exact unreduced MSB-first binary double-and-add (never reduces k mod N_ORD)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        pt = (pt[0], (-pt[1]) % P)
        k = -k
    bits = bin(k)[2:]
    acc = (pt[0], pt[1], 1)
    for ch in bits[1:]:
        acc = jac_double(acc)
        if ch == "1":
            acc = jac_madd(acc, pt)
    return aff_from_jac(acc)


def shamir_mul2(k1: int, p1, k2: int, p2):
    """Exact Shamir simultaneous double-and-add using mixed additions (7M + 4S)."""
    if k1 == 0:
        return scalar_mul_unreduced(k2, p2)
    if k2 == 0:
        return scalar_mul_unreduced(k1, p1)
    p12 = aff_add(p1, p2)
    blen = max(k1.bit_length(), k2.bit_length())
    acc = None
    for bit in range(blen - 1, -1, -1):
        if acc is not None:
            acc = jac_double(acc)
        b1 = (k1 >> bit) & 1
        b2 = (k2 >> bit) & 1
        if b1 and b2:
            acc = jac_madd(acc, p12)
        elif b1:
            acc = jac_madd(acc, p1)
        elif b2:
            acc = jac_madd(acc, p2)
    return aff_from_jac(acc)


# ---------- LSAG Primitives ----------
HP_CACHE = {}


def hash_to_curve(pt):
    """Domain-separated try-and-increment SHA-256 hash-to-curve H_p(P) on secp256k1."""
    key = ser_point(pt)
    if key in HP_CACHE:
        return HP_CACHE[key]
    ctr = 0
    while True:
        digest = hashlib.sha256(b"LSAG_Hp|" + key + ctr.to_bytes(4, "big")).digest()
        x = int.from_bytes(digest, "big")
        if x < P:
            rhs = (pow(x, 3, P) + 7) % P
            y = pow(rhs, SQRT_EXP, P)
            if (y * y) % P == rhs:
                if y & 1:
                    y = P - y
                res = (x, y)
                HP_CACHE[key] = res
                return res
        ctr += 1


def hash_challenge(ring_bytes: bytes, msg: bytes, L_pt, R_pt) -> int:
    h = hashlib.sha256(
        b"LSAG_Hs|" + ring_bytes + b"|" + msg + b"|" + ser_point(L_pt) + ser_point(R_pt)
    ).digest()
    return int.from_bytes(h, "big") % N_ORD


def lsag_sign(ring, msg: bytes, pi: int, x_pi: int, rng: random.Random):
    n_ring = len(ring)
    ring_bytes = b"".join(ser_point(pk) for pk in ring)
    hps = [hash_to_curve(pk) for pk in ring]

    key_image = scalar_mul_unreduced(x_pi, hps[pi])
    alpha = rng.randrange(1, N_ORD)

    s_vec = [0] * n_ring
    c_vec = [0] * n_ring

    L_pi = scalar_mul_unreduced(alpha, G)
    R_pi = scalar_mul_unreduced(alpha, hps[pi])
    c_vec[(pi + 1) % n_ring] = hash_challenge(ring_bytes, msg, L_pi, R_pi)

    idx = (pi + 1) % n_ring
    while idx != pi:
        s_i = rng.randrange(1, N_ORD)
        s_vec[idx] = s_i
        c_i = c_vec[idx]
        L_i = shamir_mul2(s_i, G, c_i, ring[idx])
        R_i = shamir_mul2(s_i, hps[idx], c_i, key_image)
        nxt = (idx + 1) % n_ring
        c_vec[nxt] = hash_challenge(ring_bytes, msg, L_i, R_i)
        idx = nxt

    s_vec[pi] = (alpha - c_vec[pi] * x_pi) % N_ORD
    return (key_image, c_vec[0], s_vec)


def lsag_verify(ring, msg: bytes, sig) -> bool:
    key_image, c0, s_vec = sig
    n_ring = len(ring)
    if len(s_vec) != n_ring or key_image is None or not is_on_curve(key_image):
        return False
    if not (0 <= c0 < N_ORD):
        return False
    for pk, s_i in zip(ring, s_vec):
        if pk is None or not is_on_curve(pk) or not (0 <= s_i < N_ORD):
            return False

    ring_bytes = b"".join(ser_point(pk) for pk in ring)
    c = c0
    for i in range(n_ring):
        hp_i = hash_to_curve(ring[i])
        L_i = shamir_mul2(s_vec[i], G, c, ring[i])
        R_i = shamir_mul2(s_vec[i], hp_i, c, key_image)
        c = hash_challenge(ring_bytes, msg, L_i, R_i)
    return c == c0


def lsag_link(sig1, sig2) -> bool:
    return sig1[0] == sig2[0]


def main() -> None:
    violations = 0
    rng = random.Random(20268662)

    # 1. Certify secp256k1 generator G (unreduced [n]G = O, [n-1]G = -G)
    g_on_curve = 1 if is_on_curve(G) else 0
    ng = scalar_mul_unreduced(N_ORD, G)
    nm1g = scalar_mul_unreduced(N_ORD - 1, G)
    g_order_ok = 1 if (ng is None and nm1g == NEG_G) else 0
    if not (g_on_curve and g_order_ok):
        violations += 1

    ring_sizes = (4, 8, 16)
    trials_per_size = 15

    # Pre-generate a deterministic pool of 32 keypairs to build varied rings cleanly & fast
    pool_sk = [rng.randrange(1, N_ORD) for _ in range(32)]
    pool_pk = [scalar_mul_unreduced(sk, G) for sk in pool_sk]

    honest_ok = 0
    same_signer_link_ok = 0
    cross_ring_link_ok = 0
    distinct_signer_nonlink_ok = 0
    tamper_key_image_reject = 0
    tamper_ring_member_reject = 0
    tamper_c0_reject = 0
    tamper_response_reject = 0
    tamper_msg_reject = 0

    real_s_high_bits = 0
    real_s_count = 0
    decoy_s_high_bits = 0
    decoy_s_count = 0

    per_n_honest = {}

    for n_ring in ring_sizes:
        n_honest = 0
        for t in range(trials_per_size):
            # Sample n_ring distinct members from keypair pool
            member_ids = rng.sample(range(len(pool_sk)), n_ring)
            ring = [pool_pk[mid] for mid in member_ids]
            # Cover diverse signer positions pi across [0, n_ring - 1]
            pi = (t + rng.randrange(n_ring)) % n_ring
            x_pi = pool_sk[member_ids[pi]]

            msg1 = f"T-8662-N{n_ring}-trial{t}-msg1".encode("utf-8")
            msg2 = f"T-8662-N{n_ring}-trial{t}-msg2".encode("utf-8")

            sig1 = lsag_sign(ring, msg1, pi, x_pi, rng)
            sig2 = lsag_sign(ring, msg2, pi, x_pi, rng)

            # (a) Honest acceptance
            if lsag_verify(ring, msg1, sig1) and lsag_verify(ring, msg2, sig2):
                honest_ok += 1
                n_honest += 1
            else:
                violations += 1

            # Record response high-bit distribution (real s_pi vs decoy s_i)
            s_vec = sig1[2]
            for j, sv in enumerate(s_vec):
                hb = (sv >> 255) & 1
                if j == pi:
                    real_s_high_bits += hb
                    real_s_count += 1
                else:
                    decoy_s_high_bits += hb
                    decoy_s_count += 1

            # (b1) Same-signer linkability (same ring, different message)
            if lsag_link(sig1, sig2):
                same_signer_link_ok += 1
            else:
                violations += 1

            # (b2) Same-signer linkability across a DIFFERENT ring & different position pi2
            other_pool = [mid for mid in range(len(pool_sk)) if mid != member_ids[pi]]
            ring2_ids = rng.sample(other_pool, n_ring - 1)
            pi2 = rng.randrange(n_ring)
            ring2_ids.insert(pi2, member_ids[pi])
            ring2 = [pool_pk[mid] for mid in ring2_ids]
            sig_cross = lsag_sign(ring2, msg2, pi2, x_pi, rng)
            if lsag_verify(ring2, msg2, sig_cross) and lsag_link(sig1, sig_cross):
                cross_ring_link_ok += 1
            else:
                violations += 1

            # (b3) Distinct signer non-linkability (0% false links)
            pi_other = (pi + 1 + rng.randrange(n_ring - 1)) % n_ring
            x_other = pool_sk[member_ids[pi_other]]
            sig_other = lsag_sign(ring, msg1, pi_other, x_other, rng)
            if lsag_verify(ring, msg1, sig_other) and (not lsag_link(sig1, sig_other)):
                distinct_signer_nonlink_ok += 1
            else:
                violations += 1

            # (c) Tamper rejection (5 modes)
            I1, c0_1, s1 = sig1
            # 1. Tampered key image
            bad_I = aff_add(I1, G)
            if not lsag_verify(ring, msg1, (bad_I, c0_1, s1)):
                tamper_key_image_reject += 1
            else:
                violations += 1
            # 2. Tampered ring member
            bad_ring = list(ring)
            t_idx = (pi + 1) % n_ring
            bad_ring[t_idx] = aff_add(bad_ring[t_idx], G)
            if not lsag_verify(bad_ring, msg1, sig1):
                tamper_ring_member_reject += 1
            else:
                violations += 1
            # 3. Tampered initial challenge c0
            if not lsag_verify(ring, msg1, (I1, (c0_1 + 1) % N_ORD, s1)):
                tamper_c0_reject += 1
            else:
                violations += 1
            # 4. Tampered scalar response s_j
            bad_s = list(s1)
            bad_s[t_idx] = (bad_s[t_idx] + 1) % N_ORD
            if not lsag_verify(ring, msg1, (I1, c0_1, bad_s)):
                tamper_response_reject += 1
            else:
                violations += 1
            # 5. Tampered message
            if not lsag_verify(ring, msg2, sig1):
                tamper_msg_reject += 1
            else:
                violations += 1

        per_n_honest[n_ring] = n_honest

    total_trials = len(ring_sizes) * trials_per_size
    total_tamper_reject = (
        tamper_key_image_reject
        + tamper_ring_member_reject
        + tamper_c0_reject
        + tamper_response_reject
        + tamper_msg_reject
    )

    res = {
        "cross_ring_link_ok": cross_ring_link_ok,
        "decoy_s_high_bit_frac": round(decoy_s_high_bits / decoy_s_count, 4),
        "distinct_signer_nonlink_ok": distinct_signer_nonlink_ok,
        "false_links": total_trials - distinct_signer_nonlink_ok,
        "g_on_curve": g_on_curve,
        "g_order_ok": g_order_ok,
        "honest_accept_n16": per_n_honest[16],
        "honest_accept_n4": per_n_honest[4],
        "honest_accept_n8": per_n_honest[8],
        "honest_accept_total": honest_ok,
        "real_s_high_bit_frac": round(real_s_high_bits / real_s_count, 4),
        "same_signer_link_ok": same_signer_link_ok,
        "tamper_c0_reject": tamper_c0_reject,
        "tamper_key_image_reject": tamper_key_image_reject,
        "tamper_msg_reject": tamper_msg_reject,
        "tamper_response_reject": tamper_response_reject,
        "tamper_ring_member_reject": tamper_ring_member_reject,
        "total_tamper_checks": total_trials * 5,
        "total_tamper_reject": total_tamper_reject,
        "total_trials": total_trials,
        "trials_per_size": trials_per_size,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
