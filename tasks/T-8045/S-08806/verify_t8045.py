#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8045 (J0-ECDSA-Ecrecover.2):
Exact secp256k1 ECDSA signer (RFC 6979 HMAC-SHA256 deterministic nonces,
BIP-62 / EIP-2 low-s normalization, recovery ID v in {0, 1}), verifier,
and ecrecover engine Q = [Rx^-1]([s]R - [z]G).

Verifies (all parameters and logic inline, stdlib only):
  1. Genuine unreduced secp256k1 base-point order [r]G = O and [r-1]G = -G;
  2. 40 deterministic messages signed via RFC 6979 + EIP-2 low-s:
     - 40/40 satisfy 1 <= s <= (r - 1) // 2 and v in {0, 1};
     - 40/40 pass raw ECDSA verification AND EIP-2 strict verification;
     - 40/40 ecrecover(z, Rx, s, v) reconstruct the exact public key Q = [d]G;
     - 40/40 RFC 6979 deterministic repeatability checks;
  3. 40/40 malleable twins (Rx, r - s, 1 - v):
     - pass raw ECDSA verification and ecrecover(z, Rx, r - s, 1 - v) == Q;
     - satisfy s_twin > (r - 1) // 2 and are 40/40 rejected by EIP-2 strict check;
  4. 15/15 nonce-reuse key-recovery trials recovering the exact 256-bit private key d
     and verifying [d_rec]G == Q.

Emits flat timing-free scalar ECDLP_RESULT_JSON. No ECDLP complexity claims.
"""
import hashlib
import hmac
import json
import time

# Inline secp256k1 parameters
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_HALF_R = (SECP_R - 1) // 2  # 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0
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
    """Unreduced binary Jacobian scalar multiplication (never reduces k mod r)."""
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


def rfc6979_generate_k(priv_d, msg_hash_bytes, r=SECP_R):
    """Exact RFC 6979 Section 3.2 HMAC-SHA256 deterministic nonce generator."""
    qlen = r.bit_length()
    rlen = (qlen + 7) // 8
    # bits2octets(h1) for 256-bit SHA-256 and 256-bit secp256k1 order
    h1_int = int.from_bytes(msg_hash_bytes, "big")
    if h1_int >= r:
        h1_int -= r
    bx = priv_d.to_bytes(rlen, "big") + h1_int.to_bytes(rlen, "big")
    V = b"\x01" * 32
    K = b"\x00" * 32
    K = hmac.new(K, V + b"\x00" + bx, hashlib.sha256).digest()
    V = hmac.new(K, V, hashlib.sha256).digest()
    K = hmac.new(K, V + b"\x01" + bx, hashlib.sha256).digest()
    V = hmac.new(K, V, hashlib.sha256).digest()
    while True:
        T = b""
        while len(T) < rlen:
            V = hmac.new(K, V, hashlib.sha256).digest()
            T += V
        k = int.from_bytes(T[:rlen], "big")
        if 1 <= k < r:
            return k
        K = hmac.new(K, V + b"\x00", hashlib.sha256).digest()
        V = hmac.new(K, V, hashlib.sha256).digest()


def ecdsa_sign_eip2_rfc6979(d, msg_bytes):
    """Sign msg_bytes with RFC 6979 nonce and EIP-2 / BIP-62 low-s normalization.

    Returns (z, Rx, s, v, flipped_low_s, k) with v in {0, 1} when x(R) < r.
    """
    h1 = hashlib.sha256(msg_bytes).digest()
    z = int.from_bytes(h1, "big") % SECP_R
    k = rfc6979_generate_k(d, h1, SECP_R)
    R = ec_mul_unreduced(k, SECP_G, SECP_P)
    assert R is not None
    rx_raw, ry = R
    assert rx_raw < SECP_R  # holds with prob > 1 - 2^-127 on secp256k1
    Rx = rx_raw
    v = ry & 1
    s = (pow(k, -1, SECP_R) * (z + Rx * d)) % SECP_R
    assert Rx != 0 and s != 0
    flipped = False
    if s > SECP_HALF_R:
        s = SECP_R - s
        v = 1 - v
        flipped = True
    return z, Rx, s, v, flipped, k


def ecdsa_verify_raw(Q, z, Rx, s):
    if not (1 <= Rx < SECP_R and 1 <= s < SECP_R):
        return False
    sinv = pow(s, -1, SECP_R)
    u1 = (z * sinv) % SECP_R
    u2 = (Rx * sinv) % SECP_R
    R = ec_add_aff(
        ec_mul_unreduced(u1, SECP_G, SECP_P),
        ec_mul_unreduced(u2, Q, SECP_P),
        SECP_P,
    )
    return R is not None and (R[0] % SECP_R) == Rx


def ecdsa_verify_eip2(Q, z, Rx, s):
    if not (1 <= s <= SECP_HALF_R):
        return False
    return ecdsa_verify_raw(Q, z, Rx, s)


def ecrecover(z, Rx, s, v):
    """Exact secp256k1 ecrecover: Q = [Rx^-1]([s]R - [z]G) for v in {0, 1}."""
    if v not in (0, 1) or not (1 <= Rx < SECP_R and 1 <= s < SECP_R):
        return None
    x = Rx
    rhs = (pow(x, 3, SECP_P) + SECP_B) % SECP_P
    y = pow(rhs, (SECP_P + 1) >> 2, SECP_P)
    if (y * y) % SECP_P != rhs:
        return None
    if (y & 1) != v:
        y = (SECP_P - y) % SECP_P
    R = (x, y)
    r_inv = pow(Rx, -1, SECP_R)
    sR = ec_mul_unreduced(s, R, SECP_P)
    zG = ec_mul_unreduced(z, SECP_G, SECP_P)
    diff = ec_add_aff(sR, ec_neg(zG, SECP_P), SECP_P)
    return ec_mul_unreduced(r_inv, diff, SECP_P)


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Unreduced secp256k1 base-point order certification
    if SECP_HALF_R != 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0:
        violations += 1
    if (SECP_GY * SECP_GY - (pow(SECP_GX, 3, SECP_P) + SECP_B)) % SECP_P != 0:
        violations += 1
    if ec_mul_unreduced(SECP_R, SECP_G, SECP_P) is not None:
        violations += 1
    if ec_mul_unreduced(SECP_R - 1, SECP_G, SECP_P) != ec_neg(SECP_G, SECP_P):
        violations += 1

    # 2. 40 deterministic messages: RFC 6979 + EIP-2 low-s + ecrecover + malleable twin
    low_s_ok = 0
    ecrecover_ok = 0
    rfc6979_det_ok = 0
    malleable_twin_ecrecover_ok = 0
    malleable_twin_eip2_rejected = 0
    normalized_flip_count = 0

    for i in range(40):
        d = 1 + (int.from_bytes(hashlib.sha256(f"T-8045:key:{i}".encode()).digest(), "big") % (SECP_R - 1))
        Q = ec_mul_unreduced(d, SECP_G, SECP_P)
        msg = f"T-8045:secp256k1:rfc6979:message:{i}".encode()

        z, Rx, s, v, flipped, _ = ecdsa_sign_eip2_rfc6979(d, msg)
        if flipped:
            normalized_flip_count += 1
        # Check RFC 6979 determinism
        z_rep, Rx_rep, s_rep, v_rep, _, _ = ecdsa_sign_eip2_rfc6979(d, msg)
        if (z, Rx, s, v) == (z_rep, Rx_rep, s_rep, v_rep):
            rfc6979_det_ok += 1
        else:
            violations += 1

        # Check EIP-2 low-s & verification
        if 1 <= s <= SECP_HALF_R and v in (0, 1) and ecdsa_verify_eip2(Q, z, Rx, s):
            low_s_ok += 1
        else:
            violations += 1

        # Check ecrecover == Q
        Q_rec = ecrecover(z, Rx, s, v)
        if Q_rec == Q:
            ecrecover_ok += 1
        else:
            violations += 1

        # Check malleable twin (r - s, 1 - v)
        s_twin = SECP_R - s
        v_twin = 1 - v
        Q_twin = ecrecover(z, Rx, s_twin, v_twin)
        if ecdsa_verify_raw(Q, z, Rx, s_twin) and Q_twin == Q:
            malleable_twin_ecrecover_ok += 1
        else:
            violations += 1
        if s_twin > SECP_HALF_R and not ecdsa_verify_eip2(Q, z, Rx, s_twin):
            malleable_twin_eip2_rejected += 1
        else:
            violations += 1

    # 3. 15 nonce-reuse private-key extraction trials
    nonce_reuse_recovered = 0
    for i in range(15):
        d = 1 + (int.from_bytes(hashlib.sha256(f"T-8045:nr:d:{i}".encode()).digest(), "big") % (SECP_R - 1))
        k = 1 + (int.from_bytes(hashlib.sha256(f"T-8045:nr:k:{i}".encode()).digest(), "big") % (SECP_R - 1))
        z1 = int.from_bytes(hashlib.sha256(f"T-8045:nr:m1:{i}".encode()).digest(), "big") % SECP_R
        z2 = int.from_bytes(hashlib.sha256(f"T-8045:nr:m2:{i}".encode()).digest(), "big") % SECP_R
        Q = ec_mul_unreduced(d, SECP_G, SECP_P)
        R = ec_mul_unreduced(k, SECP_G, SECP_P)
        Rx = R[0] % SECP_R
        k_inv = pow(k, -1, SECP_R)
        s1 = (k_inv * (z1 + Rx * d)) % SECP_R
        s2 = (k_inv * (z2 + Rx * d)) % SECP_R
        # Blind recovery from (Rx, s1, z1) and (Rx, s2, z2)
        k_rec = ((z1 - z2) * pow((s1 - s2) % SECP_R, -1, SECP_R)) % SECP_R
        d_rec = (pow(Rx, -1, SECP_R) * (s1 * k_rec - z1)) % SECP_R
        if k_rec == k and d_rec == d and ec_mul_unreduced(d_rec, SECP_G, SECP_P) == Q:
            nonce_reuse_recovered += 1
        else:
            violations += 1

    res = {
        "ecrecover_checks": 40,
        "ecrecover_matches": ecrecover_ok,
        "eip2_low_s_checks": 40,
        "eip2_low_s_matches": low_s_ok,
        "eip2_low_s_normalized_flips": normalized_flip_count,
        "malleable_twin_ecrecover_matches": malleable_twin_ecrecover_ok,
        "malleable_twin_eip2_rejections": malleable_twin_eip2_rejected,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "nonce_reuse_recoveries": nonce_reuse_recovered,
        "nonce_reuse_trials": 15,
        "ok": (
            violations == 0
            and low_s_ok == 40
            and ecrecover_ok == 40
            and rfc6979_det_ok == 40
            and malleable_twin_ecrecover_ok == 40
            and malleable_twin_eip2_rejected == 40
            and nonce_reuse_recovered == 15
        ),
        "rfc6979_determinism_matches": rfc6979_det_ok,
        "secp256k1_order_checked_unreduced": True,
        "task": "T-8045",
        "violations": violations,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8045 secp256k1 ecrecover/EIP-2/RFC6979: low_s={low_s_ok}/40 (flips={normalized_flip_count}), "
        f"ecrecover={ecrecover_ok}/40, rfc6979_det={rfc6979_det_ok}/40, "
        f"twin_ecrec={malleable_twin_ecrecover_ok}/40, twin_eip2_rej={malleable_twin_eip2_rejected}/40, "
        f"nonce_reuse={nonce_reuse_recovered}/15, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
