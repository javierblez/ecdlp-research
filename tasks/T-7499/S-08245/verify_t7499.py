#!/usr/bin/env python3
"""
T-7499 Verifier: Schnorr-ECDSA.1
Pure-Python stdlib verification of Schnorr special-soundness / forking-lemma
private-key extraction on secp256k1, covering both:
  (A) 50 deterministic random BIP-340 x-only Schnorr keypairs with SHA-256
      tagged challenge hashes ("BIP0340/challenge") and even-y normalization;
  (B) 50 deterministic random unrestricted full-point Schnorr keypairs (d in [1, r-1])
      with shared commitment R = [k]G and distinct challenges e1 != e2.

Runs in < 1 second using Jacobian projective secp256k1 arithmetic.
"""

import hashlib
import json
import time

# secp256k1 domain parameters
P_MOD = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R_ORD = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G_AFF = (GX, GY)


def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 7)) % P_MOD == 0


def jac_double(pt):
    X1, Y1, Z1 = pt
    if Z1 == 0 or Y1 == 0:
        return (0, 1, 0)
    Y1_sq = (Y1 * Y1) % P_MOD
    S = (4 * X1 * Y1_sq) % P_MOD
    M = (3 * X1 * X1) % P_MOD  # a = 0 on secp256k1
    X3 = (M * M - 2 * S) % P_MOD
    Y1_4 = (Y1_sq * Y1_sq) % P_MOD
    Y3 = (M * (S - X3) - 8 * Y1_4) % P_MOD
    Z3 = (2 * Y1 * Z1) % P_MOD
    return (X3, Y3, Z3)


def jac_add(P1, P2):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    if Z1 == 0:
        return P2
    if Z2 == 0:
        return P1
    Z1_sq = (Z1 * Z1) % P_MOD
    Z2_sq = (Z2 * Z2) % P_MOD
    U1 = (X1 * Z2_sq) % P_MOD
    U2 = (X2 * Z1_sq) % P_MOD
    S1 = (Y1 * Z2_sq * Z2) % P_MOD
    S2 = (Y2 * Z1_sq * Z1) % P_MOD
    if U1 == U2:
        if S1 != S2:
            return (0, 1, 0)
        return jac_double(P1)
    H = (U2 - U1) % P_MOD
    R = (S2 - S1) % P_MOD
    H2 = (H * H) % P_MOD
    H3 = (H * H2) % P_MOD
    U1H2 = (U1 * H2) % P_MOD
    X3 = (R * R - H3 - 2 * U1H2) % P_MOD
    Y3 = (R * (U1H2 - X3) - S1 * H3) % P_MOD
    Z3 = (H * Z1 * Z2) % P_MOD
    return (X3, Y3, Z3)


def jac_to_aff(pt):
    X, Y, Z = pt
    if Z == 0:
        return None
    invZ = pow(Z, -1, P_MOD)
    invZ2 = (invZ * invZ) % P_MOD
    invZ3 = (invZ2 * invZ) % P_MOD
    return ((X * invZ2) % P_MOD, (Y * invZ3) % P_MOD)


def ec_mul(k: int, aff_pt):
    if aff_pt is None:
        return None
    k %= R_ORD
    if k == 0:
        return None
    acc = (0, 1, 0)
    addend = (aff_pt[0], aff_pt[1], 1)
    while k > 0:
        if k & 1:
            acc = jac_add(acc, addend)
        k >>= 1
        if k > 0:
            addend = jac_double(addend)
    return jac_to_aff(acc)


def ec_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    return jac_to_aff(jac_add((A[0], A[1], 1), (B[0], B[1], 1)))


def ec_neg(A):
    if A is None:
        return None
    return (A[0], (-A[1]) % P_MOD)


# BIP-340 helpers
TAG_CHALLENGE_HASH = hashlib.sha256(b"BIP0340/challenge").digest()


def bip340_challenge(rx_bytes: bytes, qx_bytes: bytes, msg: bytes) -> int:
    h = hashlib.sha256(TAG_CHALLENGE_HASH + TAG_CHALLENGE_HASH + rx_bytes + qx_bytes + msg).digest()
    return int.from_bytes(h, "big") % R_ORD


def lift_x_even_y(x: int):
    if x <= 0 or x >= P_MOD:
        return None
    c = (pow(x, 3, P_MOD) + 7) % P_MOD
    y = pow(c, (P_MOD + 1) // 4, P_MOD)
    if (y * y) % P_MOD != c:
        return None
    if (y & 1) == 1:
        y = P_MOD - y
    return (x, y)


def bip340_verify(pubkey_x: int, msg: bytes, sig_rx: int, sig_s: int) -> bool:
    if sig_rx >= P_MOD or sig_s >= R_ORD:
        return False
    Q = lift_x_even_y(pubkey_x)
    if Q is None:
        return False
    e = bip340_challenge(sig_rx.to_bytes(32, "big"), pubkey_x.to_bytes(32, "big"), msg)
    # R_chk = [s]G - [e]Q
    R_chk = ec_add(ec_mul(sig_s, G_AFF), ec_neg(ec_mul(e, Q)))
    if R_chk is None or (R_chk[1] & 1) == 1 or R_chk[0] != sig_rx:
        return False
    return True


def det_scalar(label: str) -> int:
    raw = int.from_bytes(hashlib.sha256(label.encode("utf-8")).digest(), "big")
    return (raw % (R_ORD - 1)) + 1


def main():
    t0 = time.time()
    assert on_curve(G_AFF)
    assert ec_mul(R_ORD, G_AFF) is None

    # Arm A: 50 BIP-340 x-only Schnorr keypairs & forked transcripts sharing R = [k]G
    bip340_signed_ok = 0
    bip340_verified_ok = 0
    bip340_recovered_d_ok = 0
    bip340_recovered_k_ok = 0

    for i in range(50):
        d_raw = det_scalar(f"T7499-bip340-sk-{i}")
        Q_raw = ec_mul(d_raw, G_AFF)
        assert Q_raw is not None and on_curve(Q_raw)
        # BIP-340 even-y effective secret key d
        d = d_raw if (Q_raw[1] & 1) == 0 else (R_ORD - d_raw)
        Q = ec_mul(d, G_AFF)
        assert (Q[1] & 1) == 0

        k_raw = det_scalar(f"T7499-bip340-nonce-{i}")
        R_raw = ec_mul(k_raw, G_AFF)
        k = k_raw if (R_raw[1] & 1) == 0 else (R_ORD - k_raw)
        R = ec_mul(k, G_AFF)
        assert (R[1] & 1) == 0

        msg1 = hashlib.sha256(f"T7499-msg-A-{i}".encode("utf-8")).digest()
        msg2 = hashlib.sha256(f"T7499-msg-B-{i}".encode("utf-8")).digest()
        rx_b = R[0].to_bytes(32, "big")
        qx_b = Q[0].to_bytes(32, "big")

        e1 = bip340_challenge(rx_b, qx_b, msg1)
        e2 = bip340_challenge(rx_b, qx_b, msg2)
        assert e1 != e2

        s1 = (k + e1 * d) % R_ORD
        s2 = (k + e2 * d) % R_ORD
        bip340_signed_ok += 1

        if bip340_verify(Q[0], msg1, R[0], s1) and bip340_verify(Q[0], msg2, R[0], s2):
            bip340_verified_ok += 1

        # Special-soundness / forking extraction from (R, e1, s1) and (R, e2, s2)
        inv_de = pow((e1 - e2) % R_ORD, -1, R_ORD)
        d_rec = ((s1 - s2) * inv_de) % R_ORD
        k_rec = (s1 - e1 * d_rec) % R_ORD

        if d_rec == d and ec_mul(d_rec, G_AFF) == Q:
            bip340_recovered_d_ok += 1
        if k_rec == k and ec_mul(k_rec, G_AFF) == R:
            bip340_recovered_k_ok += 1

    # Arm B: 50 unrestricted full-point Schnorr keypairs (arbitrary parity d, k in [1, r-1])
    full_verified_ok = 0
    full_recovered_d_ok = 0

    for i in range(50):
        d = det_scalar(f"T7499-full-sk-{i}")
        k = det_scalar(f"T7499-full-nonce-{i}")
        Q = ec_mul(d, G_AFF)
        R = ec_mul(k, G_AFF)
        e1 = det_scalar(f"T7499-full-e1-{i}")
        e2 = det_scalar(f"T7499-full-e2-{i}")
        if e1 == e2:
            e2 = (e2 % (R_ORD - 1)) + 1

        s1 = (k + e1 * d) % R_ORD
        s2 = (k + e2 * d) % R_ORD

        lhs1 = ec_mul(s1, G_AFF)
        rhs1 = ec_add(R, ec_mul(e1, Q))
        lhs2 = ec_mul(s2, G_AFF)
        rhs2 = ec_add(R, ec_mul(e2, Q))
        if lhs1 == rhs1 and lhs2 == rhs2:
            full_verified_ok += 1

        d_rec = ((s1 - s2) * pow((e1 - e2) % R_ORD, -1, R_ORD)) % R_ORD
        if d_rec == d and ec_mul(d_rec, G_AFF) == Q:
            full_recovered_d_ok += 1

    assert bip340_signed_ok == 50
    assert bip340_verified_ok == 50
    assert bip340_recovered_d_ok == 50
    assert bip340_recovered_k_ok == 50
    assert full_verified_ok == 50
    assert full_recovered_d_ok == 50

    elapsed = round(time.time() - t0, 3)
    out = {
        "ok": True,
        "bip340_keypairs_tested": 50,
        "bip340_transcripts_verified": 100,
        "bip340_forking_d_recovered": 50,
        "bip340_forking_k_recovered": 50,
        "full_point_schnorr_d_recovered": 50,
    }
    print(f"T-7499 secp256k1 Schnorr forking verifier completed in {elapsed}s")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
