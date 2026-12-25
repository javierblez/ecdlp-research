#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8542:
BIP-32 hierarchical deterministic key derivation (CKDpriv/CKDpub, non-hardened
parent-key recovery, and hardened-derivation isolation) on exact secp256k1.
"""

import hashlib
import hmac
import json
import random
import struct

# Exact secp256k1 parameters
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
HARDENED_OFFSET = 1 << 31


def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def ec_add(P1, P2):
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


def ec_mul_unreduced(k: int, pt):
    """Exact binary double-and-add with NO modular reduction of k."""
    R = None
    Q = pt
    while k > 0:
        if k & 1:
            R = ec_add(R, Q)
        Q = ec_add(Q, Q)
        k >>= 1
    return R


def ser_point(pt) -> bytes:
    """SEC1 33-byte compressed point encoding."""
    x, y = pt
    prefix = b"\x02" if (y % 2 == 0) else b"\x03"
    return prefix + x.to_bytes(32, "big")


def ser_256(k: int) -> bytes:
    return k.to_bytes(32, "big")


def ser_32(i: int) -> bytes:
    return struct.pack(">I", i)


def parse_256(b: bytes) -> int:
    return int.from_bytes(b, "big")


def master_from_seed(seed: bytes):
    I = hmac.new(b"Bitcoin seed", seed, hashlib.sha512).digest()
    il = parse_256(I[:32])
    assert 0 < il < N
    return il, I[32:]


def ckd_priv(k_par: int, c_par: bytes, index: int):
    """BIP-32 CKDpriv((k_par, c_par), index) -> (k_i, c_i, il_int)."""
    if index >= HARDENED_OFFSET:
        data = b"\x00" + ser_256(k_par) + ser_32(index)
    else:
        Q_par = ec_mul_unreduced(k_par, G)
        data = ser_point(Q_par) + ser_32(index)
    I = hmac.new(c_par, data, hashlib.sha512).digest()
    il = parse_256(I[:32])
    if il >= N:
        raise ValueError("Invalid BIP-32 tweak: parse256(I_L) >= n")
    k_i = (il + k_par) % N
    if k_i == 0:
        raise ValueError("Invalid BIP-32 child key: k_i == 0")
    return k_i, I[32:], il


def ckd_pub(Q_par, c_par: bytes, index: int):
    """BIP-32 CKDpub((Q_par, c_par), index) -> (Q_i, c_i, il_int)."""
    if index >= HARDENED_OFFSET:
        raise ValueError("Hardened child cannot be derived via CKDpub")
    data = ser_point(Q_par) + ser_32(index)
    I = hmac.new(c_par, data, hashlib.sha512).digest()
    il = parse_256(I[:32])
    if il >= N:
        raise ValueError("Invalid BIP-32 tweak: parse256(I_L) >= n")
    Q_i = ec_add(ec_mul_unreduced(il, G), Q_par)
    if Q_i is None:
        raise ValueError("Invalid BIP-32 child pubkey: point at infinity")
    return Q_i, I[32:], il


def recover_parent_from_nonhardened(d_i: int, Q_par, c_par: bytes, index: int) -> int:
    """Recover parent private key from (d_i, Q_par, c_par, i) for non-hardened i < 2^31."""
    data = ser_point(Q_par) + ser_32(index)
    I = hmac.new(c_par, data, hashlib.sha512).digest()
    il = parse_256(I[:32])
    return (d_i - il) % N


def main() -> None:
    violations = 0
    rng = random.Random(20261225)

    # 1. Certify secp256k1 generator and prime order inline (unreduced)
    if not on_curve(G):
        violations += 1
    if ec_mul_unreduced(N, G) is not None:
        violations += 1
    if ec_mul_unreduced(N - 1, G) != (GX, (-GY) % P):
        violations += 1

    # 2. Validate against official BIP-32 Test Vector 1 (m, m/0', m/0'/1)
    tv1_seed = bytes.fromhex("000102030405060708090a0b0c0d0e0f")
    m_k, m_c = master_from_seed(tv1_seed)
    m_Q = ec_mul_unreduced(m_k, G)
    # Official BIP-32 TV1 m private key, chain code, and compressed pubkey:
    tv1_m_ok = (
        ser_256(m_k).hex() == "e8f32e723decf4051aefac8e2c93c9c5b214313817cdb01a1494b917c8436b35"
        and m_c.hex() == "873dff81c02f525623fd1fe5167eac3a55a049de3d314bb42ee227ffed37d508"
        and ser_point(m_Q).hex() == "0339a36013301597daef41fbe593a02cc513d0b55527ec2df1050e2e8ff49c85c2"
    )
    # m/0' (hardened 0)
    m0h_k, m0h_c, _ = ckd_priv(m_k, m_c, HARDENED_OFFSET + 0)
    m0h_Q = ec_mul_unreduced(m0h_k, G)
    tv1_m0h_ok = (
        ser_256(m0h_k).hex() == "edb2e14f9ee77d26dd93b4ecede8d16ed408ce149b6cd80b0715a2d911a0afea"
        and m0h_c.hex() == "47fdacbd0f1097043b78c63c20c34ef4ed9a111d980047ad16282c7ae6236141"
        and ser_point(m0h_Q).hex() == "035a784662a4a20a65bf6aab9ae98a6c068a81c52e4b032c0fb5400c706cfccc56"
    )
    # m/0'/1 (non-hardened 1) via both CKDpriv and CKDpub
    m0h1_k, m0h1_c, _ = ckd_priv(m0h_k, m0h_c, 1)
    m0h1_Q_pub, m0h1_c_pub, _ = ckd_pub(m0h_Q, m0h_c, 1)
    tv1_m0h1_ok = (
        ser_256(m0h1_k).hex() == "3c6cb8d0f6a264c91ea8b5030fadaa8e538b020f0a387421a12de9319dc93368"
        and m0h1_c.hex() == "2a7857631386ba23dacac34180dd1983734e444fdbf774041578e9b6adb37c19"
        and m0h1_c_pub == m0h1_c
        and m0h1_Q_pub == ec_mul_unreduced(m0h1_k, G)
        and ser_point(m0h1_Q_pub).hex() == "03501e454bf00751f24b1b489aa925215d66af2234e3891c3b21a52bedb3cd711c"
    )
    if not (tv1_m_ok and tv1_m0h_ok and tv1_m0h1_ok):
        violations += 1

    # 3. 50 random master keys & indices i in [0, 1000]
    n_trials = 50
    nonhardened_hom_passed = 0
    depth2_hom_passed = 0
    parent_recovery_passed = 0
    sibling_compromise_passed = 0
    hardened_valid_passed = 0
    hardened_ckdpub_rejected = 0
    hardened_il_mismatch_passed = 0
    hardened_pub_pred_mismatch_passed = 0
    hardened_parent_recovery_attempts_succeeded = 0

    for _ in range(n_trials):
        seed = rng.randbytes(32)
        d_par, c_par = master_from_seed(seed)
        Q_par = ec_mul_unreduced(d_par, G)
        idx = rng.randint(0, 1000)
        sib_idx = (idx + 1 + rng.randint(0, 50)) % 1001
        if sib_idx == idx:
            sib_idx = (idx + 1) % 1001

        # (a) Non-hardened homomorphic public derivation Q_i = Q_par + I_L*G == d_i*G
        d_i, c_i, il_priv = ckd_priv(d_par, c_par, idx)
        Q_i_pub, c_i_pub, il_pub = ckd_pub(Q_par, c_par, idx)
        Q_i_priv = ec_mul_unreduced(d_i, G)
        if Q_i_pub == Q_i_priv and c_i_pub == c_i and il_priv == il_pub:
            nonhardened_hom_passed += 1
        else:
            violations += 1

        # Depth-2 non-hardened derivation m/idx/j
        j = rng.randint(0, 1000)
        d_ij, c_ij, _ = ckd_priv(d_i, c_i, j)
        Q_ij_pub, c_ij_pub, _ = ckd_pub(Q_i_pub, c_i_pub, j)
        if Q_ij_pub == ec_mul_unreduced(d_ij, G) and c_ij_pub == c_ij:
            depth2_hom_passed += 1
        else:
            violations += 1

        # (b) Non-hardened parent-key recovery from (d_i, Q_par, c_par, idx)
        d_par_rec = recover_parent_from_nonhardened(d_i, Q_par, c_par, idx)
        if d_par_rec == d_par and ec_mul_unreduced(d_par_rec, G) == Q_par:
            parent_recovery_passed += 1
        else:
            violations += 1

        # Escalate to arbitrary sibling private key d_sib using recovered d_par_rec
        d_sib_true, _, _ = ckd_priv(d_par, c_par, sib_idx)
        d_sib_rec, _, _ = ckd_priv(d_par_rec, c_par, sib_idx)
        if d_sib_rec == d_sib_true:
            sibling_compromise_passed += 1
        else:
            violations += 1

        # (c) Hardened child derivation (idx_h = idx + 2^31)
        idx_h = HARDENED_OFFSET + idx
        d_h, c_h, il_hard = ckd_priv(d_par, c_par, idx_h)
        Q_h = ec_mul_unreduced(d_h, G)
        if on_curve(Q_h) and Q_h is not None:
            hardened_valid_passed += 1
        else:
            violations += 1

        # Confirm CKDpub rejects hardened index
        try:
            ckd_pub(Q_par, c_par, idx_h)
            violations += 1
        except ValueError:
            hardened_ckdpub_rejected += 1

        # Confirm public-key HMAC with (Q_par, c_par, idx_h) fails to match I_L_hard, Q_h, or d_par
        I_fake = hmac.new(c_par, ser_point(Q_par) + ser_32(idx_h), hashlib.sha512).digest()
        il_fake = parse_256(I_fake[:32])
        if il_fake != il_hard:
            hardened_il_mismatch_passed += 1
        else:
            violations += 1

        Q_h_fake = ec_add(Q_par, ec_mul_unreduced(il_fake, G))
        if Q_h_fake != Q_h:
            hardened_pub_pred_mismatch_passed += 1
        else:
            violations += 1

        d_par_fake = (d_h - il_fake) % N
        if d_par_fake == d_par:
            hardened_parent_recovery_attempts_succeeded += 1
            violations += 1

    result = {
        "task_id": "T-8542",
        "bip32_tv1_m_ok": tv1_m_ok,
        "bip32_tv1_m0h_ok": tv1_m0h_ok,
        "bip32_tv1_m0h1_ok": tv1_m0h1_ok,
        "trials": n_trials,
        "nonhardened_hom_passed": nonhardened_hom_passed,
        "depth2_hom_passed": depth2_hom_passed,
        "parent_recovery_passed": parent_recovery_passed,
        "sibling_compromise_passed": sibling_compromise_passed,
        "hardened_valid_passed": hardened_valid_passed,
        "hardened_ckdpub_rejected": hardened_ckdpub_rejected,
        "hardened_il_mismatch_passed": hardened_il_mismatch_passed,
        "hardened_pub_pred_mismatch_passed": hardened_pub_pred_mismatch_passed,
        "hardened_parent_recovery_succeeded": hardened_parent_recovery_attempts_succeeded,
        "violations": violations,
        "all_passed": violations == 0,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
