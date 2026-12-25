#!/usr/bin/env python3
"""Independent pure-stdlib verifier for T-8614:
BIP-341 Taproot key tweaking Q = P + H_TapTweak(x(P) || m)*G,
BIP-340 x-only Schnorr signing/verification, and odd-y internal-key
negation omission failure mode on exact secp256k1.
"""

import hashlib
import json
import random
import sys
import time

# Exact secp256k1 parameters (SEC 2 v2.0)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G_AFF = (GX, GY)
INF_JAC = (0, 1, 0)


def on_curve(pt: tuple[int, int] | None) -> bool:
    if pt is None:
        return True
    x, y = pt
    return 0 <= x < P and 0 <= y < P and (y * y - (x * x * x + 7)) % P == 0


def has_even_y(pt: tuple[int, int]) -> bool:
    return (pt[1] & 1) == 0


def int_to_bytes32(x: int) -> bytes:
    return x.to_bytes(32, "big")


def bytes_to_int(b: bytes) -> int:
    return int.from_bytes(b, "big")


def tagged_hash(tag: str, msg: bytes) -> bytes:
    tag_hash = hashlib.sha256(tag.encode("ascii")).digest()
    return hashlib.sha256(tag_hash + tag_hash + msg).digest()


def jac_to_aff(Q: tuple[int, int, int]) -> tuple[int, int] | None:
    X, Y, Z = Q
    if Z == 0:
        return None
    zinv = pow(Z, P - 2, P)
    zinv2 = (zinv * zinv) % P
    zinv3 = (zinv2 * zinv) % P
    return ((X * zinv2) % P, (Y * zinv3) % P)


def jac_dbl(Q: tuple[int, int, int]) -> tuple[int, int, int]:
    X1, Y1, Z1 = Q
    if Z1 == 0 or Y1 == 0:
        return INF_JAC
    A = (X1 * X1) % P
    B = (Y1 * Y1) % P
    C = (B * B) % P
    t = (X1 + B) % P
    D = (2 * ((t * t - A - C) % P)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add_mixed(Q: tuple[int, int, int], R_aff: tuple[int, int]) -> tuple[int, int, int]:
    X1, Y1, Z1 = Q
    x2, y2 = R_aff
    if Z1 == 0:
        return (x2, y2, 1)
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        if r == 0:
            return jac_dbl(Q)
        return INF_JAC
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def point_add(
    p1: tuple[int, int] | None, p2: tuple[int, int] | None
) -> tuple[int, int] | None:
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


def point_neg(pt: tuple[int, int] | None) -> tuple[int, int] | None:
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def scalar_mul_unreduced(k: int, base: tuple[int, int] | None) -> tuple[int, int] | None:
    """Unreduced binary double-and-add on secp256k1 (never reduces k mod N)."""
    assert k >= 0
    if k == 0 or base is None:
        return None
    Q = INF_JAC
    for bit in bin(k)[2:]:
        if Q[2] != 0:
            Q = jac_dbl(Q)
        if bit == "1":
            Q = jac_add_mixed(Q, base)
    return jac_to_aff(Q)


def lift_x(x: int) -> tuple[int, int] | None:
    """BIP-340 lift_x: recover point with even y from x-coordinate (p == 3 mod 4)."""
    if x < 0 or x >= P:
        return None
    c = (pow(x, 3, P) + 7) % P
    y = pow(c, (P + 1) // 4, P)
    if (y * y) % P != c:
        return None
    return (x, y if (y & 1) == 0 else P - y)


def bip340_sign(sk: int, msg: bytes, aux_rand: bytes) -> bytes:
    """Exact BIP-340 Schnorr signing."""
    assert 1 <= sk < N
    P_pt = scalar_mul_unreduced(sk, G_AFF)
    assert P_pt is not None
    d = sk if has_even_y(P_pt) else N - sk
    t = d ^ bytes_to_int(tagged_hash("BIP0340/aux", aux_rand))
    pk_x_bytes = int_to_bytes32(P_pt[0])
    rand = tagged_hash("BIP0340/nonce", int_to_bytes32(t) + pk_x_bytes + msg)
    k0 = bytes_to_int(rand) % N
    assert k0 != 0
    R = scalar_mul_unreduced(k0, G_AFF)
    assert R is not None
    k = k0 if has_even_y(R) else N - k0
    r_bytes = int_to_bytes32(R[0])
    e = bytes_to_int(tagged_hash("BIP0340/challenge", r_bytes + pk_x_bytes + msg)) % N
    s = (k + e * d) % N
    return r_bytes + int_to_bytes32(s)


def bip340_sign_forced_pk(sk_for_s: int, target_pk_x_bytes: bytes, msg: bytes, aux_rand: bytes) -> bytes:
    """Variant demonstrating signing with an un-negated secret sk_for_s while binding
    the challenge hash to the true Taproot output key target_pk_x_bytes."""
    assert 1 <= sk_for_s < N
    t = sk_for_s ^ bytes_to_int(tagged_hash("BIP0340/aux", aux_rand))
    rand = tagged_hash("BIP0340/nonce", int_to_bytes32(t) + target_pk_x_bytes + msg)
    k0 = bytes_to_int(rand) % N
    assert k0 != 0
    R = scalar_mul_unreduced(k0, G_AFF)
    assert R is not None
    k = k0 if has_even_y(R) else N - k0
    r_bytes = int_to_bytes32(R[0])
    e = bytes_to_int(tagged_hash("BIP0340/challenge", r_bytes + target_pk_x_bytes + msg)) % N
    # Even if the signer guesses the output key parity (or uses sk_for_s directly),
    # omitting internal odd-y negation shifts d_Q by -2*d != 0 mod N.
    s = (k + e * sk_for_s) % N
    return r_bytes + int_to_bytes32(s)


def bip340_verify(pk_x_bytes: bytes, msg: bytes, sig: bytes) -> bool:
    """Exact BIP-340 x-only Schnorr verification."""
    if len(pk_x_bytes) != 32 or len(sig) != 64:
        return False
    P_pt = lift_x(bytes_to_int(pk_x_bytes))
    if P_pt is None:
        return False
    r = bytes_to_int(sig[:32])
    s = bytes_to_int(sig[32:])
    if r >= P or s >= N:
        return False
    e = bytes_to_int(tagged_hash("BIP0340/challenge", sig[:32] + pk_x_bytes + msg)) % N
    sG = scalar_mul_unreduced(s, G_AFF)
    eP = scalar_mul_unreduced(e, P_pt)
    R = point_add(sG, point_neg(eP))
    if R is None or not has_even_y(R) or R[0] != r:
        return False
    return True


def main() -> None:
    t0 = time.perf_counter()

    # 1. Certify exact secp256k1 generator and prime order via UNREDUCED multiplication
    assert on_curve(G_AFF)
    assert scalar_mul_unreduced(N, G_AFF) is None
    assert scalar_mul_unreduced(N - 1, G_AFF) == point_neg(G_AFF)
    assert lift_x(GX) == G_AFF and has_even_y(G_AFF)

    rng = random.Random(8614)
    num_keys = 100

    even_P_count = 0
    odd_P_count = 0
    even_Q_count = 0
    odd_Q_count = 0

    norm_even_ok = 0
    dQ_G_eq_Q_ok = 0
    sig_valid_ok = 0
    msg_tamper_rej = 0
    root_tamper_rej = 0

    odd_P_omit_neg_key_mismatch = 0
    odd_P_omit_neg_sig_fail = 0
    odd_P_omit_neg_forced_pk_fail = 0
    even_P_omit_neg_sig_ok = 0

    for idx in range(num_keys):
        d = rng.randrange(1, N)
        m_root = rng.randbytes(32)
        msg = rng.randbytes(32)
        aux = rng.randbytes(32)

        # Raw internal public key P_raw = [d] G
        P_raw = scalar_mul_unreduced(d, G_AFF)
        assert P_raw is not None and on_curve(P_raw)
        p_is_odd = not has_even_y(P_raw)
        if p_is_odd:
            odd_P_count += 1
            d_even = N - d
        else:
            even_P_count += 1
            d_even = d

        # Verify even-y normalization: P = [d_even] G == lift_x(x(P_raw))
        P_even = scalar_mul_unreduced(d_even, G_AFF)
        assert P_even is not None and has_even_y(P_even)
        assert P_even == lift_x(P_raw[0])
        norm_even_ok += 1

        # BIP-341 tagged tweak t = H_TapTweak(x(P) || m)
        t_bytes = tagged_hash("TapTweak", int_to_bytes32(P_even[0]) + m_root)
        t = bytes_to_int(t_bytes)
        assert 1 <= t < N

        # Output key Q = P_even + [t] G and tweaked secret d_Q = (d_even + t) mod n
        tG = scalar_mul_unreduced(t, G_AFF)
        Q = point_add(P_even, tG)
        assert Q is not None and on_curve(Q)
        d_Q = (d_even + t) % N
        assert 1 <= d_Q < N

        # Verify d_Q * G == Q identically (both x and y coordinates)
        dQ_G = scalar_mul_unreduced(d_Q, G_AFF)
        assert dQ_G == Q
        dQ_G_eq_Q_ok += 1

        if has_even_y(Q):
            even_Q_count += 1
        else:
            odd_Q_count += 1

        pk_Q_x = int_to_bytes32(Q[0])

        # (b) Sign and verify BIP-340 Schnorr key-path signature solely against x(Q)
        sig = bip340_sign(d_Q, msg, aux)
        assert bip340_verify(pk_Q_x, msg, sig)
        sig_valid_ok += 1

        # Negative check 1: tamper message -> must reject
        bad_msg = bytes([msg[0] ^ 1]) + msg[1:]
        assert not bip340_verify(pk_Q_x, bad_msg, sig)
        msg_tamper_rej += 1

        # Negative check 2: tamper script-tree root m -> different tweak/key Q' -> must reject
        bad_root = bytes([m_root[0] ^ 1]) + m_root[1:]
        t_bad = bytes_to_int(tagged_hash("TapTweak", int_to_bytes32(P_even[0]) + bad_root))
        Q_bad_root = point_add(P_even, scalar_mul_unreduced(t_bad, G_AFF))
        assert Q_bad_root is not None and Q_bad_root[0] != Q[0]
        assert not bip340_verify(int_to_bytes32(Q_bad_root[0]), msg, sig)
        root_tamper_rej += 1

        # (c) Omit odd-y internal-key negation: d_Q_unneg = (d + t) mod n
        d_Q_unneg = (d + t) % N
        assert 1 <= d_Q_unneg < N
        Q_unneg = scalar_mul_unreduced(d_Q_unneg, G_AFF)
        assert Q_unneg is not None
        sig_unneg = bip340_sign(d_Q_unneg, msg, aux)
        ver_unneg = bip340_verify(pk_Q_x, msg, sig_unneg)

        if p_is_odd:
            # On odd-y P_raw, [d + t]G != P_even + [t]G (and x-coords differ)
            assert Q_unneg[0] != Q[0]
            odd_P_omit_neg_key_mismatch += 1
            assert not ver_unneg
            odd_P_omit_neg_sig_fail += 1
            # Also check forced-x(Q) signing with BOTH +d_Q_unneg and -d_Q_unneg
            sig_f1 = bip340_sign_forced_pk(d_Q_unneg, pk_Q_x, msg, aux)
            sig_f2 = bip340_sign_forced_pk(N - d_Q_unneg, pk_Q_x, msg, aux)
            assert not bip340_verify(pk_Q_x, msg, sig_f1)
            assert not bip340_verify(pk_Q_x, msg, sig_f2)
            odd_P_omit_neg_forced_pk_fail += 1
        else:
            assert Q_unneg == Q and ver_unneg
            even_P_omit_neg_sig_ok += 1

    # Bonus: 10 BIP-341 key-path-only (empty script tree m = b"") trials
    keypath_only_ok = 0
    for _ in range(10):
        d = rng.randrange(1, N)
        msg = rng.randbytes(32)
        aux = rng.randbytes(32)
        P_raw = scalar_mul_unreduced(d, G_AFF)
        assert P_raw is not None
        d_even = d if has_even_y(P_raw) else N - d
        P_even = scalar_mul_unreduced(d_even, G_AFF)
        assert P_even is not None and has_even_y(P_even)
        t = bytes_to_int(tagged_hash("TapTweak", int_to_bytes32(P_even[0])))
        Q = point_add(P_even, scalar_mul_unreduced(t, G_AFF))
        d_Q = (d_even + t) % N
        assert Q is not None and scalar_mul_unreduced(d_Q, G_AFF) == Q
        sig = bip340_sign(d_Q, msg, aux)
        assert bip340_verify(int_to_bytes32(Q[0]), msg, sig)
        keypath_only_ok += 1

    res = {
        "seed": 8614,
        "curve": "secp256k1",
        "cert_unreduced_nG_is_O": 1,
        "cert_unreduced_nm1G_is_negG": 1,
        "keys_tested": num_keys,
        "even_y_internal_keys": even_P_count,
        "odd_y_internal_keys": odd_P_count,
        "even_y_output_keys": even_Q_count,
        "odd_y_output_keys": odd_Q_count,
        "even_y_norm_verified": norm_even_ok,
        "dQ_G_eq_Q_verified": dQ_G_eq_Q_ok,
        "bip340_tweaked_sigs_accepted": sig_valid_ok,
        "msg_tamper_rejected": msg_tamper_rej,
        "root_tamper_rejected": root_tamper_rej,
        "odd_y_omit_neg_key_mismatch": odd_P_omit_neg_key_mismatch,
        "odd_y_omit_neg_sig_rejected": odd_P_omit_neg_sig_fail,
        "odd_y_omit_neg_forced_pk_rejected": odd_P_omit_neg_forced_pk_fail,
        "even_y_omit_neg_sig_accepted": even_P_omit_neg_sig_ok,
        "keypath_empty_root_ok": keypath_only_ok,
        "violations": 0,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"Verified BIP-341 Taproot tweaking & BIP-340 Schnorr on secp256k1 across {num_keys} keys "
        f"({even_P_count} even-y, {odd_P_count} odd-y internal; {even_Q_count} even-y, {odd_Q_count} odd-y output): "
        f"100/100 d_Q*G=Q, 100/100 valid sigs, {odd_P_omit_neg_sig_fail}/{odd_P_count} odd-y omit-neg rejected "
        f"in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
