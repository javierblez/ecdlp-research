#!/usr/bin/env python3
"""Independent pure-stdlib verifier for T-8625:
RFC 9381-style ECVRF (Prove, Verify, ProofToHash) with RFC 6979 HMAC-SHA256
deterministic nonce derivation, unique verifiable output, forged-Gamma rejection,
and 100% exact 256-bit secret-key extraction under DLEQ nonce reuse on secp256k1.
"""

import hashlib
import hmac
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
SUITE = b"\xfe"  # Domain suite string for ECVRF-SECP256K1-SHA256-TAI


def on_curve(pt: tuple[int, int] | None) -> bool:
    if pt is None:
        return True
    x, y = pt
    return 0 <= x < P and 0 <= y < P and (y * y - (x * x * x + 7)) % P == 0


def point_to_bytes(pt: tuple[int, int]) -> bytes:
    """SEC1 compressed 33-byte point encoding."""
    prefix = b"\x02" if (pt[1] & 1) == 0 else b"\x03"
    return prefix + pt[0].to_bytes(32, "big")


def bytes_to_point(b: bytes) -> tuple[int, int] | None:
    if len(b) != 33 or b[0] not in (2, 3):
        return None
    x = int.from_bytes(b[1:], "big")
    if x >= P:
        return None
    rhs = (pow(x, 3, P) + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    if (y * y) % P != rhs:
        return None
    if (y & 1) != (b[0] & 1):
        y = P - y
    return (x, y)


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


def encode_to_curve_tai(Y_bytes: bytes, alpha: bytes) -> tuple[int, int]:
    """RFC 9381 Section 5.4.1.1 try-and-increment hash-to-curve on secp256k1."""
    for ctr in range(256):
        h = hashlib.sha256(SUITE + b"\x01" + Y_bytes + alpha + bytes([ctr]) + b"\x00").digest()
        pt = bytes_to_point(b"\x02" + h)
        if pt is not None:
            return pt
    raise RuntimeError("encode_to_curve_tai failed after 256 counters")


def nonce_rfc6979(sk: int, h_bytes: bytes) -> int:
    """RFC 9381 Section 5.4.2.1 / RFC 6979 Section 3.2 HMAC-SHA256 deterministic nonce."""
    h1 = hashlib.sha256(h_bytes).digest()
    x_bytes = sk.to_bytes(32, "big")
    v = b"\x01" * 32
    k = b"\x00" * 32
    k = hmac.new(k, v + b"\x00" + x_bytes + h1, hashlib.sha256).digest()
    v = hmac.new(k, v, hashlib.sha256).digest()
    k = hmac.new(k, v + b"\x01" + x_bytes + h1, hashlib.sha256).digest()
    v = hmac.new(k, v, hashlib.sha256).digest()
    while True:
        v = hmac.new(k, v, hashlib.sha256).digest()
        cand = int.from_bytes(v, "big")
        if 1 <= cand < N:
            return cand
        k = hmac.new(k, v + b"\x00", hashlib.sha256).digest()
        v = hmac.new(k, v, hashlib.sha256).digest()


def ecvrf_challenge(
    Y: tuple[int, int],
    H: tuple[int, int],
    Gamma: tuple[int, int],
    U: tuple[int, int],
    V: tuple[int, int],
) -> int:
    """RFC 9381 Section 5.4.3 128-bit Fiat-Shamir Chaum-Pedersen challenge."""
    digest = hashlib.sha256(
        SUITE
        + b"\x02"
        + point_to_bytes(Y)
        + point_to_bytes(H)
        + point_to_bytes(Gamma)
        + point_to_bytes(U)
        + point_to_bytes(V)
        + b"\x00"
    ).digest()
    return int.from_bytes(digest[:16], "big")


def ecvrf_proof_to_hash(pi_bytes: bytes) -> bytes:
    """RFC 9381 Section 5.2 ProofToHash: deterministic 32-byte VRF output beta."""
    assert len(pi_bytes) == 81
    gamma_bytes = pi_bytes[:33]
    Gamma = bytes_to_point(gamma_bytes)
    assert Gamma is not None and on_curve(Gamma)
    # Cofactor h = 1 on secp256k1, so h * Gamma == Gamma
    return hashlib.sha256(SUITE + b"\x03" + point_to_bytes(Gamma) + b"\x00").digest()


def ecvrf_prove(sk: int, alpha: bytes, forced_k: int | None = None) -> tuple[bytes, tuple[int, int], int, int]:
    """RFC 9381 Section 5.1 ECVRF_prove returning (pi_81bytes, Gamma, c, s)."""
    assert 1 <= sk < N
    Y = scalar_mul_unreduced(sk, G_AFF)
    assert Y is not None
    Y_bytes = point_to_bytes(Y)
    H = encode_to_curve_tai(Y_bytes, alpha)
    Gamma = scalar_mul_unreduced(sk, H)
    assert Gamma is not None
    k = forced_k if forced_k is not None else nonce_rfc6979(sk, point_to_bytes(H))
    assert 1 <= k < N
    U = scalar_mul_unreduced(k, G_AFF)
    V = scalar_mul_unreduced(k, H)
    assert U is not None and V is not None
    c = ecvrf_challenge(Y, H, Gamma, U, V)
    s = (k + c * sk) % N
    pi_bytes = point_to_bytes(Gamma) + c.to_bytes(16, "big") + s.to_bytes(32, "big")
    return pi_bytes, Gamma, c, s


def ecvrf_verify(Y: tuple[int, int], pi_bytes: bytes, alpha: bytes) -> tuple[bool, bytes | None]:
    """RFC 9381 Section 5.3 ECVRF_verify returning (valid, beta_or_None)."""
    if len(pi_bytes) != 81 or not on_curve(Y):
        return False, None
    Gamma = bytes_to_point(pi_bytes[:33])
    if Gamma is None:
        return False, None
    c = int.from_bytes(pi_bytes[33:49], "big")
    s = int.from_bytes(pi_bytes[49:81], "big")
    if s >= N:
        return False, None
    H = encode_to_curve_tai(point_to_bytes(Y), alpha)
    U = point_add(scalar_mul_unreduced(s, G_AFF), point_neg(scalar_mul_unreduced(c, Y)))
    V = point_add(scalar_mul_unreduced(s, H), point_neg(scalar_mul_unreduced(c, Gamma)))
    if U is None or V is None:
        return False, None
    c_check = ecvrf_challenge(Y, H, Gamma, U, V)
    if c_check != c:
        return False, None
    return True, ecvrf_proof_to_hash(pi_bytes)


def main() -> None:
    t0 = time.perf_counter()

    # 1. Certify exact secp256k1 parameters with UNREDUCED [n]G = O & [n-1]G = -G
    assert on_curve(G_AFF)
    assert scalar_mul_unreduced(N, G_AFF) is None
    assert scalar_mul_unreduced(N - 1, G_AFF) == point_neg(G_AFF)

    rng = random.Random(8625)
    num_trials = 50

    # (a) 50 honest ECVRF trials: completeness, RFC 6979 determinism, and output uniqueness
    honest_accepted = 0
    rfc6979_det_ok = 0
    alt_nonce_unique_gamma_ok = 0
    msg_tamper_rejected = 0

    # (b) 50 forged Gamma' != [x]H rejection trials (25 Gamma+G forged-DLEQ + 25 wrong-key [x']H)
    forged_gamma_rejected = 0
    forged_shift_rejected = 0
    forged_altkey_rejected = 0

    for idx in range(num_trials):
        x = rng.randrange(1, N)
        Y = scalar_mul_unreduced(x, G_AFF)
        assert Y is not None
        alpha = rng.randbytes(32)

        pi1, Gamma1, c1, s1 = ecvrf_prove(x, alpha)
        beta1 = ecvrf_proof_to_hash(pi1)
        ok1, beta_ver1 = ecvrf_verify(Y, pi1, alpha)
        assert ok1 and beta_ver1 == beta1
        honest_accepted += 1

        # RFC 6979 determinism: second call yields bit-identical proof & output
        pi1_rep, _, _, _ = ecvrf_prove(x, alpha)
        assert pi1_rep == pi1
        rfc6979_det_ok += 1

        # Output uniqueness across independent valid nonces k_alt != k_rfc6979
        k_alt = rng.randrange(1, N)
        pi_alt, Gamma_alt, _, _ = ecvrf_prove(x, alpha, forced_k=k_alt)
        ok_alt, beta_alt = ecvrf_verify(Y, pi_alt, alpha)
        assert ok_alt and Gamma_alt == Gamma1 and beta_alt == beta1
        alt_nonce_unique_gamma_ok += 1

        # Message tamper must reject
        bad_alpha = bytes([alpha[0] ^ 1]) + alpha[1:]
        ok_bad_msg, _ = ecvrf_verify(Y, pi1, bad_alpha)
        assert not ok_bad_msg
        msg_tamper_rejected += 1

        # Forged Gamma' != [x] H(alpha)
        H = encode_to_curve_tai(point_to_bytes(Y), alpha)
        if idx % 2 == 0:
            # Strategy 1: shift Gamma' = Gamma + G and attempt fresh DLEQ transcript
            Gamma_bad = point_add(Gamma1, G_AFF)
            assert Gamma_bad is not None and Gamma_bad != Gamma1
            k_f = rng.randrange(1, N)
            U_f = scalar_mul_unreduced(k_f, G_AFF)
            V_f = scalar_mul_unreduced(k_f, H)
            assert U_f is not None and V_f is not None
            c_f = ecvrf_challenge(Y, H, Gamma_bad, U_f, V_f)
            s_f = (k_f + c_f * x) % N
            pi_bad = point_to_bytes(Gamma_bad) + c_f.to_bytes(16, "big") + s_f.to_bytes(32, "big")
            ok_bad, _ = ecvrf_verify(Y, pi_bad, alpha)
            assert not ok_bad
            forged_gamma_rejected += 1
            forged_shift_rejected += 1
        else:
            # Strategy 2: use Gamma' = [x'] H for wrong secret x' != x with valid-looking proof for x'
            x_bad = (x + rng.randrange(1, N - 1)) % N
            if x_bad == 0:
                x_bad = 1
            assert x_bad != x
            Gamma_bad = scalar_mul_unreduced(x_bad, H)
            assert Gamma_bad is not None and Gamma_bad != Gamma1
            k_f = rng.randrange(1, N)
            U_f = scalar_mul_unreduced(k_f, G_AFF)
            V_f = scalar_mul_unreduced(k_f, H)
            assert U_f is not None and V_f is not None
            c_f = ecvrf_challenge(Y, H, Gamma_bad, U_f, V_f)
            s_f = (k_f + c_f * x_bad) % N
            pi_bad = point_to_bytes(Gamma_bad) + c_f.to_bytes(16, "big") + s_f.to_bytes(32, "big")
            ok_bad, _ = ecvrf_verify(Y, pi_bad, alpha)
            assert not ok_bad
            forged_gamma_rejected += 1
            forged_altkey_rejected += 1

    # (c) 50 DLEQ nonce-reuse incidents (k_1 = k_2 on m_1 != m_2) -> 100% exact 256-bit key extraction
    nonce_reuse_both_valid = 0
    nonce_reuse_key_extracted = 0
    nonce_reuse_nonce_recovered = 0

    for _ in range(num_trials):
        x = rng.randrange(1, N)
        Y = scalar_mul_unreduced(x, G_AFF)
        assert Y is not None
        m1 = rng.randbytes(32)
        m2 = rng.randbytes(32)
        while m2 == m1:
            m2 = rng.randbytes(32)
        k_shared = rng.randrange(1, N)

        pi1, _, c1, s1 = ecvrf_prove(x, m1, forced_k=k_shared)
        pi2, _, c2, s2 = ecvrf_prove(x, m2, forced_k=k_shared)
        ok1, _ = ecvrf_verify(Y, pi1, m1)
        ok2, _ = ecvrf_verify(Y, pi2, m2)
        assert ok1 and ok2 and c1 != c2
        nonce_reuse_both_valid += 1

        # Exact algebraic extraction solely from public (c1, s1, c2, s2):
        # s1 = k + c1*x, s2 = k + c2*x => x = (s1 - s2) * (c1 - c2)^(-1) mod N
        dc = (c1 - c2) % N
        assert dc != 0
        x_rec = ((s1 - s2) * pow(dc, N - 2, N)) % N
        assert x_rec == x
        assert scalar_mul_unreduced(x_rec, G_AFF) == Y
        nonce_reuse_key_extracted += 1

        k_rec = (s1 - c1 * x_rec) % N
        assert k_rec == k_shared
        nonce_reuse_nonce_recovered += 1

    res = {
        "seed": 8625,
        "curve": "secp256k1",
        "cert_unreduced_nG_is_O": 1,
        "cert_unreduced_nm1G_is_negG": 1,
        "honest_trials": num_trials,
        "honest_accepted": honest_accepted,
        "rfc6979_deterministic_ok": rfc6979_det_ok,
        "alt_nonce_unique_gamma_ok": alt_nonce_unique_gamma_ok,
        "msg_tamper_rejected": msg_tamper_rejected,
        "forged_gamma_trials": num_trials,
        "forged_gamma_rejected": forged_gamma_rejected,
        "forged_shift_rejected": forged_shift_rejected,
        "forged_altkey_rejected": forged_altkey_rejected,
        "nonce_reuse_trials": num_trials,
        "nonce_reuse_both_proofs_valid": nonce_reuse_both_valid,
        "nonce_reuse_exact_key_extracted": nonce_reuse_key_extracted,
        "nonce_reuse_exact_nonce_recovered": nonce_reuse_nonce_recovered,
        "violations": 0,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"Verified RFC 9381 ECVRF on secp256k1: {honest_accepted}/50 honest accepted & unique, "
        f"{forged_gamma_rejected}/50 forged Gamma' rejected, "
        f"{nonce_reuse_key_extracted}/50 exact 256-bit secret keys extracted under nonce reuse "
        f"in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
