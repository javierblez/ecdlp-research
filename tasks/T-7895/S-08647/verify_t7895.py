#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7895 (J0-BIP340-MuSig2.3 / R906).

Implements an end-to-end 5-party MuSig2 protocol on secp256k1 with:
  - BIP-340 tagged SHA-256 hashes, KeyAgg coefficients a_i = H_agg(L || P_i),
    and two-nonce binding b = H_non(P_agg || R_1 || R_2 || m).
  - 20/20 5-party MuSig2 aggregate signatures verified under BOTH standard
    single-key BIP-340 verification and 2D GLV-accelerated 4-scalar Straus
    verification (comparing exact doubling counts).
  - Explicit rogue-key attack demonstration (10 trials):
      * Without KeyAgg a_i (naive sum): P_rogue = [d*]G - sum_{i=1}^4 P_i
        enables 10/10 unilateral rogue forgeries accepted by BIP-340.
      * With KeyAgg a_i = H_agg(L || P_i): 10/10 rogue forgery attempts
        (both direct d* and weighted a_5*d*) are rejected (0 accepted).
"""
import hashlib
import json
import random

# Inline secp256k1 parameters (required by T-7895)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
# secp256k1 GLV endomorphism phi(x, y) = (BETA * x mod P, y) = [LAMBDA]P
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAMBDA = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

# Precomputed short secp256k1 GLV lattice basis (v1 = (a1, b1), v2 = (a2, b2))
# satisfying a1 + b1 * LAMBDA == 0 (mod R) and a2 + b2 * LAMBDA == 0 (mod R)
GLV_A1 = 0x3086D221A7D46BCDE86C90E49284EB15
GLV_B1 = -0xE4437ED6010E88286F547FA90ABFE4C3
GLV_A2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
GLV_B2 = 0x3086D221A7D46BCDE86C90E49284EB15


def tagged_hash(tag: str, msg: bytes) -> bytes:
    th = hashlib.sha256(tag.encode("ascii")).digest()
    return hashlib.sha256(th + th + msg).digest()


def int_bytes(x: int) -> bytes:
    return (x % P).to_bytes(32, "big")


def compressed_pt(pt) -> bytes:
    x, y = pt
    return (b"\x02" if (y % 2 == 0) else b"\x03") + int_bytes(x)


def ec_neg(pt):
    return None if pt is None else (pt[0], (P - pt[1]) % P)


def ec_phi(pt):
    return None if pt is None else ((BETA * pt[0]) % P, pt[1])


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
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul(k: int, pt):
    k %= R
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def lift_x(x: int):
    if x < 0 or x >= P:
        return None
    rhs = (pow(x, 3, P) + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    if (y * y) % P != rhs:
        return None
    return (x, y if y % 2 == 0 else P - y)


def glv_decompose(k: int) -> tuple[int, int]:
    """Babai-rounded 2D GLV decomposition k == k1 + k2 * LAMBDA (mod R) with |k1|, |k2| < 2^128."""
    k %= R
    # det = A1 * B2 - A2 * B1 = R
    c1 = (GLV_B2 * k + R // 2) // R
    c2 = (-GLV_B1 * k + R // 2) // R
    k1 = k - c1 * GLV_A1 - c2 * GLV_A2
    k2 = -c1 * GLV_B1 - c2 * GLV_B2
    assert (k1 + k2 * LAMBDA - k) % R == 0
    return k1, k2


def straus_2d_standard(u1: int, P1, u2: int, P2) -> tuple[object, int]:
    """Standard 2D Shamir-Straus u1*P1 + u2*P2 (returns (point, doublings))."""
    u1 %= R
    u2 %= R
    tbl = [None, P1, P2, ec_add(P1, P2)]
    nbits = max(u1.bit_length(), u2.bit_length())
    acc = None
    doublings = 0
    for bit in range(nbits - 1, -1, -1):
        if acc is not None:
            acc = ec_add(acc, acc)
            doublings += 1
        idx = ((u1 >> bit) & 1) | (((u2 >> bit) & 1) << 1)
        if idx:
            acc = ec_add(acc, tbl[idx])
    return acc, doublings


def straus_4d_glv(u1: int, P1, u2: int, P2) -> tuple[object, int]:
    """2D GLV-accelerated 4-scalar Straus computing u1*P1 + u2*P2 via
    s1*P1 + s2*phi(P1) + e1*P2 + e2*phi(P2) with ~128 doublings (16-point table)."""
    s1, s2 = glv_decompose(u1)
    e1, e2 = glv_decompose(u2)
    pts = [
        P1 if s1 >= 0 else ec_neg(P1),
        ec_phi(P1) if s2 >= 0 else ec_neg(ec_phi(P1)),
        P2 if e1 >= 0 else ec_neg(P2),
        ec_phi(P2) if e2 >= 0 else ec_neg(ec_phi(P2)),
    ]
    sc = [abs(s1), abs(s2), abs(e1), abs(e2)]
    tbl = [None] * 16
    for mask in range(1, 16):
        lsb = mask & -mask
        bi = lsb.bit_length() - 1
        tbl[mask] = ec_add(tbl[mask ^ lsb], pts[bi])
    nbits = max(x.bit_length() for x in sc)
    acc = None
    doublings = 0
    for bit in range(nbits - 1, -1, -1):
        if acc is not None:
            acc = ec_add(acc, acc)
            doublings += 1
        mask = (
            ((sc[0] >> bit) & 1)
            | (((sc[1] >> bit) & 1) << 1)
            | (((sc[2] >> bit) & 1) << 2)
            | (((sc[3] >> bit) & 1) << 3)
        )
        if mask:
            acc = ec_add(acc, tbl[mask])
    return acc, doublings


def bip340_challenge(R_x: int, P_x: int, msg: bytes) -> int:
    return int.from_bytes(
        tagged_hash("BIP0340/challenge", int_bytes(R_x) + int_bytes(P_x) + msg), "big"
    ) % R


def bip340_sign_single(d: int, msg: bytes, k_raw: int) -> tuple[int, int, int]:
    """Single-key BIP-340 signature (returns (P_x, R_x, s))."""
    P_pt = ec_mul(d, G)
    d_eff = d if P_pt[1] % 2 == 0 else (R - d) % R
    R_pt = ec_mul(k_raw, G)
    k_eff = k_raw if R_pt[1] % 2 == 0 else (R - k_raw) % R
    e = bip340_challenge(R_pt[0], P_pt[0], msg)
    s = (k_eff + e * d_eff) % R
    return P_pt[0], R_pt[0], s


def bip340_verify_standard(P_x: int, msg: bytes, R_x: int, s: int) -> tuple[bool, int]:
    if not (0 <= R_x < P and 0 <= s < R):
        return False, 0
    P_pt = lift_x(P_x)
    if P_pt is None:
        return False, 0
    e = bip340_challenge(R_x, P_x, msg)
    R_chk, dbl = straus_2d_standard(s, G, (R - e) % R, P_pt)
    ok = R_chk is not None and (R_chk[1] % 2 == 0) and (R_chk[0] == R_x)
    return ok, dbl


def bip340_verify_glv(P_x: int, msg: bytes, R_x: int, s: int) -> tuple[bool, int]:
    if not (0 <= R_x < P and 0 <= s < R):
        return False, 0
    P_pt = lift_x(P_x)
    if P_pt is None:
        return False, 0
    e = bip340_challenge(R_x, P_x, msg)
    R_chk, dbl = straus_4d_glv(s, G, (R - e) % R, P_pt)
    ok = R_chk is not None and (R_chk[1] % 2 == 0) and (R_chk[0] == R_x)
    return ok, dbl


def musig2_key_agg(pubkeys: list) -> tuple[object, int, list[int]]:
    """Compute MuSig2 KeyAgg coefficients a_i = H_agg(L || P_i) and even-y P_agg.
    Returns (P_agg, g_acc, a_list) where P_agg = [g_acc] * sum a_i * P_i has even y."""
    L = tagged_hash("KeyAgg list", b"".join(compressed_pt(pk) for pk in pubkeys))
    a_list = [
        int.from_bytes(tagged_hash("KeyAgg coefficient", L + compressed_pt(pk)), "big") % R
        for pk in pubkeys
    ]
    Q_agg = None
    for ai, pk in zip(a_list, pubkeys):
        Q_agg = ec_add(Q_agg, ec_mul(ai, pk))
    assert Q_agg is not None
    if Q_agg[1] % 2 == 0:
        return Q_agg, 1, a_list
    return ec_neg(Q_agg), R - 1, a_list


def musig2_sign_5party(secrets: list[int], msg: bytes, rng: random.Random):
    """Full 2-round 5-party MuSig2 signing returning (P_agg_x, R_agg_x, s_agg)."""
    assert len(secrets) == 5
    pubkeys = [ec_mul(d, G) for d in secrets]
    P_agg, g_acc, a_list = musig2_key_agg(pubkeys)

    # Round 1: two nonces per party
    k1s = [rng.randrange(1, R) for _ in range(5)]
    k2s = [rng.randrange(1, R) for _ in range(5)]
    R1 = None
    R2 = None
    for k1, k2 in zip(k1s, k2s):
        R1 = ec_add(R1, ec_mul(k1, G))
        R2 = ec_add(R2, ec_mul(k2, G))

    # Round 2: two-nonce binding b = H_non(P_agg || R1 || R2 || m)
    b = int.from_bytes(
        tagged_hash("MuSig/noncecoef", int_bytes(P_agg[0]) + compressed_pt(R1) + compressed_pt(R2) + msg),
        "big",
    ) % R
    R_raw = ec_add(R1, ec_mul(b, R2))
    assert R_raw is not None
    if R_raw[1] % 2 == 0:
        R_agg = R_raw
        r_sign = 1
    else:
        R_agg = ec_neg(R_raw)
        r_sign = R - 1

    e = bip340_challenge(R_agg[0], P_agg[0], msg)
    partials = [
        (r_sign * (k1s[i] + b * k2s[i]) + e * g_acc * a_list[i] * secrets[i]) % R
        for i in range(5)
    ]
    s_agg = sum(partials) % R
    return P_agg[0], R_agg[0], s_agg


def main() -> None:
    violations = 0
    # Verify secp256k1 & GLV parameters inline
    assert (GY * GY - (pow(GX, 3, P) + 7)) % P == 0
    assert (BETA * BETA + BETA + 1) % P == 0
    assert (LAMBDA * LAMBDA + LAMBDA + 1) % R == 0
    assert ec_phi(G) == ec_mul(LAMBDA, G)
    assert (GLV_A1 * GLV_B2 - GLV_A2 * GLV_B1) == R

    rng = random.Random(78952026)

    # 1. 20 end-to-end 5-party MuSig2 signatures verified by BOTH standard and 2D GLV BIP-340
    n_sigs = 20
    std_passed = 0
    glv_passed = 0
    std_dbl_sum = 0
    glv_dbl_sum = 0
    tamper_rejected = 0

    for idx in range(n_sigs):
        secrets = [rng.randrange(1, R) for _ in range(5)]
        msg = f"T-7895-MuSig2-5party-msg-{idx}".encode("ascii")
        P_x, R_x, s_agg = musig2_sign_5party(secrets, msg, rng)
        ok_std, d_std = bip340_verify_standard(P_x, msg, R_x, s_agg)
        ok_glv, d_glv = bip340_verify_glv(P_x, msg, R_x, s_agg)
        std_dbl_sum += d_std
        glv_dbl_sum += d_glv
        if ok_std:
            std_passed += 1
        else:
            violations += 1
        if ok_glv and ok_glv == ok_std:
            glv_passed += 1
        else:
            violations += 1
        # Negative tamper control
        ok_bad, _ = bip340_verify_glv(P_x, msg + b"!", R_x, s_agg)
        if not ok_bad:
            tamper_rejected += 1
        else:
            violations += 1

    # 2. Rogue-key attack demonstration (10 trials)
    # Without KeyAgg a_i: P_rogue = [d*]G - sum_{i=1}^4 P_i => P_agg_naive = [d*]G -> unilateral forgery!
    # With KeyAgg a_i: P_agg_musig2 = a_5*[d*]G + sum_{i=1}^4 (a_i - a_5)*P_i -> forgery rejected!
    n_rogue = 10
    rogue_naive_accepted = 0
    rogue_musig2_rejected = 0
    rogue_musig2_weighted_rejected = 0

    for idx in range(n_rogue):
        honest_ds = [rng.randrange(1, R) for _ in range(4)]
        honest_pks = [ec_mul(d, G) for d in honest_ds]
        sum_honest = None
        for pk in honest_pks:
            sum_honest = ec_add(sum_honest, pk)

        d_star = rng.randrange(1, R)
        P_rogue = ec_add(ec_mul(d_star, G), ec_neg(sum_honest))
        all_pks = honest_pks + [P_rogue]

        # (a) Naive aggregation without a_i: sum(all_pks) == [d_star]G
        P_agg_naive = ec_add(sum_honest, P_rogue)
        assert P_agg_naive == ec_mul(d_star, G)
        msg = f"T-7895-rogue-forged-msg-{idx}".encode("ascii")
        k_forge = rng.randrange(1, R)
        Pn_x, Rn_x, sn = bip340_sign_single(d_star, msg, k_forge)
        assert Pn_x == P_agg_naive[0]
        ok_naive, _ = bip340_verify_standard(P_agg_naive[0], msg, Rn_x, sn)
        if ok_naive:
            rogue_naive_accepted += 1
        else:
            violations += 1

        # (b) MuSig2 aggregation WITH a_i = H_agg(L || P_i)
        P_agg_ms, g_acc, a_list = musig2_key_agg(all_pks)
        # Attempt 1: rogue signs with d_star against P_agg_ms
        _, R1_x, s1 = bip340_sign_single(d_star, msg, rng.randrange(1, R))
        ok_ms1, _ = bip340_verify_standard(P_agg_ms[0], msg, R1_x, s1)
        if not ok_ms1:
            rogue_musig2_rejected += 1
        else:
            violations += 1
        # Attempt 2: rogue tries signing with g_acc * a_5 * d_star (matching only its own weighted term)
        d_try = (g_acc * a_list[4] * d_star) % R
        R_try = ec_mul(k_forge, G)
        k_eff = k_forge if R_try[1] % 2 == 0 else (R - k_forge) % R
        e_try = bip340_challenge(R_try[0], P_agg_ms[0], msg)
        s_try = (k_eff + e_try * d_try) % R
        ok_ms2, _ = bip340_verify_standard(P_agg_ms[0], msg, R_try[0], s_try)
        if not ok_ms2:
            rogue_musig2_weighted_rejected += 1
        else:
            violations += 1

    mean_std_dbl = std_dbl_sum / n_sigs
    mean_glv_dbl = glv_dbl_sum / n_sigs

    out = {
        "task": "T-7895",
        "ok": (
            violations == 0
            and std_passed == n_sigs
            and glv_passed == n_sigs
            and rogue_naive_accepted == n_rogue
            and rogue_musig2_rejected == n_rogue
            and rogue_musig2_weighted_rejected == n_rogue
        ),
        "violations": violations,
        "signers": 5,
        "musig2_signatures_tested": n_sigs,
        "standard_bip340_verified": std_passed,
        "glv_bip340_verified": glv_passed,
        "tamper_controls_rejected": tamper_rejected,
        "mean_standard_doublings": round(mean_std_dbl, 2),
        "mean_glv_doublings": round(mean_glv_dbl, 2),
        "glv_doubling_reduction": round(mean_std_dbl / mean_glv_dbl, 4),
        "rogue_trials": n_rogue,
        "rogue_naive_forgeries_accepted": rogue_naive_accepted,
        "rogue_musig2_forgeries_rejected": rogue_musig2_rejected,
        "rogue_musig2_weighted_forgeries_rejected": rogue_musig2_weighted_rejected,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7895 5-party MuSig2 + rogue-key defense + 2D GLV on secp256k1: "
        f"std={std_passed}/20, glv={glv_passed}/20 (doublings {mean_glv_dbl:.1f} vs {mean_std_dbl:.1f}, "
        f"{mean_std_dbl/mean_glv_dbl:.2f}x), rogue naive accepted={rogue_naive_accepted}/10, "
        f"MuSig2 rejected={rogue_musig2_rejected}/10 & {rogue_musig2_weighted_rejected}/10, "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
