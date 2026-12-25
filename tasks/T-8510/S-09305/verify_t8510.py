#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8510:
Naive Schnorr rogue-key forgery vs. MuSig2 key-aggregation defense
a_i = H(L || P_i) and 2-round 3-of-3 BIP-340-style signing on exact secp256k1.
"""

import hashlib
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
        return False
    x, y = pt
    return 0 <= x < P and 0 <= y < P and (y * y - (x * x * x + B)) % P == 0


def has_even_y(pt) -> bool:
    return pt is not None and (pt[1] % 2 == 0)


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


def jac_dbl(J):
    X1, Y1, Z1 = J
    if Z1 == 0 or Y1 == 0:
        return (0, 1, 0)
    Y1sq = (Y1 * Y1) % P
    S = (4 * X1 * Y1sq) % P
    M = (3 * X1 * X1) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y1sq * Y1sq) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add(J1, J2):
    X1, Y1, Z1 = J1
    X2, Y2, Z2 = J2
    if Z1 == 0:
        return J2
    if Z2 == 0:
        return J1
    Z1sq = (Z1 * Z1) % P
    Z2sq = (Z2 * Z2) % P
    U1 = (X1 * Z2sq) % P
    U2 = (X2 * Z1sq) % P
    S1 = (Y1 * Z2sq * Z2) % P
    S2 = (Y2 * Z1sq * Z1) % P
    if U1 == U2:
        if S1 == S2:
            return jac_dbl(J1)
        return (0, 1, 0)
    H = (U2 - U1) % P
    R = (S2 - S1) % P
    H2 = (H * H) % P
    H3 = (H2 * H) % P
    U1H2 = (U1 * H2) % P
    X3 = (R * R - H3 - 2 * U1H2) % P
    Y3 = (R * (U1H2 - X3) - S1 * H3) % P
    Z3 = (H * Z1 * Z2) % P
    return (X3, Y3, Z3)


def jac_to_aff(J):
    X, Y, Z = J
    if Z == 0:
        return None
    iz = pow(Z, -1, P)
    iz2 = (iz * iz) % P
    return ((X * iz2) % P, (Y * iz2 * iz) % P)


def ec_mul_unreduced(k: int, pt):
    """Exact Jacobian binary double-and-add with NO modular reduction of k."""
    if pt is None or k == 0:
        return None
    R = (0, 1, 0)
    Q = (pt[0], pt[1], 1)
    while k > 0:
        if k & 1:
            R = jac_add(R, Q)
        Q = jac_dbl(Q)
        k >>= 1
    return jac_to_aff(R)


def ser_point(pt) -> bytes:
    x, y = pt
    return (b"\x02" if (y % 2 == 0) else b"\x03") + x.to_bytes(32, "big")


def x_bytes(pt) -> bytes:
    return pt[0].to_bytes(32, "big")


def tagged_hash(tag: bytes, msg: bytes) -> bytes:
    th = hashlib.sha256(tag).digest()
    return hashlib.sha256(th + th + msg).digest()


def bip340_challenge(R, pk, msg: bytes) -> int:
    return int.from_bytes(tagged_hash(b"BIP0340/challenge", x_bytes(R) + x_bytes(pk) + msg), "big") % N


def bip340_sign(sk: int, msg: bytes, k_raw: int):
    """BIP-340-style x-only Schnorr signature with even-y normalization."""
    pk = ec_mul_unreduced(sk, G)
    d = sk if has_even_y(pk) else (N - sk) % N
    pk_even = pk if has_even_y(pk) else aff_neg(pk)
    R = ec_mul_unreduced(k_raw, G)
    k = k_raw if has_even_y(R) else (N - k_raw) % N
    R_even = R if has_even_y(R) else aff_neg(R)
    e = bip340_challenge(R_even, pk_even, msg)
    s = (k + e * d) % N
    return (R_even, s), pk_even


def bip340_verify(pk, msg: bytes, sig) -> bool:
    """BIP-340-style x-only Schnorr verification: s*G == R + e*pk_even with even-y R."""
    R, s = sig
    if not (on_curve(pk) and on_curve(R) and has_even_y(R) and 1 <= s < N):
        return False
    pk_even = pk if has_even_y(pk) else aff_neg(pk)
    e = bip340_challenge(R, pk_even, msg)
    lhs = ec_mul_unreduced(s, G)
    rhs = aff_add(R, ec_mul_unreduced(e, pk_even))
    return lhs == rhs


def naive_rogue_forge(P1, d2: int, msg: bytes, k_raw: int):
    """Attacker does NOT receive d1; sets P2 = d2*G - P1 so P_agg = P1 + P2 = d2*G."""
    P2 = aff_add(ec_mul_unreduced(d2, G), aff_neg(P1))
    P_agg = aff_add(P1, P2)
    sig, _ = bip340_sign(d2, msg, k_raw)
    return P2, P_agg, sig


def musig2_keyagg_coeffs(pks):
    """MuSig2 KeyAgg: L = H_tag('KeyAgg list', ser(P1)||...||ser(Pn)), a_i = H_tag('KeyAgg coefficient', L||ser(Pi)) mod n."""
    L = tagged_hash(b"KeyAgg list", b"".join(ser_point(pk) for pk in pks))
    coeffs = [int.from_bytes(tagged_hash(b"KeyAgg coefficient", L + ser_point(pk)), "big") % N for pk in pks]
    return L, coeffs


def musig2_keyagg(pks):
    L, coeffs = musig2_keyagg_coeffs(pks)
    P_agg = None
    for a_i, pk in zip(coeffs, pks):
        P_agg = aff_add(P_agg, ec_mul_unreduced(a_i, pk))
    return L, coeffs, P_agg


def main() -> None:
    violations = 0
    rng = random.Random(20261225)

    # Certify secp256k1 inline (unreduced [N]G = O and [N-1]G = -G)
    if not on_curve(G):
        violations += 1
    if ec_mul_unreduced(N, G) is not None:
        violations += 1
    if ec_mul_unreduced(N - 1, G) != aff_neg(G):
        violations += 1

    # =========================================================================
    # Part (a): 50 naive-sum Schnorr rogue-key forgeries (without knowing d1)
    # =========================================================================
    n_naive = 50
    naive_forgeries_accepted = 0
    for idx in range(n_naive):
        d1 = rng.randrange(1, N)
        P1 = ec_mul_unreduced(d1, G)
        d2 = rng.randrange(1, N)
        k_raw = rng.randrange(1, N)
        msg = f"naive-rogue-forgery-{idx:03d}".encode("ascii")
        # Pass ONLY P1 (never d1)
        P2, P_agg, sig = naive_rogue_forge(P1, d2, msg, k_raw)
        if on_curve(P2) and on_curve(P_agg) and bip340_verify(P_agg, msg, sig):
            naive_forgeries_accepted += 1
        else:
            violations += 1

    # =========================================================================
    # Part (b): 50 honest 2-round MuSig2 3-of-3 aggregate signatures
    # =========================================================================
    n_musig = 50
    musig_partial_checked = 0
    musig_partial_passed = 0
    musig_agg_passed = 0
    musig_tamper_rejected = 0

    for idx in range(n_musig):
        sks = [rng.randrange(1, N) for _ in range(3)]
        pks = [ec_mul_unreduced(sk, G) for sk in sks]
        _, coeffs, P_agg = musig2_keyagg(pks)
        g_acc = 1 if has_even_y(P_agg) else (N - 1)
        P_agg_even = P_agg if has_even_y(P_agg) else aff_neg(P_agg)

        msg = f"musig2-honest-3of3-{idx:03d}".encode("ascii")

        # Round 1: each signer generates 2 nonces (r_{i,1}, r_{i,2}) and publishes (R_{i,1}, R_{i,2})
        nonces = [(rng.randrange(1, N), rng.randrange(1, N)) for _ in range(3)]
        pub_nonces = [(ec_mul_unreduced(r1, G), ec_mul_unreduced(r2, G)) for r1, r2 in nonces]

        R1 = aff_add(aff_add(pub_nonces[0][0], pub_nonces[1][0]), pub_nonces[2][0])
        R2 = aff_add(aff_add(pub_nonces[0][1], pub_nonces[1][1]), pub_nonces[2][1])

        b = int.from_bytes(
            tagged_hash(b"MuSig/noncecoef", ser_point(R1) + ser_point(R2) + x_bytes(P_agg_even) + msg),
            "big",
        ) % N
        R = aff_add(R1, ec_mul_unreduced(b, R2))
        g_r = 1 if has_even_y(R) else (N - 1)
        R_even = R if has_even_y(R) else aff_neg(R)

        e = bip340_challenge(R_even, P_agg_even, msg)

        # Round 2: partial signatures & partial verification
        partial_sigs = []
        for i in range(3):
            r1, r2 = nonces[i]
            s_i = (g_r * (r1 + b * r2) + e * g_acc * coeffs[i] * sks[i]) % N
            partial_sigs.append(s_i)
            musig_partial_checked += 1
            R_i_comb = aff_add(pub_nonces[i][0], ec_mul_unreduced(b, pub_nonces[i][1]))
            R_i_eff = R_i_comb if g_r == 1 else aff_neg(R_i_comb)
            lhs_i = ec_mul_unreduced(s_i, G)
            rhs_i = aff_add(R_i_eff, ec_mul_unreduced((e * g_acc * coeffs[i]) % N, pks[i]))
            if lhs_i == rhs_i:
                musig_partial_passed += 1
            else:
                violations += 1

        s_agg = sum(partial_sigs) % N
        sig = (R_even, s_agg)
        if bip340_verify(P_agg_even, msg, sig):
            musig_agg_passed += 1
        else:
            violations += 1
        if not bip340_verify(P_agg_even, msg + b"-tamper", sig):
            musig_tamper_rejected += 1
        else:
            violations += 1

    # =========================================================================
    # Part (c): 1,000 rogue-key cancellation attempts against MuSig2
    # =========================================================================
    n_rogue_attempts = 1000
    n_live_rogue_verifies = 50
    d1_v = rng.randrange(1, N)
    P1_v = ec_mul_unreduced(d1_v, G)
    # Precompute a small table of multiples of G and P1_v for fast 1,000-attempt generation
    # Advance P2_base incrementally via fast affine additions so all 1,000 distinct rogue P2 keys are live curve points!
    musig_rogue_cancellations = 0
    musig_rogue_live_accepted = 0

    cur_d2 = rng.randrange(1, N)
    cur_d2G = ec_mul_unreduced(cur_d2, G)
    neg_P1_v = aff_neg(P1_v)
    cur_c = N - 1  # start with c = -1 mod n
    cur_cP1 = neg_P1_v

    for idx in range(n_rogue_attempts):
        if idx == 0:
            c_try = N - 1
            cP1 = neg_P1_v
        elif idx == 1:
            # Stale-coefficient guess: use previous (a1, a2) to set c = -a1/a2 mod n
            c_try = (-prev_a1 * pow(prev_a2, -1, N)) % N
            cP1 = ec_mul_unreduced(c_try, P1_v)
        else:
            # Step both d2 and c by 1 to produce 998 distinct live (d2, c) rogue keys P2 = d2*G + c*P1
            cur_d2 = (cur_d2 + 1) % N or 1
            cur_d2G = aff_add(cur_d2G, G)
            cur_c = (cur_c + 7) % N or 1
            # Advance cur_cP1 by 7*P1_v
            c_try = cur_c
            if idx == 2:
                seven_P1 = ec_mul_unreduced(7, P1_v)
                cur_cP1 = ec_mul_unreduced(cur_c, P1_v)
            else:
                cur_cP1 = aff_add(cur_cP1, seven_P1)
            cP1 = cur_cP1

        P2_try = aff_add(cur_d2G, cP1)
        if P2_try is None:
            continue
        _, (a1, a2) = musig2_keyagg_coeffs([P1_v, P2_try])
        prev_a1, prev_a2 = a1, a2
        # Effective P1 coefficient in P_agg = a1*P1 + a2*(d2*G + c*P1) = (a1 + a2*c)*P1 + (a2*d2)*G
        eff_p1_coeff = (a1 + a2 * c_try) % N
        if eff_p1_coeff == 0:
            musig_rogue_cancellations += 1
            violations += 1

        # On the first 50 attempts, also execute full live BIP-340 forgery verification under P_agg
        if idx < n_live_rogue_verifies:
            P_agg_try = aff_add(ec_mul_unreduced(a1, P1_v), ec_mul_unreduced(a2, P2_try))
            d_guess = (a2 * cur_d2) % N
            msg_try = f"musig2-rogue-try-{idx:03d}".encode("ascii")
            sig_try, _ = bip340_sign(d_guess, msg_try, rng.randrange(1, N))
            if bip340_verify(P_agg_try, msg_try, sig_try):
                musig_rogue_live_accepted += 1
                violations += 1

    result = {
        "task_id": "T-8510",
        "naive_trials": n_naive,
        "naive_forgeries_accepted": naive_forgeries_accepted,
        "musig_trials": n_musig,
        "musig_partial_checked": musig_partial_checked,
        "musig_partial_passed": musig_partial_passed,
        "musig_agg_passed": musig_agg_passed,
        "musig_tamper_rejected": musig_tamper_rejected,
        "musig_rogue_attempts": n_rogue_attempts,
        "musig_rogue_cancellations": musig_rogue_cancellations,
        "musig_rogue_live_checked": n_live_rogue_verifies,
        "musig_rogue_live_accepted": musig_rogue_live_accepted,
        "violations": violations,
        "all_passed": violations == 0,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
