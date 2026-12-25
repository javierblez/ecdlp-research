#!/usr/bin/env python3
"""
Falsifiable verification for T-8571:
FROST (t, n) = (3, 5) threshold Schnorr signing + Feldman VSS on secp256k1.
Verifies:
  1. Exact secp256k1 parameters and unreduced [r]G = O, [r-1]G = -G.
  2. Feldman VSS share commitments s_i*G == sum_{k=0}^2 i^k * C_k across
     5 deterministic master keys x 5 shares (25/25) + tamper rejection (25/25).
  3. Exact Lagrange secret extraction sum_{i in S} lam_{i,S}*s_i == d mod r
     across all 5 keys x C(5,3)=10 quorums (50/50).
  4. Full 2-round FROST signing (per-signer binding factors rho_i = H(...))
     across all 5 keys x 10 quorums (50 signatures, 150 partial shares):
     - 150/150 partial shares pass coordinator verification;
     - 50/50 aggregate 64-byte signatures pass standard single-key BIP-340
       Schnorr verification under x-only Y = d*G (covering both even-y & odd-y Y);
     - 50/50 message tampers & 50/50 partial-share tampers rejected.
  5. Information-theoretic 2-share secrecy: for all 5 keys x C(5,2)=10 2-share
     coalitions x 5 arbitrary candidate secrets d' in [1, r-1] (250 cases),
     explicitly constructs the unique consistent degree-2 polynomial
     f'(x) = d' + a1'*x + a2'*x^2 mod r matching (s_{i1}, s_{i2}) and f'(0)=d',
     verifies non-zero Vandermonde determinant i1*i2*(i2-i1) mod r != 0,
     verifies Feldman commitment simulatability from (C0, s_{i1}, s_{i2}),
     and signs validly under Y' = d'*G on 10 fake-secret quorums.

Pure Python stdlib only; deterministic seeds; all parameters inline.
"""

import hashlib
import itertools
import json
import random
import sys
import time


# ---------------------------------------------------------------------------
# Exact secp256k1 parameters (inline)
# ---------------------------------------------------------------------------

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic (affine & Jacobian) on secp256k1
# ---------------------------------------------------------------------------

def is_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def pt_neg(pt):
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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def jac_dbl(Q):
    X1, Y1, Z1 = Q
    if Z1 == 0 or Y1 == 0:
        return (0, 1, 0)
    Y1_sq = (Y1 * Y1) % P
    S = (4 * X1 * Y1_sq) % P
    M = (3 * X1 * X1) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y1_sq * Y1_sq) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add(Q1, Q2):
    X1, Y1, Z1 = Q1
    X2, Y2, Z2 = Q2
    if Z1 == 0:
        return Q2
    if Z2 == 0:
        return Q1
    Z1_sq = (Z1 * Z1) % P
    Z2_sq = (Z2 * Z2) % P
    U1 = (X1 * Z2_sq) % P
    U2 = (X2 * Z1_sq) % P
    S1 = (Y1 * Z2 * Z2_sq) % P
    S2 = (Y2 * Z1 * Z1_sq) % P
    if U1 == U2:
        if S1 != S2:
            return (0, 1, 0)
        return jac_dbl(Q1)
    H = (U2 - U1) % P
    R = (S2 - S1) % P
    H_sq = (H * H) % P
    H_cu = (H * H_sq) % P
    U1_H_sq = (U1 * H_sq) % P
    X3 = (R * R - H_cu - 2 * U1_H_sq) % P
    Y3 = (R * (U1_H_sq - X3) - S1 * H_cu) % P
    Z3 = (H * Z1 * Z2) % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    invZ = pow(Z, -1, P)
    invZ2 = (invZ * invZ) % P
    invZ3 = (invZ2 * invZ) % P
    return ((X * invZ2) % P, (Y * invZ3) % P)


def scalar_mul_unreduced(k, pt):
    """Unreduced binary double-and-add (NO k %= N)."""
    if pt is None or k == 0:
        return None
    assert k > 0
    R = (0, 1, 0)
    Q = (pt[0], pt[1], 1)
    while k > 0:
        if k & 1:
            R = jac_add(R, Q)
        Q = jac_dbl(Q)
        k >>= 1
    return jac_to_aff(R)


def scalar_mul(k, pt):
    """Scalar multiplication for signed/modular scalars k in Z/NZ."""
    k_mod = k % N
    if k_mod == 0 or pt is None:
        return None
    return scalar_mul_unreduced(k_mod, pt)


# ---------------------------------------------------------------------------
# BIP-340 standard single-key Schnorr verification & serialization
# ---------------------------------------------------------------------------

def int_to_bytes32(x):
    return x.to_bytes(32, "big")


def bytes32_to_int(b):
    return int.from_bytes(b, "big")


def ser_point_compressed(pt):
    assert pt is not None
    prefix = b"\x02" if (pt[1] % 2 == 0) else b"\x03"
    return prefix + int_to_bytes32(pt[0])


def tagged_hash(tag_str, msg_bytes):
    tag_digest = hashlib.sha256(tag_str.encode("ascii")).digest()
    return hashlib.sha256(tag_digest + tag_digest + msg_bytes).digest()


def lift_x(x_bytes32):
    x = bytes32_to_int(x_bytes32)
    if x >= P:
        return None
    c = (pow(x, 3, P) + B) % P
    # P = 3 mod 4, so sqrt(c) = c^((P+1)//4) mod P
    y = pow(c, (P + 1) // 4, P)
    if (y * y) % P != c:
        return None
    if y % 2 != 0:
        y = P - y
    return (x, y)


def bip340_challenge(rx_bytes32, px_bytes32, msg_bytes):
    return bytes32_to_int(
        tagged_hash("BIP0340/challenge", rx_bytes32 + px_bytes32 + msg_bytes)
    ) % N


def bip340_verify(pubkey_x32, msg_bytes, sig64):
    """Standard single-key BIP-340 Schnorr verification (exact specification)."""
    if len(pubkey_x32) != 32 or len(sig64) != 64:
        return False
    P_pt = lift_x(pubkey_x32)
    if P_pt is None:
        return False
    r_sig = bytes32_to_int(sig64[:32])
    z = bytes32_to_int(sig64[32:])
    if r_sig >= P or z >= N:
        return False
    e = bip340_challenge(sig64[:32], pubkey_x32, msg_bytes)
    R_chk = aff_add(scalar_mul(z, G), scalar_mul((N - e) % N, P_pt))
    if R_chk is None or (R_chk[1] % 2 != 0) or (R_chk[0] != r_sig):
        return False
    return True


# ---------------------------------------------------------------------------
# Feldman VSS (t = 3, n = 5) & Lagrange interpolation mod N
# ---------------------------------------------------------------------------

def eval_poly(coeffs, x):
    """Evaluate c_0 + c_1*x + c_2*x^2 + ... mod N."""
    acc = 0
    xp = 1
    for c in coeffs:
        acc = (acc + c * xp) % N
        xp = (xp * x) % N
    return acc


def lagrange_coeff(i, quorum):
    """Lagrange basis coefficient lambda_{i, S} = prod_{j in S\\{i}} (-j)/(i-j) mod N."""
    num = 1
    den = 1
    for j in quorum:
        if j == i:
            continue
        num = (num * (-j)) % N
        den = (den * (i - j)) % N
    return (num * pow(den, -1, N)) % N


def feldman_keygen(d, rng, t=3, n=5):
    coeffs = [d % N] + [rng.randrange(1, N) for _ in range(t - 1)]
    commitments = [scalar_mul(c, G) for c in coeffs]
    shares = {i: eval_poly(coeffs, i) for i in range(1, n + 1)}
    verif_shares = {i: scalar_mul(shares[i], G) for i in range(1, n + 1)}
    return {
        "d": d % N,
        "coeffs": coeffs,
        "commitments": commitments,
        "Y": commitments[0],
        "shares": shares,
        "verif_shares": verif_shares,
    }


def feldman_verify_share(i, s_i, commitments):
    lhs = scalar_mul(s_i, G)
    rhs = None
    ipow = 1
    for C_k in commitments:
        rhs = aff_add(rhs, scalar_mul(ipow, C_k))
        ipow = (ipow * i) % N
    return lhs == rhs


# ---------------------------------------------------------------------------
# 2-Round FROST Threshold Signing (BIP-340 compatible)
# ---------------------------------------------------------------------------

def frost_encode_commitment_list(commit_list):
    buf = bytearray()
    for i, D_i, E_i in sorted(commit_list, key=lambda item: item[0]):
        buf.extend(i.to_bytes(4, "big"))
        buf.extend(ser_point_compressed(D_i))
        buf.extend(ser_point_compressed(E_i))
    return bytes(buf)


def frost_binding_factor(i, msg_bytes, enc_B):
    h = hashlib.sha256(
        b"FROST-secp256k1-SHA256/rho" + i.to_bytes(4, "big") + msg_bytes + enc_B
    ).digest()
    return bytes32_to_int(h) % N


def frost_sign(keygen, quorum, msg_bytes, rng):
    """Execute full 2-round FROST signing for a 3-of-5 quorum, producing a 64-byte BIP-340 sig."""
    S = tuple(sorted(quorum))
    Y = keygen["Y"]
    sigma_Y = 1 if (Y[1] % 2 == 0) else (N - 1)
    pubkey_x32 = int_to_bytes32(Y[0])

    # Round 1: each signer generates (d_i, e_i) and publishes (D_i, E_i)
    nonces = {}
    commit_list = []
    for i in S:
        d_i = rng.randrange(1, N)
        e_i = rng.randrange(1, N)
        D_i = scalar_mul(d_i, G)
        E_i = scalar_mul(e_i, G)
        nonces[i] = (d_i, e_i, D_i, E_i)
        commit_list.append((i, D_i, E_i))

    enc_B = frost_encode_commitment_list(commit_list)

    # Round 2: compute per-signer binding factors rho_i and group nonce R
    rhos = {}
    R_group = None
    for i, D_i, E_i in commit_list:
        rho_i = frost_binding_factor(i, msg_bytes, enc_B)
        rhos[i] = rho_i
        R_i = aff_add(D_i, scalar_mul(rho_i, E_i))
        R_group = aff_add(R_group, R_i)

    assert R_group is not None
    sigma_R = 1 if (R_group[1] % 2 == 0) else (N - 1)
    rx_bytes32 = int_to_bytes32(R_group[0])
    c = bip340_challenge(rx_bytes32, pubkey_x32, msg_bytes)

    # Compute partial signature shares z_i and verify each share individually
    z_shares = {}
    partial_verif_ok = 0
    for i in S:
        d_i, e_i, D_i, E_i = nonces[i]
        rho_i = rhos[i]
        lam_i = lagrange_coeff(i, S)
        s_i = keygen["shares"][i]
        z_i = (sigma_R * (d_i + e_i * rho_i) + lam_i * (sigma_Y * s_i) * c) % N
        z_shares[i] = z_i

        # Coordinator verifiable partial-share check:
        # [z_i]G == [sigma_R](D_i + [rho_i]E_i) + [lam_i * c * sigma_Y] Y_i
        lhs = scalar_mul(z_i, G)
        R_i = aff_add(D_i, scalar_mul(rho_i, E_i))
        rhs = aff_add(
            scalar_mul(sigma_R, R_i),
            scalar_mul((lam_i * c * sigma_Y) % N, keygen["verif_shares"][i]),
        )
        if lhs == rhs:
            partial_verif_ok += 1

    # Tamper check on first signer's partial share
    i0 = S[0]
    bad_z0 = (z_shares[i0] + 1) % N
    lhs_bad = scalar_mul(bad_z0, G)
    _, _, D0, E0 = nonces[i0]
    R0 = aff_add(D0, scalar_mul(rhos[i0], E0))
    rhs_0 = aff_add(
        scalar_mul(sigma_R, R0),
        scalar_mul((lagrange_coeff(i0, S) * c * sigma_Y) % N, keygen["verif_shares"][i0]),
    )
    partial_tamper_rejected = (lhs_bad != rhs_0)

    # Aggregate signature
    z_agg = sum(z_shares.values()) % N
    sig64 = rx_bytes32 + int_to_bytes32(z_agg)
    return {
        "pubkey_x32": pubkey_x32,
        "sig64": sig64,
        "rhos": rhos,
        "partial_verif_ok": partial_verif_ok,
        "partial_tamper_rejected": partial_tamper_rejected,
    }


# ---------------------------------------------------------------------------
# 2-share secrecy: exact consistent degree-2 polynomial construction
# ---------------------------------------------------------------------------

def extend_two_shares_to_secret(i1, s1, i2, s2, d_target):
    """
    Given any two distinct shares (i1, s1), (i2, s2) and any target secret d' in Z/NZ,
    construct the UNIQUE degree-2 polynomial f'(x) = d' + a1'*x + a2'*x^2 mod N
    satisfying f'(0) = d', f'(i1) = s1, f'(i2) = s2.
    """
    det = (i1 * i2 * (i2 - i1)) % N
    assert det != 0
    inv_det = pow(det, -1, N)
    u1 = (s1 - d_target) % N
    u2 = (s2 - d_target) % N
    a1 = ((i2 * i2 * u1 - i1 * i1 * u2) * inv_det) % N
    a2 = ((i1 * u2 - i2 * u1) * inv_det) % N
    return (d_target % N, a1, a2), det


def simulate_feldman_commitments_from_two_shares(C0, i1, s1, i2, s2):
    """
    Given public key C0 = [d]G and 2 shares (i1, s1), (i2, s2), reconstruct C1, C2
    uniquely in the group without knowing d (proving zero leakage beyond C0).
    """
    det = (i1 * i2 * (i2 - i1)) % N
    inv_det = pow(det, -1, N)
    U1 = aff_add(scalar_mul(s1, G), pt_neg(C0))
    U2 = aff_add(scalar_mul(s2, G), pt_neg(C0))
    C1 = scalar_mul(
        inv_det,
        aff_add(scalar_mul(i2 * i2, U1), pt_neg(scalar_mul(i1 * i1, U2))),
    )
    C2 = scalar_mul(
        inv_det,
        aff_add(scalar_mul(i1, U2), pt_neg(scalar_mul(i2, U1))),
    )
    return C1, C2


def main():
    t0 = time.perf_counter()

    # 1. Exact secp256k1 order check (unreduced [N]G = O and [N-1]G = -G)
    assert is_on_curve(G)
    rG = scalar_mul_unreduced(N, G)
    rm1G = scalar_mul_unreduced(N - 1, G)
    secp_unreduced_order_ok = (rG is None and rm1G == pt_neg(G))

    rng = random.Random(85712026)

    # Generate 5 deterministic master keys, ensuring both even-y and odd-y Y are exercised
    master_keys = []
    even_y_keys = 0
    odd_y_keys = 0
    while len(master_keys) < 5:
        d = rng.randrange(1, N)
        Y = scalar_mul(d, G)
        if len(master_keys) == 4 and even_y_keys == 0 and (Y[1] % 2 != 0):
            continue
        if len(master_keys) == 4 and odd_y_keys == 0 and (Y[1] % 2 == 0):
            continue
        master_keys.append(d)
        if Y[1] % 2 == 0:
            even_y_keys += 1
        else:
            odd_y_keys += 1

    quorums_3 = list(itertools.combinations(range(1, 6), 3))
    coalitions_2 = list(itertools.combinations(range(1, 6), 2))
    assert len(quorums_3) == 10 and len(coalitions_2) == 10

    feldman_ok = 0
    feldman_tamper_rejected = 0
    lagrange_extract_ok = 0
    frost_partial_ok = 0
    frost_partial_tamper_rejected = 0
    frost_bip340_ok = 0
    frost_msg_tamper_rejected = 0
    frost_distinct_rhos_ok = 0

    two_share_poly_ok = 0
    two_share_vandermonde_nonzero = 0
    feldman_sim_ok = 0
    fake_secret_frost_ok = 0

    for key_idx, d in enumerate(master_keys):
        kg = feldman_keygen(d, rng, t=3, n=5)

        # (a) Feldman VSS commitment check on all 5 shares + tamper test
        for i in range(1, 6):
            if feldman_verify_share(i, kg["shares"][i], kg["commitments"]):
                feldman_ok += 1
            if not feldman_verify_share(i, (kg["shares"][i] + 1) % N, kg["commitments"]):
                feldman_tamper_rejected += 1

        # (b) All C(5,3) = 10 quorums: Lagrange secret extraction + full 2-round FROST + BIP-340
        for q_idx, S in enumerate(quorums_3):
            # Lagrange extraction of d from the 3 shares
            d_rec = sum(lagrange_coeff(i, S) * kg["shares"][i] for i in S) % N
            if d_rec == d:
                lagrange_extract_ok += 1

            msg = f"T-8571 FROST key={key_idx} quorum={S} seq={q_idx}".encode("ascii")
            res = frost_sign(kg, S, msg, rng)
            frost_partial_ok += res["partial_verif_ok"]
            if res["partial_tamper_rejected"]:
                frost_partial_tamper_rejected += 1
            if len(set(res["rhos"].values())) == 3:
                frost_distinct_rhos_ok += 1

            if bip340_verify(res["pubkey_x32"], msg, res["sig64"]):
                frost_bip340_ok += 1

            # Tampered message must fail BIP-340 verification
            bad_msg = msg + b"!"
            if not bip340_verify(res["pubkey_x32"], bad_msg, res["sig64"]):
                frost_msg_tamper_rejected += 1

        # (c) 2-share secrecy across all C(5,2) = 10 coalitions
        for c_idx, (i1, i2) in enumerate(coalitions_2):
            s1 = kg["shares"][i1]
            s2 = kg["shares"][i2]

            # Verify Feldman commitment simulatability from (C0, s1, s2)
            C1_sim, C2_sim = simulate_feldman_commitments_from_two_shares(
                kg["commitments"][0], i1, s1, i2, s2
            )
            if C1_sim == kg["commitments"][1] and C2_sim == kg["commitments"][2]:
                feldman_sim_ok += 1

            # 5 arbitrary candidate secrets d' in [1, N-1] (including boundary values 1 and N-1)
            candidate_secrets = [
                1,
                N - 1,
                rng.randrange(2, N - 1),
                rng.randrange(2, N - 1),
                rng.randrange(2, N - 1),
            ]
            for d_idx, d_prime in enumerate(candidate_secrets):
                coeffs_p, det = extend_two_shares_to_secret(i1, s1, i2, s2, d_prime)
                if det != 0:
                    two_share_vandermonde_nonzero += 1
                ok_poly = (
                    eval_poly(coeffs_p, 0) == d_prime
                    and eval_poly(coeffs_p, i1) == s1
                    and eval_poly(coeffs_p, i2) == s2
                )
                # Also verify a 3-share Lagrange extraction on {i1, i2, i3} yields d_prime
                i3 = next(k for k in range(1, 6) if k not in (i1, i2))
                s3_p = eval_poly(coeffs_p, i3)
                S_fake = (i1, i2, i3)
                d_prime_rec = (
                    lagrange_coeff(i1, S_fake) * s1
                    + lagrange_coeff(i2, S_fake) * s2
                    + lagrange_coeff(i3, S_fake) * s3_p
                ) % N
                if ok_poly and d_prime_rec == d_prime:
                    two_share_poly_ok += 1

                # For key_idx == 0 and first random d_prime (d_idx == 2), execute full FROST
                # signing under the fake secret d' using the exact same two shares (s1, s2)!
                if key_idx == 0 and d_idx == 2:
                    fake_shares = {k: eval_poly(coeffs_p, k) for k in range(1, 6)}
                    assert fake_shares[i1] == s1 and fake_shares[i2] == s2
                    fake_kg = {
                        "d": d_prime,
                        "coeffs": list(coeffs_p),
                        "commitments": [scalar_mul(c, G) for c in coeffs_p],
                        "Y": scalar_mul(d_prime, G),
                        "shares": fake_shares,
                        "verif_shares": {k: scalar_mul(fake_shares[k], G) for k in range(1, 6)},
                    }
                    fake_msg = f"T-8571 fake-secret coalition=({i1},{i2})".encode("ascii")
                    fake_res = frost_sign(fake_kg, S_fake, fake_msg, rng)
                    if (
                        fake_res["partial_verif_ok"] == 3
                        and bip340_verify(fake_res["pubkey_x32"], fake_msg, fake_res["sig64"])
                    ):
                        fake_secret_frost_ok += 1

    elapsed = time.perf_counter() - t0

    all_ok = (
        secp_unreduced_order_ok
        and even_y_keys > 0
        and odd_y_keys > 0
        and feldman_ok == 25
        and feldman_tamper_rejected == 25
        and lagrange_extract_ok == 50
        and frost_partial_ok == 150
        and frost_partial_tamper_rejected == 50
        and frost_distinct_rhos_ok == 50
        and frost_bip340_ok == 50
        and frost_msg_tamper_rejected == 50
        and two_share_vandermonde_nonzero == 250
        and two_share_poly_ok == 250
        and feldman_sim_ok == 50
        and fake_secret_frost_ok == 10
    )

    result = {
        "threshold_t": 3,
        "participants_n": 5,
        "master_keys_tested": 5,
        "even_y_keys": even_y_keys,
        "odd_y_keys": odd_y_keys,
        "quorums_per_key": 10,
        "coalitions_2_per_key": 10,
        "secp_unreduced_order_ok": secp_unreduced_order_ok,
        "feldman_commitments_tested": 25,
        "feldman_commitments_passed": feldman_ok,
        "feldman_tamper_rejected": feldman_tamper_rejected,
        "lagrange_extractions_tested": 50,
        "lagrange_extractions_passed": lagrange_extract_ok,
        "frost_partial_shares_tested": 150,
        "frost_partial_shares_passed": frost_partial_ok,
        "frost_partial_tamper_rejected": frost_partial_tamper_rejected,
        "frost_distinct_binding_factors_passed": frost_distinct_rhos_ok,
        "frost_bip340_sigs_tested": 50,
        "frost_bip340_sigs_passed": frost_bip340_ok,
        "frost_msg_tamper_rejected": frost_msg_tamper_rejected,
        "two_share_extensions_tested": 250,
        "two_share_vandermonde_nonzero": two_share_vandermonde_nonzero,
        "two_share_extensions_passed": two_share_poly_ok,
        "feldman_2share_sim_tested": 50,
        "feldman_2share_sim_passed": feldman_sim_ok,
        "fake_secret_frost_sigs_tested": 10,
        "fake_secret_frost_sigs_passed": fake_secret_frost_ok,
        "all_checks_passed": all_ok,
    }

    print(f"Completed T-8571 verification in {elapsed:.2f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
