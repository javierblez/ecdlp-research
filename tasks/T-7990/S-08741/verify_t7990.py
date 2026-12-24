#!/usr/bin/env python3
"""Pure-stdlib end-to-end 3-of-5 Feldman VSS + FROST threshold Schnorr verifier on NIST P-256 (T-7990).

Implements exact NIST P-256 (secp256r1) parameters inline with fast Jacobian arithmetic
(3M+5S dbl, 12M+4S add, 8M+3S mixed-add), 3-of-5 Feldman Verifiable Secret Sharing (VSS),
and two-round FROST threshold Schnorr signing with SHA-256 binding factors rho_i = H(i || m || B):
  1. Verifies Feldman VSS commitments [f(i)]G == C0 + [i]C1 + [i^2]C2 for all 5/5 participants,
     AND verifies 5/5 tampered shares fail Feldman verification.
  2. Signs and verifies across ALL C(5, 3) = 10/10 distinct 3-participant quorums, confirming
     every aggregate signature passes standard single-key Schnorr verification [z]G == R + [c]Y
     against group public key Y = C0 = [d]G (plus individual partial verification on all 30 shares).
  3. Verifies 5/5 cheater-identification detections (one per participant i in {1..5}): corrupting
     z_i' = (z_i + delta) mod r causes aggregate Schnorr verification to fail AND uniquely flags
     exact cheater i via [z_i']G != R_i + [c * lambda_i]Y_i while all honest co-signers pass.

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import itertools
import json

# ---------------------------------------------------------------------------
# NIST P-256 (secp256r1) exact parameters inline
# ---------------------------------------------------------------------------
P = (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1
A = (-3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
JAC_INF = (1, 1, 0)


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def jac_dbl(J):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return JAC_INF
    delta = (Z * Z) % P
    gamma = (Y * Y) % P
    beta = (X * gamma) % P
    alpha = (3 * (X - delta) * (X + delta)) % P
    X3 = (alpha * alpha - 8 * beta) % P
    Z3 = ((Y + Z) * (Y + Z) - gamma - delta) % P
    Y3 = (alpha * (4 * beta - X3) - 8 * gamma * gamma) % P
    return (X3, Y3, Z3)


def jac_madd(J1, pt2):
    if pt2 is None:
        return J1
    X1, Y1, Z1 = J1
    x2, y2 = pt2
    if Z1 == 0:
        return (x2, y2, 1)
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        return jac_dbl(J1) if r == 0 else JAC_INF
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def jac_to_aff(J):
    X, Y, Z = J
    if Z == 0:
        return None
    zinv = pow(Z, -1, P)
    z2 = (zinv * zinv) % P
    z3 = (z2 * zinv) % P
    return ((X * z2) % P, (Y * z3) % P)


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    return jac_to_aff(jac_madd((P1[0], P1[1], 1), P2))


def ec_mul(k, pt):
    k %= R
    if k == 0 or pt is None:
        return None
    acc = JAC_INF
    for bit in bin(k)[2:]:
        if acc[2] != 0:
            acc = jac_dbl(acc)
        if bit == "1":
            acc = jac_madd(acc, pt)
    return jac_to_aff(acc)


def encode_point(pt):
    if pt is None:
        return b"\x00"
    x, y = pt
    return (b"\x02" if (y & 1) == 0 else b"\x03") + x.to_bytes(32, "big")


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return (int.from_bytes(h, "big") % (R - 2)) + 1


# ---------------------------------------------------------------------------
# 3-of-5 Feldman VSS & Two-Round FROST Protocol
# ---------------------------------------------------------------------------
def lagrange_coeff(i, quorum):
    """Lagrange basis coefficient lambda_i(0) for participant i in quorum mod R."""
    num, den = 1, 1
    for j in quorum:
        if j != i:
            num = (num * j) % R
            den = (den * (j - i)) % R
    return (num * pow(den, -1, R)) % R


def feldman_verify_share(i, s_i, commitments):
    """Check [s_i]G == sum_{j=0}^{t-1} [i^j] C_j."""
    lhs = ec_mul(s_i, G)
    rhs = None
    for j, Cj in enumerate(commitments):
        rhs = ec_add(rhs, ec_mul(pow(i, j, R), Cj))
    return lhs == rhs


def frost_binding_factor(i, msg_bytes, commit_list):
    """FROST binding factor rho_i = H_1(i || msg || B) mod R."""
    h = hashlib.sha256()
    h.update(b"FROST-P256-SHA256-RHO:")
    h.update(i.to_bytes(4, "big"))
    h.update(len(msg_bytes).to_bytes(4, "big"))
    h.update(msg_bytes)
    for j, Dj, Ej in commit_list:
        h.update(j.to_bytes(4, "big"))
        h.update(encode_point(Dj))
        h.update(encode_point(Ej))
    val = int.from_bytes(h.digest(), "big") % R
    return val if val != 0 else 1


def schnorr_challenge(R_pt, Y_pt, msg_bytes):
    """Standard single-key Schnorr challenge c = H_2(R || Y || msg) mod R."""
    h = hashlib.sha256()
    h.update(b"FROST-P256-SHA256-CHAL:")
    h.update(encode_point(R_pt))
    h.update(encode_point(Y_pt))
    h.update(msg_bytes)
    val = int.from_bytes(h.digest(), "big") % R
    return val if val != 0 else 1


def schnorr_verify(Y_pt, msg_bytes, R_pt, z):
    """Standard single-key Schnorr verification: [z]G == R + [c]Y."""
    if not (on_curve(Y_pt) and on_curve(R_pt) and R_pt is not None):
        return False
    c = schnorr_challenge(R_pt, Y_pt, msg_bytes)
    return ec_mul(z, G) == ec_add(R_pt, ec_mul(c, Y_pt))


def frost_sign_quorum(quorum, shares, pub_shares, Y, msg_bytes, tag, corrupt_id=None):
    """Execute full two-round FROST signing for a 3-participant quorum.

    Returns (R_agg, z_agg, c, commit_list, rhos, partial_sigs, blame_list).
    """
    # Round 1: each signer generates nonce pair (d_i, e_i) and publishes (D_i, E_i)
    nonces = {}
    commit_list = []
    for i in quorum:
        di = det_scalar(f"T-7990:nonce:{tag}:d:{i}")
        ei = det_scalar(f"T-7990:nonce:{tag}:e:{i}")
        Di = ec_mul(di, G)
        Ei = ec_mul(ei, G)
        nonces[i] = (di, ei, Di, Ei)
        commit_list.append((i, Di, Ei))

    # Compute binding factors rho_i = H(i || m || B) and group commitment R
    rhos = {}
    R_each = {}
    R_agg = None
    for i in quorum:
        rho_i = frost_binding_factor(i, msg_bytes, commit_list)
        rhos[i] = rho_i
        _, _, Di, Ei = nonces[i]
        Ri = ec_add(Di, ec_mul(rho_i, Ei))
        R_each[i] = Ri
        R_agg = ec_add(R_agg, Ri)

    # Challenge c = H(R || Y || m)
    c = schnorr_challenge(R_agg, Y, msg_bytes)

    # Round 2: each signer produces partial signature z_i = d_i + e_i*rho_i + c*lambda_i*s_i
    partials = {}
    z_agg = 0
    for i in quorum:
        di, ei, _, _ = nonces[i]
        lam_i = lagrange_coeff(i, quorum)
        zi = (di + ei * rhos[i] + c * lam_i * shares[i]) % R
        if corrupt_id == i:
            zi = (zi + det_scalar(f"T-7990:corrupt:{tag}:{i}")) % R
        partials[i] = zi
        z_agg = (z_agg + zi) % R

    # Individual partial verification / cheater blame identification:
    # [z_i]G == R_i + [c * lambda_i]Y_i
    blamed = []
    for i in quorum:
        lam_i = lagrange_coeff(i, quorum)
        lhs = ec_mul(partials[i], G)
        rhs = ec_add(R_each[i], ec_mul((c * lam_i) % R, pub_shares[i]))
        if lhs != rhs:
            blamed.append(i)

    return R_agg, z_agg, c, blamed


def main():
    violations = 0
    assert on_curve(G) and ec_mul(R - 1, G) == (G[0], (-G[1]) % P)

    # 1. 3-of-5 Feldman VSS Dealer Setup (degree-2 polynomial f(x) = a0 + a1*x + a2*x^2)
    N = 5
    T = 3
    a0 = det_scalar("T-7990:vss:a0")
    a1 = det_scalar("T-7990:vss:a1")
    a2 = det_scalar("T-7990:vss:a2")
    coeffs = [a0, a1, a2]
    commitments = [ec_mul(cj, G) for cj in coeffs]
    Y = commitments[0]  # Group public key Y = C0 = [a0]G

    shares = {}
    pub_shares = {}
    feldman_valid_checks = 0
    feldman_tamper_rejected = 0

    for i in range(1, N + 1):
        si = (a0 + a1 * i + a2 * i * i) % R
        shares[i] = si
        pub_shares[i] = ec_mul(si, G)
        if feldman_verify_share(i, si, commitments):
            feldman_valid_checks += 1
        else:
            violations += 1

        # Tampered share must fail Feldman verification
        s_bad = (si + det_scalar(f"T-7990:vss:tamper:{i}")) % R
        if not feldman_verify_share(i, s_bad, commitments):
            feldman_tamper_rejected += 1
        else:
            violations += 1

    # 2. Test ALL C(5, 3) = 10 distinct 3-participant quorums
    all_quorums = list(itertools.combinations(range(1, N + 1), T))
    assert len(all_quorums) == 10
    quorum_schnorr_pass = 0
    quorum_partial_pass = 0
    quorum_lagrange_ok = 0
    first_sig_r_hex = ""

    for q_idx, quorum in enumerate(all_quorums):
        # Verify Lagrange recombination recovers exact secret a0
        rec_a0 = sum((lagrange_coeff(i, quorum) * shares[i]) % R for i in quorum) % R
        if rec_a0 == a0:
            quorum_lagrange_ok += 1
        else:
            violations += 1

        msg = f"T-7990-frost-quorum-{quorum}".encode("ascii")
        R_agg, z_agg, _, blamed = frost_sign_quorum(
            quorum, shares, pub_shares, Y, msg, f"q{q_idx}"
        )
        if q_idx == 0:
            first_sig_r_hex = hex(R_agg[0])[:18]

        if len(blamed) == 0:
            quorum_partial_pass += 1
        else:
            violations += 1

        if schnorr_verify(Y, msg, R_agg, z_agg):
            quorum_schnorr_pass += 1
        else:
            violations += 1

    # 3. Verify 5/5 cheater-identification detections (one per participant 1..5)
    cheater_detected_count = 0
    cheater_agg_rejected_count = 0
    cheater_exact_blame_count = 0

    for cheater in range(1, N + 1):
        # Pick a deterministic 3-participant quorum containing `cheater`
        others = [j for j in range(1, N + 1) if j != cheater][:2]
        quorum = tuple(sorted([cheater] + others))
        msg = f"T-7990-frost-cheater-{cheater}".encode("ascii")
        R_agg, z_agg, _, blamed = frost_sign_quorum(
            quorum, shares, pub_shares, Y, msg, f"cheat{cheater}", corrupt_id=cheater
        )
        agg_failed = not schnorr_verify(Y, msg, R_agg, z_agg)
        exact_blame = blamed == [cheater]
        if agg_failed:
            cheater_agg_rejected_count += 1
        else:
            violations += 1
        if exact_blame:
            cheater_exact_blame_count += 1
        else:
            violations += 1
        if agg_failed and exact_blame:
            cheater_detected_count += 1

    out = {
        "task": "T-7990",
        "ok": violations == 0,
        "violations": violations,
        "curve": "NIST-P256",
        "threshold_t": T,
        "participants_n": N,
        "feldman_valid_shares": feldman_valid_checks,
        "feldman_tampered_rejected": feldman_tamper_rejected,
        "total_quorums": len(all_quorums),
        "quorum_lagrange_ok": quorum_lagrange_ok,
        "quorum_partial_all_pass": quorum_partial_pass,
        "quorum_schnorr_pass": quorum_schnorr_pass,
        "cheater_tests": N,
        "cheater_agg_rejected": cheater_agg_rejected_count,
        "cheater_exact_blame_identified": cheater_exact_blame_count,
        "cheater_detections": cheater_detected_count,
        "group_pk_x_prefix_hex": hex(Y[0])[:18],
        "quorum0_sig_r_x_prefix_hex": first_sig_r_hex,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7990 NIST P-256 3-of-5 Feldman VSS + FROST: feldman={feldman_valid_checks}/5 valid "
        f"({feldman_tamper_rejected}/5 tampered rejected), quorums={quorum_schnorr_pass}/10 Schnorr pass, "
        f"cheaters={cheater_detected_count}/5 uniquely identified, violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
