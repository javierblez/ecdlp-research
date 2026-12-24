#!/usr/bin/env python3
"""Pure-stdlib deterministic ECVRF / Chaum-Pedersen DLEQ prover, verifier & batch verifier on NIST P-256 (T-7973).

Implements exact NIST P-256 (secp256r1) inline parameters with fast Jacobian (3M+5S dbl,
8M+3S mixed-add) arithmetic, RFC 9381-style try-and-increment SHA-256 hash-to-curve H(m),
and SHA-256 Fiat-Shamir Chaum-Pedersen DLEQ proofs:
  1. Generates 30 deterministic valid VRF outputs Gamma_i = [d_i]H(m_i) with DLEQ proofs
     (c_i, s_i) and verifies 30/30 pass single verification AND randomized batch verification
     (plus 10/10 single-proof-tampered batches rejected).
  2. Verifies 20/20 false statements (Gamma' = [d']H with d' != d) are rejected by both
     single verification and batch verification.
  3. Verifies 20/20 HVZK simulated transcripts (generated WITHOUT knowing d for arbitrary
     chosen challenge c) pass interactive Chaum-Pedersen verification equations.
  4. Verifies 10/10 2-forking special-soundness witness extractions recover exact d mod r.

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import json

# ---------------------------------------------------------------------------
# NIST P-256 (secp256r1) exact parameters (FIPS 186-4 / RFC 9381 ECVRF-P256-SHA256-TAI)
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


def pt_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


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


def jac_add(J1, J2):
    X1, Y1, Z1 = J1
    X2, Y2, Z2 = J2
    if Z1 == 0:
        return J2
    if Z2 == 0:
        return J1
    Z1Z1 = (Z1 * Z1) % P
    Z2Z2 = (Z2 * Z2) % P
    U1 = (X1 * Z2Z2) % P
    U2 = (X2 * Z1Z1) % P
    S1 = (Y1 * Z2 * Z2Z2) % P
    S2 = (Y2 * Z1 * Z1Z1) % P
    H = (U2 - U1) % P
    r = (S2 - S1) % P
    if H == 0:
        return jac_dbl(J1) if r == 0 else JAC_INF
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (U1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - S1 * HHH) % P
    Z3 = (Z1 * Z2 * H) % P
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


def ec_sub(P1, P2):
    return ec_add(P1, pt_neg(P2))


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


def ec_msm(scalars, points):
    """Multi-scalar multiplication in Jacobian coordinates (one final inversion)."""
    acc = JAC_INF
    for s, pt in zip(scalars, points):
        sm = s % R
        if sm == 0 or pt is None:
            continue
        p_j = JAC_INF
        for bit in bin(sm)[2:]:
            if p_j[2] != 0:
                p_j = jac_dbl(p_j)
            if bit == "1":
                p_j = jac_madd(p_j, pt)
        acc = jac_add(acc, p_j)
    return jac_to_aff(acc)


# ---------------------------------------------------------------------------
# Encoding, RFC 9381-style Try-and-Increment hash-to-curve, and Fiat-Shamir
# ---------------------------------------------------------------------------
def encode_point(pt):
    """SEC1 compressed encoding (33 bytes); 0x00 for point at infinity."""
    if pt is None:
        return b"\x00"
    x, y = pt
    prefix = b"\x02" if (y & 1) == 0 else b"\x03"
    return prefix + x.to_bytes(32, "big")


def hash_to_curve_tai(pk_point, msg_bytes):
    """RFC 9381-style Try-and-Increment hash-to-curve onto NIST P-256 (p == 3 mod 4)."""
    suite = b"\x01"  # ECVRF-P256-SHA256-TAI suite string
    domain = b"\x01"
    pk_enc = encode_point(pk_point)
    for ctr in range(256):
        h = hashlib.sha256(suite + domain + pk_enc + msg_bytes + bytes([ctr]) + b"\x00").digest()
        x = int.from_bytes(h, "big")
        if x >= P:
            continue
        rhs = (pow(x, 3, P) + A * x + B) % P
        # Since P == 3 mod 4, sqrt(rhs) = rhs^((P+1)/4) mod P if quadratic residue
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P == rhs:
            # Canonical even y (matching SEC1 0x02 decompression)
            if (y & 1) == 1:
                y = (-y) % P
            return (x, y)
    raise RuntimeError("TAI failed within 256 counters")


def fiat_shamir_challenge(G_pt, H_pt, Y_pt, Gamma_pt, U_pt, V_pt):
    """SHA-256 Fiat-Shamir challenge c = H_FS(G, H, Y, Gamma, U, V) mod r (nonzero)."""
    suite = b"\x01"
    domain = b"\x02"
    payload = (
        suite
        + domain
        + encode_point(G_pt)
        + encode_point(H_pt)
        + encode_point(Y_pt)
        + encode_point(Gamma_pt)
        + encode_point(U_pt)
        + encode_point(V_pt)
        + b"\x00"
    )
    digest = hashlib.sha256(payload).digest()
    c = int.from_bytes(digest, "big") % R
    return c if c != 0 else 1


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return (int.from_bytes(h, "big") % (R - 2)) + 1


# ---------------------------------------------------------------------------
# ECVRF / Chaum-Pedersen DLEQ Prover, Verifier, Batch Verifier & HVZK Sim
# ---------------------------------------------------------------------------
def ecvrf_prove(d, Y, msg_bytes, nonce_label):
    """Produce ECVRF output Gamma = [d]H(m) and Chaum-Pedersen DLEQ proof (Gamma, c, s, U, V, H)."""
    H = hash_to_curve_tai(Y, msg_bytes)
    Gamma = ec_mul(d, H)
    # RFC 6979-style deterministic nonce derived from secret d and H
    k = det_scalar(f"T-7973:nonce:{nonce_label}:{d}")
    U = ec_mul(k, G)
    V = ec_mul(k, H)
    c = fiat_shamir_challenge(G, H, Y, Gamma, U, V)
    s = (k + c * d) % R
    beta = hashlib.sha256(b"\x01\x03" + encode_point(Gamma) + b"\x00").digest().hex()
    return {
        "Y": Y,
        "H": H,
        "Gamma": Gamma,
        "U": U,
        "V": V,
        "c": c,
        "s": s,
        "beta": beta,
    }


def ecvrf_verify_single(Y, msg_bytes, Gamma, c, s):
    """Single RFC 9381-style ECVRF / Chaum-Pedersen verification from compact (Gamma, c, s)."""
    if not (on_curve(Y) and on_curve(Gamma) and Y is not None and Gamma is not None):
        return False
    if not (0 < c < R and 0 <= s < R):
        return False
    H = hash_to_curve_tai(Y, msg_bytes)
    U = ec_sub(ec_mul(s, G), ec_mul(c, Y))
    V = ec_sub(ec_mul(s, H), ec_mul(c, Gamma))
    c_chk = fiat_shamir_challenge(G, H, Y, Gamma, U, V)
    return c_chk == c


def ecvrf_verify_batch(proofs, batch_seed):
    """Randomized batch verifier for n Chaum-Pedersen DLEQ proofs.

    1. Independently checks every Fiat-Shamir challenge c_i == H_FS(G, H_i, Y_i, Gamma_i, U_i, V_i)
       and curve membership.
    2. Samples deterministic random weights (rho_i, tau_i) in F_r* and checks the single
       combined multi-scalar equation:
         (sum rho_i*s_i)*G + sum (tau_i*s_i)*H_i - sum (rho_i*c_i)*Y_i
           - sum (tau_i*c_i)*Gamma_i - sum rho_i*U_i - sum tau_i*V_i == O.
    """
    for pr in proofs:
        Y, H, Gamma, U, V, c, s = pr["Y"], pr["H"], pr["Gamma"], pr["U"], pr["V"], pr["c"], pr["s"]
        if not (on_curve(Y) and on_curve(H) and on_curve(Gamma) and on_curve(U) and on_curve(V)):
            return False
        if not (0 < c < R and 0 <= s < R):
            return False
        if fiat_shamir_challenge(G, H, Y, Gamma, U, V) != c:
            return False

    # Aggregate into single MSM
    g_coeff = 0
    scalars = []
    points = []
    for idx, pr in enumerate(proofs):
        rho = det_scalar(f"{batch_seed}:rho:{idx}")
        tau = det_scalar(f"{batch_seed}:tau:{idx}")
        c, s = pr["c"], pr["s"]
        g_coeff = (g_coeff + rho * s) % R
        scalars.extend([
            (tau * s) % R,
            (-rho * c) % R,
            (-tau * c) % R,
            (-rho) % R,
            (-tau) % R,
        ])
        points.extend([pr["H"], pr["Y"], pr["Gamma"], pr["U"], pr["V"]])
    scalars.append(g_coeff)
    points.append(G)
    return ec_msm(scalars, points) is None


def hvzk_simulate(Y, H, Gamma, c_chosen, s_chosen):
    """HVZK simulator: constructs (U, V) passing interactive DLEQ verification WITHOUT knowing d."""
    U = ec_sub(ec_mul(s_chosen, G), ec_mul(c_chosen, Y))
    V = ec_sub(ec_mul(s_chosen, H), ec_mul(c_chosen, Gamma))
    return U, V


def interactive_dleq_verify(Y, H, Gamma, U, V, c, s):
    """Interactive Chaum-Pedersen verification equations: [s]G == U + [c]Y and [s]H == V + [c]Gamma."""
    lhs1 = ec_mul(s, G)
    rhs1 = ec_add(U, ec_mul(c, Y))
    lhs2 = ec_mul(s, H)
    rhs2 = ec_add(V, ec_mul(c, Gamma))
    return lhs1 == rhs1 and lhs2 == rhs2


def main():
    violations = 0

    # 0. Sanity-check NIST P-256 generator and prime order
    assert on_curve(G) and ec_mul(R, G) is None and ec_mul(R - 1, G) == pt_neg(G)

    # 1. 30 deterministic valid VRF outputs & DLEQ proofs (single + randomized batch verify)
    NUM_VALID = 30
    valid_proofs = []
    single_valid_pass = 0
    for i in range(NUM_VALID):
        d = det_scalar(f"T-7973:sk:{i}")
        Y = ec_mul(d, G)
        msg = f"ecvrf-p256-message-{i}".encode("ascii")
        pr = ecvrf_prove(d, Y, msg, f"valid:{i}")
        if ecvrf_verify_single(Y, msg, pr["Gamma"], pr["c"], pr["s"]):
            single_valid_pass += 1
        else:
            violations += 1
        valid_proofs.append(pr)

    batch_valid_pass = ecvrf_verify_batch(valid_proofs, "T-7973:batch:valid")
    if not batch_valid_pass:
        violations += 1

    # Confirm tampering any single proof in the 30-proof batch causes batch rejection (10/10)
    batch_tamper_rejected = 0
    for idx in range(10):
        tampered = [dict(p) for p in valid_proofs]
        tampered[idx]["s"] = (tampered[idx]["s"] + 1) % R
        if not ecvrf_verify_batch(tampered, f"T-7973:batch:tamper:{idx}"):
            batch_tamper_rejected += 1
        else:
            violations += 1

    # 2. 20/20 false statements Q = [d']H with d' != d rejected by single & batch verification
    NUM_FALSE = 20
    false_single_rejected = 0
    false_batch_rejected = 0
    for i in range(NUM_FALSE):
        d = det_scalar(f"T-7973:false:d:{i}")
        d_prime = (d + det_scalar(f"T-7973:false:delta:{i}")) % R
        assert d_prime != d
        Y = ec_mul(d, G)
        msg = f"ecvrf-false-msg-{i}".encode("ascii")
        H = hash_to_curve_tai(Y, msg)
        Gamma_false = ec_mul(d_prime, H)
        k = det_scalar(f"T-7973:false:k:{i}")
        U = ec_mul(k, G)
        V = ec_mul(k, H)
        c = fiat_shamir_challenge(G, H, Y, Gamma_false, U, V)
        # Alternate cheating strategies: using d (breaks V) vs using d' (breaks U)
        s_cheat = (k + c * (d if i % 2 == 0 else d_prime)) % R

        if not ecvrf_verify_single(Y, msg, Gamma_false, c, s_cheat):
            false_single_rejected += 1
        else:
            violations += 1

        # Also verify batch verifier rejects a batch containing this false statement
        false_pr = {"Y": Y, "H": H, "Gamma": Gamma_false, "U": U, "V": V, "c": c, "s": s_cheat}
        if not ecvrf_verify_batch([valid_proofs[0], false_pr], f"T-7973:false:batch:{i}"):
            false_batch_rejected += 1
        else:
            violations += 1

    # 3. 20/20 HVZK simulations pass interactive verification WITHOUT knowing d
    NUM_HVZK = 20
    hvzk_sim_pass = 0
    for i in range(NUM_HVZK):
        # Construct valid (Y, H, Gamma) then simulate WITHOUT passing d into hvzk_simulate
        d_secret = det_scalar(f"T-7973:hvzk:d:{i}")
        Y = ec_mul(d_secret, G)
        H = hash_to_curve_tai(Y, f"hvzk-msg-{i}".encode("ascii"))
        Gamma = ec_mul(d_secret, H)
        c_arb = det_scalar(f"T-7973:hvzk:c:{i}")
        s_arb = det_scalar(f"T-7973:hvzk:s:{i}")
        U_sim, V_sim = hvzk_simulate(Y, H, Gamma, c_arb, s_arb)
        if interactive_dleq_verify(Y, H, Gamma, U_sim, V_sim, c_arb, s_arb):
            hvzk_sim_pass += 1
        else:
            violations += 1

    # 4. 10/10 2-forking special-soundness witness extractions
    NUM_EXTRACT = 10
    extract_pass = 0
    for i in range(NUM_EXTRACT):
        d = det_scalar(f"T-7973:ext:d:{i}")
        Y = ec_mul(d, G)
        H = hash_to_curve_tai(Y, f"ext-msg-{i}".encode("ascii"))
        Gamma = ec_mul(d, H)
        k = det_scalar(f"T-7973:ext:k:{i}")
        U = ec_mul(k, G)
        V = ec_mul(k, H)
        c1 = det_scalar(f"T-7973:ext:c1:{i}")
        c2 = (c1 + det_scalar(f"T-7973:ext:dc:{i}")) % R
        s1 = (k + c1 * d) % R
        s2 = (k + c2 * d) % R
        assert interactive_dleq_verify(Y, H, Gamma, U, V, c1, s1)
        assert interactive_dleq_verify(Y, H, Gamma, U, V, c2, s2)
        d_rec = ((s1 - s2) * pow((c1 - c2) % R, -1, R)) % R
        if d_rec == d and ec_mul(d_rec, G) == Y and ec_mul(d_rec, H) == Gamma:
            extract_pass += 1
        else:
            violations += 1

    out = {
        "task": "T-7973",
        "ok": violations == 0,
        "violations": violations,
        "curve": "NIST-P256",
        "valid_vrf_count": NUM_VALID,
        "single_valid_pass": single_valid_pass,
        "batch_valid_pass": batch_valid_pass,
        "batch_tamper_rejected": batch_tamper_rejected,
        "false_stmt_count": NUM_FALSE,
        "false_single_rejected": false_single_rejected,
        "false_batch_rejected": false_batch_rejected,
        "hvzk_sim_count": NUM_HVZK,
        "hvzk_sim_pass": hvzk_sim_pass,
        "special_soundness_extractions": extract_pass,
        "vrf0_gamma_x_prefix_hex": hex(valid_proofs[0]["Gamma"][0])[:18],
        "vrf0_beta_prefix_hex": valid_proofs[0]["beta"][:16],
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7973 NIST P-256 ECVRF/DLEQ verifier: {single_valid_pass}/30 single, "
        f"batch={batch_valid_pass}, {false_single_rejected}/20 false rejected, "
        f"{hvzk_sim_pass}/20 HVZK, {extract_pass}/10 extractions, violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
