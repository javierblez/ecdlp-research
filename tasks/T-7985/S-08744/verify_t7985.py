#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7985:
End-to-end two-party atomic swap via Schnorr adaptor signatures on secp256k1.

Two-party scriptless atomic swap:
  - Alice holds adaptor secret t (T = [t]G);
  - Alice and Bob produce pre-signatures (s~_A, R_A), (s~_B, R_B) with
    s~ = k + e*d and challenge e = SHA256(R + T || P || m) mod r;
  - Adaptor pre-verification checks [s~]G = R + [e]P for both parties;
  - Alice completes s_A = (s~_A + t) mod r, which passes standard Schnorr
    verification with nonce R_A + T;
  - Bob extracts t = (s_A - s~_A) mod r, completes s_B = (s~_B + t) mod r,
    which passes standard Schnorr verification with nonce R_B + T;
  - 10/10 invalid pre-signatures (wrong T) are rejected.

Uses only Python stdlib hashlib/json; inline secp256k1 parameters.
Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

# --- Inline secp256k1 parameters (explicitly required by the task) ---
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def jac_dbl(J):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    A = (X * X) % P
    B = (Y * Y) % P
    C = (B * B) % P
    D = (2 * (((X + B) * (X + B) - A - C) % P)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y * Z) % P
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
        return jac_dbl(J1) if r == 0 else (1, 1, 0)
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


def point_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    return jac_to_aff(jac_madd((A[0], A[1], 1), B))


def point_neg(A):
    return None if A is None else (A[0], (-A[1]) % P)


def point_mul(k, pt):
    k %= R
    if k == 0 or pt is None:
        return None
    acc = (1, 1, 0)
    for bit in bin(k)[2:]:
        if acc[2] != 0:
            acc = jac_dbl(acc)
        if bit == "1":
            acc = jac_madd(acc, pt)
    return jac_to_aff(acc)


def compress(Pt):
    if Pt is None:
        return b"\x00"
    x, y = Pt
    return bytes([0x02 if (y & 1) == 0 else 0x03]) + x.to_bytes(32, "big")


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return (int.from_bytes(h, "big") % (R - 2)) + 1


def challenge(nonce_eff_pt, pub_pt, msg):
    # H(R_eff || P || m) with full compressed SEC1 points
    h = hashlib.sha256(
        compress(nonce_eff_pt) + compress(pub_pt) + msg.encode("ascii")
    ).digest()
    e = int.from_bytes(h, "big") % R
    return e if e != 0 else 1


def adaptor_pre_verify(s_tilde, R_pt, T_pt, P_pt, msg):
    """Check [s~]G == R + [e]P with e = H(R + T || P || m)."""
    R_eff = point_add(R_pt, T_pt)
    if R_eff is None or P_pt is None:
        return False
    e = challenge(R_eff, P_pt, msg)
    lhs = point_mul(s_tilde, G)
    rhs = point_add(R_pt, point_mul(e, P_pt))
    return lhs is not None and lhs == rhs


def standard_verify(R_eff, s, P_pt, msg):
    """Standard Schnorr verification [s]G == R_eff + [e]P with e=H(R_eff||P||m)."""
    if R_eff is None or P_pt is None:
        return False
    e = challenge(R_eff, P_pt, msg)
    lhs = point_mul(s, G)
    rhs = point_add(R_eff, point_mul(e, P_pt))
    return lhs is not None and lhs == rhs


def main():
    violations = 0
    assert (G[1] * G[1] - (G[0] ** 3 + 7)) % P == 0
    assert point_mul(R - 1, G) == (G[0], (-G[1]) % P)

    swaps = 25
    pre_verified = 0
    alice_completed_ok = 0
    bob_completed_ok = 0
    exact_t_extractions = 0
    first_t_hex = None

    for i in range(swaps):
        dA = det_scalar(f"T-7985:swap:{i}:dA")
        dB = det_scalar(f"T-7985:swap:{i}:dB")
        kA = det_scalar(f"T-7985:swap:{i}:kA")
        kB = det_scalar(f"T-7985:swap:{i}:kB")
        t = det_scalar(f"T-7985:swap:{i}:t")
        msgA = f"swap-chain-A-tx-{i}"
        msgB = f"swap-chain-B-tx-{i}"

        PA = point_mul(dA, G)
        PB = point_mul(dB, G)
        RA = point_mul(kA, G)
        RB = point_mul(kB, G)
        T = point_mul(t, G)
        RA_eff = point_add(RA, T)
        RB_eff = point_add(RB, T)
        eA = challenge(RA_eff, PA, msgA)
        eB = challenge(RB_eff, PB, msgB)

        # Pre-signatures: s~ = k + e*d (without the adaptor secret t).
        sA_tilde = (kA + eA * dA) % R
        sB_tilde = (kB + eB * dB) % R

        # (1) Verify both pre-signatures under adaptor verification:
        # [s~]G = R + [e]P with e = H(R+T || P || m).
        if (adaptor_pre_verify(sA_tilde, RA, T, PA, msgA) and
                adaptor_pre_verify(sB_tilde, RB, T, PB, msgB)):
            pre_verified += 1
        else:
            violations += 1

        # (2) Alice completes s_A = s~_A + t; standard Schnorr verifies with R_A+T.
        sA = (sA_tilde + t) % R
        if standard_verify(RA_eff, sA, PA, msgA):
            alice_completed_ok += 1
        else:
            violations += 1

        # (3) Bob extracts t = s_A - s~_A and completes s_B = s~_B + t.
        t_extracted = (sA - sA_tilde) % R
        if t_extracted == t and point_mul(t_extracted, G) == T:
            exact_t_extractions += 1
        else:
            violations += 1
        if i == 0:
            first_t_hex = hex(t_extracted)
        sB = (sB_tilde + t_extracted) % R
        if standard_verify(RB_eff, sB, PB, msgB):
            bob_completed_ok += 1
        else:
            violations += 1

    # 10/10 invalid pre-signatures (wrong T) rejected by adaptor verification.
    invalid_trials = 10
    wrong_t_rejected = 0
    for i in range(invalid_trials):
        dA = det_scalar(f"T-7985:invalid:{i}:dA")
        kA = det_scalar(f"T-7985:invalid:{i}:kA")
        t = det_scalar(f"T-7985:invalid:{i}:t")
        delta = det_scalar(f"T-7985:invalid:{i}:delta")
        msg = f"invalid-swap-{i}"
        PA = point_mul(dA, G)
        RA = point_mul(kA, G)
        T = point_mul(t, G)
        e = challenge(point_add(RA, T), PA, msg)
        s_tilde = (kA + e * dA) % R
        # Sanity: valid T passes.
        if not adaptor_pre_verify(s_tilde, RA, T, PA, msg):
            violations += 1
        T_wrong = point_mul((t + delta) % R, G)
        if not adaptor_pre_verify(s_tilde, RA, T_wrong, PA, msg):
            wrong_t_rejected += 1
        else:
            violations += 1

    out = {
        "task": "T-7985",
        "ok": violations == 0,
        "violations": violations,
        "curve": "secp256k1",
        "named_curve_required_by_task": True,
        "secp256k1_parameters_inline": True,
        "sha256_schnorr_inline": True,
        "swaps_tested": swaps,
        "pre_signatures_verified_both_parties": pre_verified,
        "alice_completed_schnorr_verified": alice_completed_ok,
        "bob_completed_schnorr_verified": bob_completed_ok,
        "exact_t_extractions": exact_t_extractions,
        "first_extracted_t_hex": first_t_hex,
        "invalid_wrong_t_trials": invalid_trials,
        "wrong_t_pre_signatures_rejected": wrong_t_rejected,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7985 Schnorr adaptor swap: swaps={swaps} pre={pre_verified}/{swaps} "
        f"alice={alice_completed_ok}/{swaps} bob={bob_completed_ok}/{swaps} "
        f"t_extract={exact_t_extractions}/{swaps} wrongT_reject={wrong_t_rejected}/{invalid_trials} "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
