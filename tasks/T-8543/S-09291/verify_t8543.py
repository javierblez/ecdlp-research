#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8543:
Schnorr adaptor signatures (PreSign, PreVerify, Adapt, Extract) and atomic
secret-scalar extraction on exact secp256k1.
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
DOMAIN_TAG = b"SCHNORR_ADAPTOR_SECP256K1_V1"


def on_curve(pt) -> bool:
    if pt is None:
        return False
    x, y = pt
    return 0 <= x < P and 0 <= y < P and (y * y - (x * x * x + B)) % P == 0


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


def challenge_hash(R_hat, pk, msg: bytes) -> int:
    h = hashlib.sha256(DOMAIN_TAG + ser_point(R_hat) + ser_point(pk) + msg).digest()
    return int.from_bytes(h, "big") % N


def schnorr_verify(pk, msg: bytes, sig) -> bool:
    """Standard Schnorr verification: s * G == R_hat + H(R_hat || pk || m) * pk."""
    R_hat, s = sig
    if not (on_curve(pk) and on_curve(R_hat) and 1 <= s < N):
        return False
    e = challenge_hash(R_hat, pk, msg)
    lhs = ec_mul_unreduced(s, G)
    rhs = aff_add(R_hat, ec_mul_unreduced(e, pk))
    return lhs == rhs


def pre_sign(sk: int, pk, T, msg: bytes, k: int):
    """PreSign: returns pre-signature (R, s_tilde) locked to adaptor point T."""
    R = ec_mul_unreduced(k, G)
    R_hat = aff_add(R, T)
    assert R is not None and R_hat is not None
    e = challenge_hash(R_hat, pk, msg)
    s_tilde = (k + e * sk) % N
    assert s_tilde != 0
    return (R, s_tilde)


def pre_verify(pk, T, msg: bytes, presig) -> bool:
    """PreVerify: checks s_tilde * G == R + H(R + T || pk || m) * pk."""
    R, s_tilde = presig
    if not (on_curve(pk) and on_curve(T) and on_curve(R) and 1 <= s_tilde < N):
        return False
    R_hat = aff_add(R, T)
    if R_hat is None:
        return False
    e = challenge_hash(R_hat, pk, msg)
    lhs = ec_mul_unreduced(s_tilde, G)
    rhs = aff_add(R, ec_mul_unreduced(e, pk))
    return lhs == rhs


def adapt(pk, T, msg: bytes, presig, t: int):
    """Adapt: converts valid pre-signature (R, s_tilde) into standard Schnorr (R+T, s_tilde+t mod n)."""
    assert pre_verify(pk, T, msg, presig)
    R, s_tilde = presig
    R_hat = aff_add(R, T)
    s = (s_tilde + t) % N
    return (R_hat, s)


def extract(presig, sig) -> int:
    """Extract: recovers adaptor secret scalar t = (s - s_tilde) mod n."""
    _, s_tilde = presig
    _, s = sig
    return (s - s_tilde) % N


def main() -> None:
    violations = 0
    rng = random.Random(20261225)

    # Certify secp256k1 inline via unreduced [N]G = O and [N-1]G = -G
    if not on_curve(G):
        violations += 1
    if ec_mul_unreduced(N, G) is not None:
        violations += 1
    if ec_mul_unreduced(N - 1, G) != (GX, (-GY) % P):
        violations += 1
    # Cross-check Jacobian ec_mul vs affine addition on [5]G
    five_aff = aff_add(aff_add(aff_add(aff_add(G, G), G), G), G)
    if ec_mul_unreduced(5, G) != five_aff:
        violations += 1

    n_trials = 100
    preverify_honest_passed = 0
    preverify_tamper_checked = 0
    preverify_tamper_rejected = 0
    raw_presig_as_R_accepted = 0
    raw_presig_as_Rhat_accepted = 0
    adapt_verify_passed = 0
    extract_exact_passed = 0
    extract_point_passed = 0

    for idx in range(n_trials):
        sk = rng.randrange(1, N)
        pk = ec_mul_unreduced(sk, G)
        t = rng.randrange(1, N)
        T = ec_mul_unreduced(t, G)
        k = rng.randrange(1, N)
        while aff_add(ec_mul_unreduced(k, G), T) is None:
            k = rng.randrange(1, N)
        msg = f"ecdlp-t8543-trial-{idx:03d}".encode("ascii")

        presig = pre_sign(sk, pk, T, msg, k)
        R, s_tilde = presig
        R_hat = aff_add(R, T)

        # (a) Honest PreVerify accepts
        if pre_verify(pk, T, msg, presig):
            preverify_honest_passed += 1
        else:
            violations += 1

        # (a') 4 tampered variants must all be rejected by PreVerify
        tampered_cases = [
            (pk, T, msg, (R, (s_tilde + 1) % N or 1)),
            (pk, T, msg + b"-tamper", presig),
            (pk, aff_add(T, G), msg, presig),
            (pk, T, msg, (aff_add(R, G), s_tilde)),
        ]
        for t_pk, t_T, t_msg, t_ps in tampered_cases:
            preverify_tamper_checked += 1
            if not pre_verify(t_pk, t_T, t_msg, t_ps):
                preverify_tamper_rejected += 1
            else:
                violations += 1

        # (b) Raw pre-signature must fail standard Schnorr verification (0% acceptance)
        if schnorr_verify(pk, msg, (R, s_tilde)):
            raw_presig_as_R_accepted += 1
            violations += 1
        if schnorr_verify(pk, msg, (R_hat, s_tilde)):
            raw_presig_as_Rhat_accepted += 1
            violations += 1

        # (c) Adapt produces valid standard Schnorr signature
        sig = adapt(pk, T, msg, presig, t)
        if schnorr_verify(pk, msg, sig):
            adapt_verify_passed += 1
        else:
            violations += 1

        # (d) Extract recovers exact 256-bit secret t with t_ext * G == T
        t_ext = extract(presig, sig)
        if t_ext == t:
            extract_exact_passed += 1
        else:
            violations += 1
        if ec_mul_unreduced(t_ext, G) == T:
            extract_point_passed += 1
        else:
            violations += 1

    # Bonus: 20 two-party atomic-swap demonstrations locked to a shared adaptor point T
    n_swaps = 20
    swaps_passed = 0
    for idx in range(n_swaps):
        sk_a, sk_b = rng.randrange(1, N), rng.randrange(1, N)
        pk_a, pk_b = ec_mul_unreduced(sk_a, G), ec_mul_unreduced(sk_b, G)
        t_swap = rng.randrange(1, N)
        T_swap = ec_mul_unreduced(t_swap, G)
        k_a, k_b = rng.randrange(1, N), rng.randrange(1, N)
        m_a = f"swap-A-{idx}".encode("ascii")
        m_b = f"swap-B-{idx}".encode("ascii")
        ps_a = pre_sign(sk_a, pk_a, T_swap, m_a, k_a)
        ps_b = pre_sign(sk_b, pk_b, T_swap, m_b, k_b)
        # Bob adapts ps_b using t_swap and publishes sig_b
        sig_b = adapt(pk_b, T_swap, m_b, ps_b, t_swap)
        # Alice extracts t_swap from (ps_b, sig_b) and adapts ps_a
        t_alice = extract(ps_b, sig_b)
        sig_a = adapt(pk_a, T_swap, m_a, ps_a, t_alice)
        if (
            t_alice == t_swap
            and schnorr_verify(pk_b, m_b, sig_b)
            and schnorr_verify(pk_a, m_a, sig_a)
        ):
            swaps_passed += 1
        else:
            violations += 1

    result = {
        "task_id": "T-8543",
        "trials": n_trials,
        "preverify_honest_passed": preverify_honest_passed,
        "preverify_tamper_checked": preverify_tamper_checked,
        "preverify_tamper_rejected": preverify_tamper_rejected,
        "raw_presig_as_R_accepted": raw_presig_as_R_accepted,
        "raw_presig_as_Rhat_accepted": raw_presig_as_Rhat_accepted,
        "adapt_verify_passed": adapt_verify_passed,
        "extract_exact_passed": extract_exact_passed,
        "extract_point_passed": extract_point_passed,
        "atomic_swaps_tested": n_swaps,
        "atomic_swaps_passed": swaps_passed,
        "violations": violations,
        "all_passed": violations == 0,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
