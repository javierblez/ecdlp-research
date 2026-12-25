#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8726:
Chaum-Pedersen / Okamoto blind Schnorr signatures on exact secp256k1
(y^2 = x^3 + 7).

Protocol:
  Signer key x, P = xG; nonce k, R = kG.
  User blinds R' = R + alpha*G + beta*P (alpha,beta in [1,n-1]).
  Challenge e' = H(R' || P || m) mod n.
  Blinded challenge e = (e' + beta) mod n.
  Signer response s = (k + e*x) mod n.
  Unblinded response s' = (s + alpha) mod n.
  Standard verification: s'*G == R' + e'*P.

Across 100 deterministic trials:
  (a) 100% unblinded signatures accepted by standard Schnorr verification;
  (b) 100% rejection of tampered R', s', message, and wrong-challenge
      response (4 tamper modes per trial);
  (c) full transcript blinding R' != R, e' != e, s' != s on all trials.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import hashlib
import json
import random
import sys
import time

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
TRIALS = 100


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 7)) % P == 0


def aff_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_neg(A):
    if A is None:
        return None
    return (A[0], (-A[1]) % P)


def jac_dbl(X, Y, Z):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = X * X % P
    B = Y * Y % P
    C = B * B % P
    D = 2 * ((X + B) * (X + B) - A - C) % P
    E = 3 * A % P
    F = E * E % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = 2 * Y * Z % P
    return (X3, Y3, Z3)


def jac_madd(X, Y, Z, x2, y2):
    if Z == 0:
        return (x2, y2, 1)
    Z2 = Z * Z % P
    U2 = x2 * Z2 % P
    S2 = y2 * Z % P * Z2 % P
    H = (U2 - X) % P
    r = 2 * (S2 - Y) % P
    if H == 0:
        if r == 0:
            return jac_dbl(X, Y, Z)
        return (0, 1, 0)
    HH = H * H % P
    I = 4 * HH % P
    J = H * I % P
    V = X * I % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * Y * J) % P
    Z3 = ((Z + H) * (Z + H) - Z2 - HH) % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, P)
    inv2 = inv * inv % P
    inv3 = inv2 * inv % P
    return (X * inv2 % P, Y * inv3 % P)


def scalar_mul(k, pt):
    if k < 0:
        return scalar_mul(-k, aff_neg(pt))
    k %= N
    if k == 0 or pt is None:
        return None
    X, Y, Z = pt[0], pt[1], 1
    bits = bin(k)[3:]
    for bit in bits:
        X, Y, Z = jac_dbl(X, Y, Z)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1])
    return jac_to_aff((X, Y, Z))


def ser_point(pt):
    if pt is None:
        return b"\x00" * 64
    return pt[0].to_bytes(32, "big") + pt[1].to_bytes(32, "big")


def challenge(Rp, P_pub, msg):
    data = (b"T8726-BlindSchnorr-v1|" + ser_point(Rp) +
            ser_point(P_pub) + b"|" + msg)
    return int.from_bytes(hashlib.sha256(data).digest(), "big") % N


def schnorr_verify(P_pub, msg, R, s):
    if P_pub is None or R is None:
        return False
    if not (on_curve(P_pub) and on_curve(R)):
        return False
    if not (0 <= s < N):
        return False
    e = challenge(R, P_pub, msg)
    lhs = scalar_mul(s, G)
    rhs = aff_add(R, scalar_mul(e, P_pub))
    return lhs == rhs


def main():
    t0 = time.perf_counter()
    violations = 0
    g_ok = on_curve(G) and scalar_mul(N, G) is None and scalar_mul(N - 1, G) == aff_neg(G)
    if not g_ok:
        violations += 1
    rng = random.Random(8726)
    verified_ok = 0
    tamper_r_reject = 0
    tamper_s_reject = 0
    tamper_msg_reject = 0
    wrong_challenge_reject = 0
    transcript_blind_ok = 0

    for i in range(TRIALS):
        x = rng.randrange(1, N)
        P_pub = scalar_mul(x, G)
        msg = f"T8726-msg-{i:03d}-{rng.getrandbits(32):08x}".encode("ascii")
        k = rng.randrange(1, N)
        R = scalar_mul(k, G)
        alpha = rng.randrange(1, N)
        beta = rng.randrange(1, N)
        # Signer commitment R and blinding R' = R + alpha G + beta P.
        Rp = aff_add(aff_add(R, scalar_mul(alpha, G)),
                     scalar_mul(beta, P_pub))
        ep = challenge(Rp, P_pub, msg)
        e = (ep + beta) % N
        s = (k + e * x) % N
        sp = (s + alpha) % N

        if schnorr_verify(P_pub, msg, Rp, sp):
            verified_ok += 1
        else:
            violations += 1

        # Transcript blinding inequalities.
        if Rp != R and ep != e and sp != s:
            transcript_blind_ok += 1
        else:
            violations += 1

        # 4 tamper modes.
        if not schnorr_verify(P_pub, msg, aff_add(Rp, G), sp):
            tamper_r_reject += 1
        else:
            violations += 1
        if not schnorr_verify(P_pub, msg, Rp, (sp + 1) % N):
            tamper_s_reject += 1
        else:
            violations += 1
        if not schnorr_verify(P_pub, msg + b"-tampered", Rp, sp):
            tamper_msg_reject += 1
        else:
            violations += 1
        # Wrong-challenge signer response: s uses e+1 instead of e.
        s_wrong = (k + ((e + 1) % N) * x) % N
        sp_wrong = (s_wrong + alpha) % N
        if not schnorr_verify(P_pub, msg, Rp, sp_wrong):
            wrong_challenge_reject += 1
        else:
            violations += 1

    ok = (
        violations == 0
        and g_ok
        and verified_ok == TRIALS
        and tamper_r_reject == TRIALS
        and tamper_s_reject == TRIALS
        and tamper_msg_reject == TRIALS
        and wrong_challenge_reject == TRIALS
        and transcript_blind_ok == TRIALS
    )
    out = {
        "task": "T-8726",
        "curve": "secp256k1",
        "trials": TRIALS,
        "g_order_ok": g_ok,
        "standard_verify_accept_ok": verified_ok,
        "tamper_R_reject_ok": tamper_r_reject,
        "tamper_s_reject_ok": tamper_s_reject,
        "tamper_message_reject_ok": tamper_msg_reject,
        "wrong_challenge_response_reject_ok": wrong_challenge_reject,
        "transcript_blinding_ok": transcript_blind_ok,
        "total_tamper_checks": 4 * TRIALS,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8726 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
