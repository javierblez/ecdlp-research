#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8725:
Verifiable Oblivious PRF (VOPRF) on exact secp256k1, with
B = [r]H(x), Z = [k]B, N = [r^-1 mod n]Z and Chaum-Pedersen DLEQ proof of
log_G Y = log_B Z (Y = [k]G).

Across 50 deterministic trials (server key k, input x, blinding r != 0):
  (a) exact unblinding N = [k]H(x), and [k]H(x) equals direct evaluation;
  (b) Chaum-Pedersen DLEQ accepted on honest evaluation and rejected when
      the server uses a wrong key k' != k;
  (c) two distinct blinding factors r1 != r2 give distinct curve points
      B1 = [r1]H(x), B2 = [r2]H(x).

Pure Python stdlib (hashlib, json, random, sys, time) with Jacobian-affine
secp256k1 arithmetic.  Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP/security claim.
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
TRIALS = 50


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
    if k == 0 or pt is None:
        return None
    k %= N
    if k == 0:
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


def hash_to_curve(msg):
    ctr = 0
    while True:
        digest = hashlib.sha256(
            b"T8725-H2C-v1|" + msg + b"|" + ctr.to_bytes(4, "big")
        ).digest()
        x = int.from_bytes(digest, "big") % P
        rhs = (pow(x, 3, P) + 7) % P
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P == rhs:
            if y & 1:
                y = P - y
            pt = (x, y)
            if pt is not None and on_curve(pt):
                return pt
        ctr += 1


def hash_scalar(data):
    return int.from_bytes(hashlib.sha256(data).digest(), "big") % N


def dleq_prove(Y, B, Z, k, rng):
    t = rng.randrange(1, N)
    A = scalar_mul(t, G)
    C = scalar_mul(t, B)
    c = hash_scalar(b"T8725-DLEQ-v1|" + ser_point(G) + ser_point(Y) +
                    ser_point(B) + ser_point(Z) + ser_point(A) +
                    ser_point(C))
    s = (t + c * k) % N
    return (A, C, s), c


def dleq_verify(Y, B, Z, proof):
    A, C, s = proof
    if not (on_curve(A) and on_curve(C) and on_curve(Y)
            and on_curve(B) and on_curve(Z)):
        return False
    if A is None or C is None or Y is None or B is None or Z is None:
        return False
    if not (0 <= s < N):
        return False
    c = hash_scalar(b"T8725-DLEQ-v1|" + ser_point(G) + ser_point(Y) +
                    ser_point(B) + ser_point(Z) + ser_point(A) +
                    ser_point(C))
    lhs1 = scalar_mul(s, G)
    rhs1 = aff_add(A, scalar_mul(c, Y))
    lhs2 = scalar_mul(s, B)
    rhs2 = aff_add(C, scalar_mul(c, Z))
    return lhs1 == rhs1 and lhs2 == rhs2


def main():
    t0 = time.perf_counter()
    violations = 0
    g_ok = on_curve(G) and scalar_mul(N, G) is None and scalar_mul(N - 1, G) == aff_neg(G)
    if not g_ok:
        violations += 1
    rng = random.Random(8725)
    unblind_ok = 0
    direct_ok = 0
    honest_dleq_ok = 0
    wrong_key_rejected = 0
    wrong_proof_rejected = 0
    blind_distinct_ok = 0
    blind_on_curve_ok = 0

    for i in range(TRIALS):
        x = f"T8725-input-{i:03d}-{rng.getrandbits(32):08x}".encode("ascii")
        Hx = hash_to_curve(x)
        if not on_curve(Hx):
            violations += 1
        k = rng.randrange(1, N)
        Y = scalar_mul(k, G)
        r = rng.randrange(1, N)
        r_inv = pow(r, -1, N)
        B = scalar_mul(r, Hx)
        Z = scalar_mul(k, B)
        Npt = scalar_mul(r_inv, Z)
        direct = scalar_mul(k, Hx)
        if Npt == direct:
            unblind_ok += 1
        else:
            violations += 1
        if direct is not None and on_curve(direct):
            direct_ok += 1
        else:
            violations += 1
        proof, _ = dleq_prove(Y, B, Z, k, rng)
        if dleq_verify(Y, B, Z, proof):
            honest_dleq_ok += 1
        else:
            violations += 1
        # Wrong key evaluation / proof.
        k2 = rng.randrange(1, N)
        while k2 == k:
            k2 = rng.randrange(1, N)
        Z_wrong = scalar_mul(k2, B)
        proof_wrong, _ = dleq_prove(Y, B, Z_wrong, k2, rng)
        if not dleq_verify(Y, B, Z_wrong, proof_wrong):
            wrong_key_rejected += 1
        else:
            violations += 1
        if not dleq_verify(Y, B, Z_wrong, proof):
            wrong_proof_rejected += 1
        else:
            violations += 1
        # Distinct blinding factors for same x.
        r2 = rng.randrange(1, N)
        while r2 == r:
            r2 = rng.randrange(1, N)
        B1 = scalar_mul(r, Hx)
        B2 = scalar_mul(r2, Hx)
        if B1 != B2 and B1 is not None and B2 is not None:
            blind_distinct_ok += 1
        else:
            violations += 1
        if on_curve(B1) and on_curve(B2):
            blind_on_curve_ok += 1
        else:
            violations += 1

    ok = (
        violations == 0
        and g_ok
        and unblind_ok == TRIALS
        and direct_ok == TRIALS
        and honest_dleq_ok == TRIALS
        and wrong_key_rejected == TRIALS
        and wrong_proof_rejected == TRIALS
        and blind_distinct_ok == TRIALS
        and blind_on_curve_ok == TRIALS
    )
    out = {
        "task": "T-8725",
        "curve": "secp256k1",
        "trials": TRIALS,
        "g_order_ok": g_ok,
        "unblind_equal_kHx_ok": unblind_ok,
        "direct_kHx_on_curve_ok": direct_ok,
        "honest_dleq_accept_ok": honest_dleq_ok,
        "wrong_key_dleq_reject_ok": wrong_key_rejected,
        "wrong_proof_dleq_reject_ok": wrong_proof_rejected,
        "blind_distinct_points_ok": blind_distinct_ok,
        "blind_points_on_curve_ok": blind_on_curve_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8725 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
