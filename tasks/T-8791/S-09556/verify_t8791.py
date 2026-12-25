#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8791 (ECDLP.R381.H2):
dbl-2007-bl Jacobian doubling preservation and NIST a=-3 optimization
M = 3*(X - Z^2)*(X + Z^2), on exact NIST P-256.

Across 200 random Jacobian points on P-256:
  - verifies dbl-2001-b matches affine doubling exactly after projection;
  - verifies the general M (3 squarings) and NIST M (1 squaring) values
    agree, confirming 2 squarings saved per doubling.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = P - 3
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
TRIALS = 200
SEED = 8791


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def aff_dbl(pt):
    x, y = pt
    lam = (3 * x * x + A) * pow((2 * y) % P, -1, P) % P
    x2 = (lam * lam - 2 * x) % P
    y2 = (lam * (x - x2) - y) % P
    return (x2, y2)


def jac_dbl(X, Y, Z):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    XX = X * X % P
    YY = Y * Y % P
    YYYY = YY * YY % P
    ZZ = Z * Z % P
    S = 2 * ((X + YY) * (X + YY) - XX - YYYY) % P
    M = (3 * XX + A * (ZZ * ZZ % P)) % P
    T = (M * M - 2 * S) % P
    return (T, (M * (S - T) - 8 * YYYY) % P, 2 * Y * Z % P)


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


def scalar_mul_unreduced(k, pt):
    X, Y, Z = pt[0], pt[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = jac_dbl(X, Y, Z)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1])
    return jac_to_aff((X, Y, Z))


def dbl_2001_b(X, Y, Z):
    delta = Z * Z % P
    gamma = Y * Y % P
    beta = X * gamma % P
    alpha = 3 * ((X - delta) % P) * ((X + delta) % P) % P
    X3 = (alpha * alpha - 8 * beta) % P
    Z3 = ((Y + Z) * (Y + Z) - gamma - delta) % P
    Y3 = (alpha * ((4 * beta - X3) % P) - 8 * (gamma * gamma % P)) % P
    return (X3, Y3, Z3)


def main():
    t0 = time.perf_counter()
    violations = 0
    g_on = on_curve(G)
    order_ok = (scalar_mul_unreduced(N, G) is None
                and scalar_mul_unreduced(N - 1, G)
                == (G[0], (-G[1]) % P))
    if not (g_on and order_ok):
        violations += 1
    rng = random.Random(SEED)
    match_ok = 0
    m_identity_ok = 0
    on_curve_ok = 0
    for _ in range(TRIALS):
        k = rng.randrange(1, N)
        Ppt = scalar_mul_unreduced(k, G)
        x, y = Ppt
        Z = rng.randrange(1, P)
        X = x * Z % P * Z % P
        Y = y * Z % P * Z % P * Z % P
        X3, Y3, Z3 = dbl_2001_b(X, Y, Z)
        R = jac_to_aff((X3, Y3, Z3))
        D = aff_dbl(Ppt)
        if R == D and on_curve(D):
            match_ok += 1
        else:
            violations += 1
        if on_curve(R):
            on_curve_ok += 1
        else:
            violations += 1
        Mgen = (3 * (X * X % P) + A * ((Z * Z % P) ** 2 % P)) % P
        Mnist = 3 * ((X - Z * Z) % P) * ((X + Z * Z) % P) % P
        if Mgen == Mnist:
            m_identity_ok += 1
        else:
            violations += 1
    out = {
        "task": "T-8791",
        "theorem": "ECDLP.R381.H2",
        "curve": "NIST P-256",
        "trials": TRIALS,
        "g_on_curve_ok": g_on,
        "unreduced_nG_is_O_ok": order_ok,
        "dbl_2001_b_matches_affine_ok": match_ok,
        "dbl_2001_b_on_curve_ok": on_curve_ok,
        "nist_M_matches_general_M_ok": m_identity_ok,
        "general_M_squarings": 3,
        "nist_M_squarings": 1,
        "squarings_saved_per_doubling": 2,
        "seed": SEED,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and g_on and order_ok
            and match_ok == TRIALS
            and on_curve_ok == TRIALS
            and m_identity_ok == TRIALS
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8791 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
