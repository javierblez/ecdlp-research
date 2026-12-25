#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8792 (ECDLP.R381.H3):
add-2007-bl general Jacobian addition preservation on exact NIST P-256.

Checks:
  - 200 random pairs with random Z1,Z2 in F_p^*: add-2007-bl result lies on
    P-256 and its affine projection equals affine P1+P2;
  - 50 random 256-bit scalars: Jacobian scalar multiplication using
    dbl-2001-b and add-2007-bl matches independent affine scalar
    multiplication;
  - unreduced [n]G=O and [n-1]G=-G.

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
PAIRS = 200
SCALARS = 50
SEED = 8792


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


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
        lam = (3 * x1 * x1 + A) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_mul_unreduced(k, pt):
    R = None
    Q = pt
    n = k
    while n:
        if n & 1:
            R = aff_add(R, Q)
        Q = aff_add(Q, Q)
        n >>= 1
    return R


def dbl_2001_b(X, Y, Z):
    delta = Z * Z % P
    gamma = Y * Y % P
    beta = X * gamma % P
    alpha = 3 * ((X - delta) % P) * ((X + delta) % P) % P
    X3 = (alpha * alpha - 8 * beta) % P
    Z3 = ((Y + Z) * (Y + Z) - gamma - delta) % P
    Y3 = (alpha * ((4 * beta - X3) % P) - 8 * (gamma * gamma % P)) % P
    return (X3, Y3, Z3)


def add_2007_bl(P1, P2):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    Z1Z1 = Z1 * Z1 % P
    Z2Z2 = Z2 * Z2 % P
    U1 = X1 * Z2Z2 % P
    U2 = X2 * Z1Z1 % P
    S1 = Y1 * Z2 % P * Z2Z2 % P
    S2 = Y2 * Z1 % P * Z1Z1 % P
    H = (U2 - U1) % P
    I = (2 * H) ** 2 % P
    J = H * I % P
    r = 2 * (S2 - S1) % P
    V = U1 * I % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * S1 * J) % P
    Z3 = ((Z1 + Z2) ** 2 - Z1Z1 - Z2Z2) * H % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, P)
    inv2 = inv * inv % P
    inv3 = inv2 * inv % P
    return (X * inv2 % P, Y * inv3 % P)


def jac_scalar_mul(k, pt):
    if k == 0:
        return None
    bits = bin(k)[3:]
    X, Y, Z = pt[0], pt[1], 1
    for bit in bits:
        X, Y, Z = dbl_2001_b(X, Y, Z)
        if bit == "1":
            X, Y, Z = add_2007_bl((X, Y, Z), (pt[0], pt[1], 1))
    return jac_to_aff((X, Y, Z))


def main():
    t0 = time.perf_counter()
    violations = 0
    # No external modules: G on curve and order checks are performed below.
    g_on = on_curve(G)
    nG = jac_scalar_mul(N, G)
    nm1G = jac_scalar_mul(N - 1, G)
    order_ok = nG is None and nm1G == (G[0], (-G[1]) % P)
    if not (g_on and order_ok):
        violations += 1

    rng = random.Random(SEED)
    # Pool of random points for fast pair checks
    pool = []
    while len(pool) < 100:
        k = rng.randrange(1, N)
        pt = aff_mul_unreduced(k, G)
        if pt is not None and on_curve(pt):
            pool.append(pt)

    pair_ok = 0
    pair_on_curve_ok = 0
    attempts = 0
    while pair_ok < PAIRS and attempts < 50000:
        attempts += 1
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        if P1 == P2 or (P1[0] == P2[0] and (P1[1] + P2[1]) % P == 0):
            continue
        Z1 = rng.randrange(1, P)
        Z2 = rng.randrange(1, P)
        J1 = (P1[0] * Z1 % P * Z1 % P,
              P1[1] * Z1 % P * Z1 % P * Z1 % P, Z1)
        J2 = (P2[0] * Z2 % P * Z2 % P,
              P2[1] * Z2 % P * Z2 % P * Z2 % P, Z2)
        R = add_2007_bl(J1, J2)
        R_aff = jac_to_aff(R)
        if R_aff == aff_add(P1, P2):
            pair_ok += 1
        else:
            violations += 1
        if on_curve(R_aff):
            pair_on_curve_ok += 1
        else:
            violations += 1

    scalar_ok = 0
    for i in range(SCALARS):
        k = rng.randrange(1 << 255, N)
        J = jac_scalar_mul(k, G)
        Ares = aff_mul_unreduced(k, G)
        if J == Ares and on_curve(Ares):
            scalar_ok += 1
        else:
            violations += 1

    out = {
        "task": "T-8792",
        "theorem": "ECDLP.R381.H3",
        "curve": "NIST P-256",
        "pair_trials": PAIRS,
        "scalar_trials": SCALARS,
        "g_on_curve_ok": g_on,
        "unreduced_nG_is_O_ok": nG is None,
        "unreduced_nm1G_is_negG_ok": nm1G == (G[0], (-G[1]) % P),
        "add_2007_bl_pairs_ok": pair_ok,
        "add_2007_bl_on_curve_ok": pair_on_curve_ok,
        "jacobian_scalar_matches_affine_ok": scalar_ok,
        "seed": SEED,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and g_on and order_ok
            and pair_ok == PAIRS
            and pair_on_curve_ok == PAIRS
            and scalar_ok == SCALARS
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8792 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
