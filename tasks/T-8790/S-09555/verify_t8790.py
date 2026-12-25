#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8790 (ECDLP.R381.H1):
Jacobian weighted homogeneity (X,Y,Z)->(lam^2 X,lam^3 Y,lam Z) and
negation (X,-Y,Z) preserve Y^2 = X^3 + a X Z^4 + b Z^6, on NIST P-256
(a=-3) and secp256k1 (a=0).

Across 200 random points per curve and random lam in F_p^*:
  - affine point P=(x,y) represented as (x Z^2, y Z^3, Z) for random Z;
  - applies random lambda-scaling and negation, checks curve equation and
    exact affine-projection equality (original and scaled, negated y);
  - also certifies unreduced [n]G=O on both curves.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P256_A = P256_P - 3
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_A = 0
SECP_B = 7
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
TRIALS = 200
SEED = 8790


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def jac_dbl(X, Y, Z, p, a):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    XX = X * X % p
    YY = Y * Y % p
    YYYY = YY * YY % p
    ZZ = Z * Z % p
    S = 2 * ((X + YY) * (X + YY) - XX - YYYY) % p
    M = (3 * XX + a * (ZZ * ZZ % p)) % p
    T = (M * M - 2 * S) % p
    X3 = T
    Y3 = (M * (S - T) - 8 * YYYY) % p
    Z3 = 2 * Y * Z % p
    return (X3, Y3, Z3)


def jac_madd(X, Y, Z, x2, y2, p, a):
    if Z == 0:
        return (x2, y2, 1)
    Z2 = Z * Z % p
    U2 = x2 * Z2 % p
    S2 = y2 * Z % p * Z2 % p
    H = (U2 - X) % p
    r = 2 * (S2 - Y) % p
    if H == 0:
        if r == 0:
            return jac_dbl(X, Y, Z, p, a)
        return (0, 1, 0)
    HH = H * H % p
    I = 4 * HH % p
    J = H * I % p
    V = X * I % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * Y * J) % p
    Z3 = ((Z + H) * (Z + H) - Z2 - HH) % p
    return (X3, Y3, Z3)


def jac_to_aff(Q, p):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, p)
    inv2 = inv * inv % p
    inv3 = inv2 * inv % p
    return (X * inv2 % p, Y * inv3 % p)


def scalar_mul_unreduced(k, P, p, a):
    if k == 0 or P is None:
        return None
    X, Y, Z = P[0], P[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = jac_dbl(X, Y, Z, p, a)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, P[0], P[1], p, a)
    return jac_to_aff((X, Y, Z), p)


def jac_eq(X, Y, Z, p, a, b):
    return (Y * Y - (pow(X, 3, p) + a * X % p * pow(Z, 4, p)
                     + b * pow(Z, 6, p))) % p == 0


def check_curve(name, p, a, b, G, n, cid, out):
    violations = 0
    g_on = on_curve(G, p, a, b)
    order_ok = (scalar_mul_unreduced(n, G, p, a) is None)
    rng = random.Random(SEED * 100 + cid)
    scale_ok = 0
    neg_ok = 0
    proj_ok = 0
    curve_ok = 0
    for _ in range(TRIALS):
        k = rng.randrange(1, n)
        P = scalar_mul_unreduced(k, G, p, a)
        if P is None or not on_curve(P, p, a, b):
            violations += 1
            continue
        x, y = P
        Z = rng.randrange(1, p)
        X = x * Z % p * Z % p
        Y = y * Z % p * Z % p * Z % p
        if jac_eq(X, Y, Z, p, a, b) and jac_to_aff((X, Y, Z), p) == P:
            proj_ok += 1
        else:
            violations += 1
        lam = rng.randrange(1, p)
        l2 = lam * lam % p
        l3 = l2 * lam % p
        Xs = l2 * X % p
        Ys = l3 * Y % p
        Zs = lam * Z % p
        if (jac_eq(Xs, Ys, Zs, p, a, b)
                and jac_to_aff((Xs, Ys, Zs), p) == P):
            scale_ok += 1
        else:
            violations += 1
        Xn = X
        Yn = (-Y) % p
        Zn = Z
        if (jac_eq(Xn, Yn, Zn, p, a, b)
                and jac_to_aff((Xn, Yn, Zn), p) == (x, (-y) % p)):
            neg_ok += 1
        else:
            violations += 1
        if jac_eq(X, Y, Z, p, a, b):
            curve_ok += 1
    if not (g_on and order_ok and proj_ok == TRIALS
            and scale_ok == TRIALS and neg_ok == TRIALS):
        violations += 1
    out.update({
        f"{name}_p_hex": hex(p),
        f"{name}_a_hex": hex(a),
        f"{name}_g_on_curve_ok": g_on,
        f"{name}_unreduced_nG_is_O_ok": order_ok,
        f"{name}_jacobian_representations_ok": proj_ok,
        f"{name}_scale_affine_invariance_ok": scale_ok,
        f"{name}_negation_affine_match_ok": neg_ok,
        f"{name}_curve_equation_ok": curve_ok,
    })
    return violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8790",
        "theorem": "ECDLP.R381.H1",
        "trials_per_curve": TRIALS,
        "seed": SEED,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    violations += check_curve("p256", P256_P, P256_A, P256_B,
                              P256_G, P256_N, 0, out)
    violations += check_curve("secp256k1", SECP_P, SECP_A, SECP_B,
                              SECP_G, SECP_N, 1, out)
    out.update({
        "total_scale_checks_ok": out["p256_scale_affine_invariance_ok"]
        + out["secp256k1_scale_affine_invariance_ok"],
        "total_negation_checks_ok": out["p256_negation_affine_match_ok"]
        + out["secp256k1_negation_affine_match_ok"],
        "violations": violations,
        "ok": violations == 0,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8790 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
