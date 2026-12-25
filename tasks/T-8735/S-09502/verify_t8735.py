#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8735 (ECDLP.R409J0.H2):
RCB Algorithm 9 complete a=0 doubling preservation and exact projective
equivalence with RCB Algorithm 7 on (P,P), on exact secp256k1 and
BLS12-381 G1.

For each curve (secp256k1: y^2=x^3+7; BLS12-381 G1: y^2=x^3+4):
  - inline constants p, curve order r, and generator G;
  - certify G on curve and unreduced [r]G = O, [r-1]G = -G;
  - generate 200 deterministic random G1/group points P = [k]G (k in
    [1, r-1]) via independent Jacobian double-and-add, converted to
    projective coordinates;
  - verify Algorithm 9 and Algorithm 7 give projectively equal results
    rcbAlg9(P) ~ rcbAlg7(P,P) and both lie on the curve;
  - check O = (0:1:0), G, and -G explicitly.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_B = 7
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)

BLS_P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
BLS_R = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
BLS_B = 4
BLS_G = (
    0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
    0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1,
)

TRIALS = 200
O_PROJ = (0, 1, 0)


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def on_curve_proj(P, b, p):
    X, Y, Z = P
    if X % p == 0 and Y % p == 0 and Z % p == 0:
        return False
    return (Y * Y % p) * Z % p == (pow(X, 3, p) + b * pow(Z, 3, p)) % p


def proj_eq(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    return (
        (X1 * Y2 - Y1 * X2) % p == 0
        and (X1 * Z2 - Z1 * X2) % p == 0
        and (Y1 * Z2 - Z1 * Y2) % p == 0
    )


def jac_dbl(X, Y, Z, p):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = X * X % p
    B = Y * Y % p
    C = B * B % p
    D = 2 * ((X + B) * (X + B) - A - C) % p
    E = 3 * A % p
    F = E * E % p
    X3 = (F - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = 2 * Y * Z % p
    return (X3, Y3, Z3)


def jac_madd(X, Y, Z, x2, y2, p):
    if Z == 0:
        return (x2, y2, 1)
    Z2 = Z * Z % p
    U2 = x2 * Z2 % p
    S2 = y2 * Z % p * Z2 % p
    H = (U2 - X) % p
    r = 2 * (S2 - Y) % p
    if H == 0:
        if r == 0:
            return jac_dbl(X, Y, Z, p)
        return (0, 1, 0)
    HH = H * H % p
    I = 4 * HH % p
    J = H * I % p
    V = X * I % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * Y * J) % p
    Z3 = ((Z + H) * (Z + H) - Z2 - HH) % p
    return (X3, Y3, Z3)


def jac_scalar_mul_unreduced(k, pt, p):
    if k < 0:
        pt = (pt[0], (-pt[1]) % p)
        k = -k
    if k == 0 or pt is None:
        return None
    X, Y, Z = pt[0], pt[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = jac_dbl(X, Y, Z, p)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1], p)
    return (X, Y, Z)


def jac_to_proj(Q, p):
    X, Y, Z = Q
    if Z == 0:
        return O_PROJ
    Z2 = Z * Z % p
    Z3 = Z2 * Z % p
    Xp = X * Z % p
    return (Xp, Y, Z3)


def rcb_alg7(b, P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % p
    t0 = X1 * X2 % p
    t1 = Y1 * Y2 % p
    t2 = Z1 * Z2 % p
    t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % p
    t4 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % p
    y3_0 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % p
    t0_1 = (3 * t0) % p
    t2_1 = b3 * t2 % p
    z3_0 = (t1 + t2_1) % p
    t1_1 = (t1 - t2_1) % p
    y3_1 = b3 * y3_0 % p
    x3 = (t3 * t1_1 - t4 * y3_1) % p
    y3 = (t1_1 * z3_0 + y3_1 * t0_1) % p
    z3 = (z3_0 * t4 + t0_1 * t3) % p
    return (x3, y3, z3)


def rcb_alg9(b, P, p):
    X, Y, Z = P
    X2 = 2 * X * Y % p * ((Y * Y - 9 * b * Z * Z) % p) % p
    Y2 = (pow(Y, 4, p) + 18 * b * Y * Y % p * Z * Z - 27 * b * b % p * pow(Z, 4, p)) % p
    Z2 = 8 * pow(Y, 3, p) % p * Z % p
    return (X2, Y2, Z2)


def check_curve(name, p, r, b, G, seed, out):
    violations = 0
    p_prime = is_probable_prime(p)
    r_prime = is_probable_prime(r)
    g_on = (G[1] * G[1] - (pow(G[0], 3, p) + b)) % p == 0
    rG = jac_scalar_mul_unreduced(r, G, p)
    rm1G = jac_scalar_mul_unreduced(r - 1, G, p)
    order_ok = rG is not None and rG[2] == 0
    rm1_ok = (
        rm1G is not None
        and rm1G[2] != 0
        and (rm1G[0] - G[0] * rm1G[2] * rm1G[2]) % p == 0
        and (rm1G[1] + G[1] * rm1G[2] * rm1G[2] * rm1G[2]) % p == 0
    )
    if not (p_prime and r_prime and g_on and order_ok and rm1_ok):
        violations += 1

    rng = random.Random(seed)
    points = []
    for _ in range(TRIALS):
        k = rng.randrange(1, r)
        Pj = jac_scalar_mul_unreduced(k, G, p)
        Pp = jac_to_proj(Pj, p)
        points.append(Pp)

    eq_ok = 0
    a9_curve_ok = 0
    a7_curve_ok = 0
    input_curve_ok = 0
    o_eq_ok = False
    for P in points:
        if on_curve_proj(P, b, p):
            input_curve_ok += 1
        P9 = rcb_alg9(b, P, p)
        P7 = rcb_alg7(b, P, P, p)
        if on_curve_proj(P9, b, p):
            a9_curve_ok += 1
        if on_curve_proj(P7, b, p):
            a7_curve_ok += 1
        if proj_eq(P9, P7, p) and not (
            P9[0] % p == 0 and P9[1] % p == 0 and P9[2] % p == 0
        ):
            eq_ok += 1
    P9O = rcb_alg9(b, O_PROJ, p)
    P7O = rcb_alg7(b, O_PROJ, O_PROJ, p)
    o_eq_ok = proj_eq(P9O, P7O, p) and proj_eq(P9O, O_PROJ, p)

    # Explicit edge points G and -G.
    edge_ok = 0
    edge_total = 0
    for Pedge in (
        (G[0], G[1], 1),
        (G[0], (-G[1]) % p, 1),
    ):
        edge_total += 1
        P9e = rcb_alg9(b, Pedge, p)
        P7e = rcb_alg7(b, Pedge, Pedge, p)
        if (on_curve_proj(P9e, b, p) and on_curve_proj(P7e, b, p)
                and proj_eq(P9e, P7e, p)):
            edge_ok += 1

    if not (input_curve_ok == TRIALS and eq_ok == TRIALS
            and a9_curve_ok == TRIALS and a7_curve_ok == TRIALS
            and o_eq_ok and edge_ok == edge_total):
        violations += 1

    out.update({
        f"{name}_p_probable_prime_ok": p_prime,
        f"{name}_r_probable_prime_ok": r_prime,
        f"{name}_g_on_curve_ok": g_on,
        f"{name}_unreduced_rG_is_O_ok": order_ok,
        f"{name}_unreduced_rm1G_is_negG_ok": rm1_ok,
        f"{name}_random_points": TRIALS,
        f"{name}_input_on_curve_ok": input_curve_ok,
        f"{name}_alg9_alg7_projective_eq_ok": eq_ok,
        f"{name}_alg9_on_curve_ok": a9_curve_ok,
        f"{name}_alg7_on_curve_ok": a7_curve_ok,
        f"{name}_infinity_alg9_eq_alg7_ok": o_eq_ok,
        f"{name}_edge_points_ok": edge_ok,
        f"{name}_edge_points_total": edge_total,
    })
    return violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8735",
        "theorem": "ECDLP.R409J0.H2",
        "trials_per_curve": TRIALS,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    violations += check_curve("secp256k1", SECP_P, SECP_R, SECP_B,
                              SECP_G, 873501, out)
    violations += check_curve("bls12381_g1", BLS_P, BLS_R, BLS_B,
                              BLS_G, 873502, out)
    out.update({
        "total_random_points": 2 * TRIALS,
        "total_curves": 2,
        "violations": violations,
        "ok": (
            violations == 0
            and out["secp256k1_alg9_alg7_projective_eq_ok"] == TRIALS
            and out["bls12381_g1_alg9_alg7_projective_eq_ok"] == TRIALS
            and out["secp256k1_unreduced_rG_is_O_ok"]
            and out["bls12381_g1_unreduced_rG_is_O_ok"]
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8735 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
