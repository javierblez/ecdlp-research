#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8736 (ECDLP.R409J0.H3):
CM beta-equivariance of RCB Algorithm 7 on exact secp256k1.

Curve y^2 = x^3 + 7 over p, order n, generator G.  Inline primitive cube
roots beta (mod p) and lambda (mod n) with beta^2+beta+1 = 0,
lambda^2+lambda+1 = 0 satisfy phi(x,y) = (beta*x,y) = [lambda](x,y).

Verifies:
  - p,n probable prime, G on curve, unreduced [n]G=O and [n-1]G=-G;
  - beta^2+beta+1=0, lambda^2+lambda+1=0, beta,lambda != 1;
  - phi(G) = (beta*Gx,Gy) = [lambda]G;
  - across 200 deterministic random pairs (P1,P2) plus exceptional
    pairs containing O, P=Q, P=-P, and P=O:
      * phi(rcbAlg7(P1,P2)) = rcbAlg7(phi(P1),phi(P2)) projectively;
      * both RCB outputs lie on the projective curve;
  - for all 400 random points plus finite exceptional points:
      * phi(P) = [lambda]P projectively.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
BETA = 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee
LAMBDA = 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72
TRIALS = 200
O_PROJ = (0, 1, 0)
SEED = 8736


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


def on_curve_proj(Q):
    X, Y, Z = Q
    if X % P == 0 and Y % P == 0 and Z % P == 0:
        return False
    return (Y * Y % P) * Z % P == (pow(X, 3, P) + B * pow(Z, 3, P)) % P


def proj_eq(Q1, Q2):
    X1, Y1, Z1 = Q1
    X2, Y2, Z2 = Q2
    return (
        (X1 * Y2 - Y1 * X2) % P == 0
        and (X1 * Z2 - Z1 * X2) % P == 0
        and (Y1 * Z2 - Z1 * Y2) % P == 0
    )


def jac_dbl(X, Y, Z):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = X * X % P
    Bv = Y * Y % P
    C = Bv * Bv % P
    D = 2 * ((X + Bv) * (X + Bv) - A - C) % P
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


def jac_scalar_mul_unreduced(k, pt):
    if k < 0:
        pt = (pt[0], (-pt[1]) % P)
        k = -k
    if k == 0 or pt is None:
        return (0, 1, 0)
    X, Y, Z = pt[0], pt[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = jac_dbl(X, Y, Z)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1])
    return (X, Y, Z)


def jac_to_proj(Q):
    X, Y, Z = Q
    if Z == 0:
        return O_PROJ
    Z2 = Z * Z % P
    Z3 = Z2 * Z % P
    return (X * Z % P, Y, Z3)


def proj_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, P)
    return (X * inv % P, Y * inv % P)


def rcb_alg7(Q1, Q2):
    X1, Y1, Z1 = Q1
    X2, Y2, Z2 = Q2
    b3 = (3 * B) % P
    t0 = X1 * X2 % P
    t1 = Y1 * Y2 % P
    t2 = Z1 * Z2 % P
    t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % P
    t4 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % P
    y3_0 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % P
    t0_1 = (3 * t0) % P
    t2_1 = b3 * t2 % P
    z3_0 = (t1 + t2_1) % P
    t1_1 = (t1 - t2_1) % P
    y3_1 = b3 * y3_0 % P
    x3 = (t3 * t1_1 - t4 * y3_1) % P
    y3 = (t1_1 * z3_0 + y3_1 * t0_1) % P
    z3 = (z3_0 * t4 + t0_1 * t3) % P
    return (x3, y3, z3)


def phi_proj(Q):
    X, Y, Z = Q
    return (BETA * X % P, Y, Z)


def main():
    t0 = time.perf_counter()
    violations = 0
    p_prime = is_probable_prime(P)
    n_prime = is_probable_prime(N)
    g_on = (GY * GY - (pow(GX, 3, P) + B)) % P == 0
    nG = jac_scalar_mul_unreduced(N, G)
    nm1G = jac_scalar_mul_unreduced(N - 1, G)
    order_ok = nG[2] == 0
    nm1_ok = (
        nm1G[2] != 0
        and (nm1G[0] - GX * nm1G[2] * nm1G[2]) % P == 0
        and (nm1G[1] + GY * nm1G[2] * nm1G[2] * nm1G[2]) % P == 0
    )
    beta_ok = (
        (BETA * BETA + BETA + 1) % P == 0
        and BETA % P != 1
    )
    lambda_ok = (
        (LAMBDA * LAMBDA + LAMBDA + 1) % N == 0
        and LAMBDA % N != 1
    )
    phiG_proj = (BETA * GX % P, GY, 1)
    lamG_proj = jac_to_proj(jac_scalar_mul_unreduced(LAMBDA, G))
    phiG_ok = proj_eq(phiG_proj, lamG_proj) and on_curve_proj(phiG_proj)
    if not (p_prime and n_prime and g_on and order_ok and nm1_ok
            and beta_ok and lambda_ok and phiG_ok):
        violations += 1

    rng = random.Random(SEED)
    random_points = []
    for _ in range(2 * TRIALS):
        k = rng.randrange(1, N)
        Q = jac_to_proj(jac_scalar_mul_unreduced(k, G))
        random_points.append(Q)

    random_pairs = []
    for i in range(TRIALS):
        random_pairs.append((random_points[2 * i], random_points[2 * i + 1]))

    exceptional_pairs = [
        (O_PROJ, O_PROJ),
        (O_PROJ, (GX, GY, 1)),
        ((GX, GY, 1), O_PROJ),
        ((GX, GY, 1), (GX, GY, 1)),
        ((GX, GY, 1), (GX, (-GY) % P, 1)),
        ((GX, (-GY) % P, 1), (GX, GY, 1)),
    ]
    all_pairs = random_pairs + exceptional_pairs

    equiv_ok = 0
    rcb_on_curve_ok = 0
    phi_rcb_on_curve_ok = 0
    for Q1, Q2 in all_pairs:
        R = rcb_alg7(Q1, Q2)
        S = rcb_alg7(phi_proj(Q1), phi_proj(Q2))
        if on_curve_proj(R):
            rcb_on_curve_ok += 1
        if on_curve_proj(S):
            phi_rcb_on_curve_ok += 1
        if proj_eq(phi_proj(R), S) and not (
            R[0] % P == 0 and R[1] % P == 0 and R[2] % P == 0
        ):
            equiv_ok += 1

    # phi(P) = [lambda]P on all 400 random points plus finite edge points.
    phi_points = list(random_points) + [
        (GX, GY, 1),
        (GX, (-GY) % P, 1),
        jac_to_proj(jac_scalar_mul_unreduced(2, G)),
        jac_to_proj(jac_scalar_mul_unreduced(3, G)),
        O_PROJ,
    ]
    phi_point_ok = 0
    for Q in phi_points:
        if Q == O_PROJ:
            if proj_eq(phi_proj(Q), O_PROJ):
                phi_point_ok += 1
            continue
        aff = proj_to_aff(Q)
        lam_aff = jac_scalar_mul_unreduced(LAMBDA, aff)
        lam_proj = jac_to_proj(lam_aff)
        if proj_eq(phi_proj(Q), lam_proj) and on_curve_proj(Q):
            phi_point_ok += 1

    total_pairs = len(all_pairs)
    total_phi_points = len(phi_points)
    if not (
        equiv_ok == total_pairs
        and rcb_on_curve_ok == total_pairs
        and phi_rcb_on_curve_ok == total_pairs
        and phi_point_ok == total_phi_points
    ):
        violations += 1

    out = {
        "task": "T-8736",
        "theorem": "ECDLP.R409J0.H3",
        "curve": "secp256k1",
        "seed": SEED,
        "random_pairs": TRIALS,
        "exceptional_pairs": len(exceptional_pairs),
        "total_pairs_checked": total_pairs,
        "p_probable_prime_ok": p_prime,
        "n_probable_prime_ok": n_prime,
        "g_on_curve_ok": g_on,
        "unreduced_nG_is_O_ok": order_ok,
        "unreduced_nm1G_is_negG_ok": nm1_ok,
        "beta_hex": hex(BETA),
        "lambda_hex": hex(LAMBDA),
        "beta_quadratic_ok": beta_ok,
        "lambda_quadratic_ok": lambda_ok,
        "phiG_equals_lambdaG_ok": phiG_ok,
        "cm_equivariance_pairs_ok": equiv_ok,
        "rcb_outputs_on_curve_ok": rcb_on_curve_ok,
        "phi_rcb_outputs_on_curve_ok": phi_rcb_on_curve_ok,
        "phi_lambda_points_checked": total_phi_points,
        "phi_equals_lambda_points_ok": phi_point_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and equiv_ok == total_pairs
            and phi_point_ok == total_phi_points
            and total_pairs >= TRIALS
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8736 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
