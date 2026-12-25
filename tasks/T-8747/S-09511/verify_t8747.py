#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8747 (R410J0.3 / ECDLP.R410J0.H3).

Verifies:
  1. Exhaustively across 100% of affine points on E_7(F_p): y^2 = x^3 + 7 for
     p in {1009, 2029, 4099}:
       - f3(7; x, x, x) == -3*x*(x^3 + 28) (mod p)
       - exact biconditional: f3(7; x, x, x) == 0 (mod p)  <=>  [3]P == O
       - f3(7; x, beta*x, beta^2*x) == 0 (mod p)
       - exact group annihilation: P + phi(P) + phi^2(P) == O
  2. On exact secp256k1 (y^2 = x^3 + 7): unreduced [n]G = O and [n-1]G = -G,
     plus 200 random points verifying f3(7; x, x, x) != 0 and [3]P != O (since
     n is prime > 3) and 200/200 P + phi(P) + phi^2(P) == O and
     f3(7; x, beta*x, beta^2*x) == 0 (mod P).

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
"""
import json
import random
import sys
import time

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_G = (SECP_GX, SECP_GY)
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE


def is_prime_small(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def f3(b, x1, x2, x3, p):
    t1 = ((x1 - x2) * (x1 - x2) % p) * (x3 * x3 % p) % p
    t2 = 2 * ((x1 * x2 % p) * (x1 + x2) % p + 2 * b) % p * x3 % p
    t3 = ((x1 * x1 % p) * (x2 * x2 % p) - 4 * b * (x1 + x2)) % p
    return (t1 - t2 + t3) % p


def aff_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def aff_add(A, B, p):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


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


def jac_to_aff(Q, p):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, p)
    inv2 = inv * inv % p
    inv3 = inv2 * inv % p
    return (X * inv2 % p, Y * inv3 % p)


def unreduced_scalar_mul(k, pt, p):
    if k == 0 or pt is None:
        return None
    X, Y, Z = pt[0], pt[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = jac_dbl(X, Y, Z, p)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1], p)
    return jac_to_aff((X, Y, Z), p)


def enumerate_affine_j0(p, b):
    # Precompute square map for O(p) enumeration
    sq_root = {}
    for y in range(1, (p + 1) // 2):
        sq_root[(y * y) % p] = y
    pts = []
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif rhs in sq_root:
            y = sq_root[rhs]
            pts.append((x, y))
            pts.append((x, p - y))
    return pts


def main():
    t0 = time.perf_counter()
    violations = 0
    b = 7
    out = {
        "task": "T-8747",
        "theorem": "ECDLP.R410J0.H3",
        "b": b,
    }

    total_small_pts = 0
    total_small_3tor = 0
    for p in (1009, 2029, 4099):
        p_ok = is_prime_small(p) and (p % 3 == 1)
        beta = next(x for x in range(2, p) if (x * x + x + 1) % p == 0)
        beta2 = (beta * beta) % p
        if not p_ok:
            violations += 1

        pts = enumerate_affine_j0(p, b)
        n_aff = len(pts)
        total_small_pts += n_aff

        diag_formula_ok = 0
        tor3_iff_ok = 0
        tor3_count = 0
        orbit_f3_zero_ok = 0
        orbit_sum_O_ok = 0

        for P in pts:
            x, y = P
            f_diag = f3(b, x, x, x, p)
            neg_psi3 = (-3 * x * (pow(x, 3, p) + 4 * b)) % p
            if f_diag == neg_psi3:
                diag_formula_ok += 1
            else:
                violations += 1

            P2 = aff_add(P, P, p)
            P3 = aff_add(P2, P, p)
            is_3tor = (P3 is None)
            if is_3tor:
                tor3_count += 1
            if (f_diag == 0) == is_3tor:
                tor3_iff_ok += 1
            else:
                violations += 1

            phi1 = ((beta * x) % p, y)
            phi2 = ((beta2 * x) % p, y)
            if f3(b, x, phi1[0], phi2[0], p) == 0:
                orbit_f3_zero_ok += 1
            else:
                violations += 1

            if aff_add(aff_add(P, phi1, p), phi2, p) is None:
                orbit_sum_O_ok += 1
            else:
                violations += 1

        total_small_3tor += tor3_count
        out.update({
            f"p{p}_beta": beta,
            f"p{p}_affine_points": n_aff,
            f"p{p}_order_div3": ((n_aff + 1) % 3 == 0),
            f"p{p}_3torsion_affine_count": tor3_count,
            f"p{p}_diag_formula_ok": diag_formula_ok,
            f"p{p}_tor3_iff_ok": tor3_iff_ok,
            f"p{p}_orbit_f3_zero_ok": orbit_f3_zero_ok,
            f"p{p}_orbit_sum_O_ok": orbit_sum_O_ok,
        })

    # Exact secp256k1 verification
    secp_g_ok = (
        (SECP_GY * SECP_GY - (pow(SECP_GX, 3, SECP_P) + 7)) % SECP_P == 0
        and unreduced_scalar_mul(SECP_N, SECP_G, SECP_P) is None
        and unreduced_scalar_mul(SECP_N - 1, SECP_G, SECP_P) == aff_neg(SECP_G, SECP_P)
    )
    secp_beta_ok = (SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P == 0
    if not (secp_g_ok and secp_beta_ok):
        violations += 1

    secp_beta2 = (SECP_BETA * SECP_BETA) % SECP_P
    rng = random.Random(8747)
    secp_pts = 200
    secp_diag_ok = 0
    secp_tor3_iff_ok = 0
    secp_orbit_f3_ok = 0
    secp_orbit_sum_ok = 0
    for _ in range(secp_pts):
        k = rng.randrange(1, SECP_N)
        P = unreduced_scalar_mul(k, SECP_G, SECP_P)
        x, y = P
        f_diag = f3(7, x, x, x, SECP_P)
        neg_psi3 = (-3 * x * (pow(x, 3, SECP_P) + 28)) % SECP_P
        if f_diag == neg_psi3:
            secp_diag_ok += 1
        else:
            violations += 1
        P3 = aff_add(aff_add(P, P, SECP_P), P, SECP_P)
        if (f_diag == 0) == (P3 is None) and P3 is not None:
            secp_tor3_iff_ok += 1
        else:
            violations += 1
        phi1 = ((SECP_BETA * x) % SECP_P, y)
        phi2 = ((secp_beta2 * x) % SECP_P, y)
        if f3(7, x, phi1[0], phi2[0], SECP_P) == 0:
            secp_orbit_f3_ok += 1
        else:
            violations += 1
        if aff_add(aff_add(P, phi1, SECP_P), phi2, SECP_P) is None:
            secp_orbit_sum_ok += 1
        else:
            violations += 1

    ok = (
        violations == 0
        and secp_g_ok
        and secp_beta_ok
        and secp_diag_ok == secp_pts
        and secp_tor3_iff_ok == secp_pts
        and secp_orbit_f3_ok == secp_pts
        and secp_orbit_sum_ok == secp_pts
        and total_small_pts > 7000
    )
    out.update({
        "total_small_affine_points": total_small_pts,
        "total_small_3torsion_affine": total_small_3tor,
        "secp256k1_g_order_unreduced": secp_g_ok,
        "secp256k1_beta_ok": secp_beta_ok,
        "secp256k1_points_tested": secp_pts,
        "secp256k1_diag_formula_ok": secp_diag_ok,
        "secp256k1_tor3_iff_ok": secp_tor3_iff_ok,
        "secp256k1_orbit_f3_zero_ok": secp_orbit_f3_ok,
        "secp256k1_orbit_sum_O_ok": secp_orbit_sum_ok,
        "violations": violations,
        "ok": ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8747 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
