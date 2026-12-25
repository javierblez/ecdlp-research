#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8746 (R410J0.2 / ECDLP.R410J0.H2).

Verifies S_3 symmetry, Z/3Z CM beta-equivariance f3(b; beta*x1, beta*x2, beta*x3) =
beta * f3(b; x1, x2, x3), trivial phi-orbit vanishing f3(b; x, beta*x, beta^2*x) = 0,
and doubling degeneration x([2]P) = x*(x^3 - 8*b)/(4*(x^3 + b)) => f3(b; x, x, x([2]P)) = 0
across:
  - E_{11}(F_{1009}) (prime order r = 967, beta = 374)
  - E_{10}(F_{2029}) (prime order r = 1951, beta = 975)
  - exact secp256k1 E_7(F_p) (prime order n, standard GLV beta, lambda)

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
SECP_LAMBDA = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


def f3(b, x1, x2, x3, p):
    t1 = ((x1 - x2) * (x1 - x2) % p) * (x3 * x3 % p) % p
    t2 = 2 * ((x1 * x2 % p) * (x1 + x2) % p + 2 * b) % p * x3 % p
    t3 = ((x1 * x1 % p) * (x2 * x2 % p) - 4 * b * (x1 + x2)) % p
    return (t1 - t2 + t3) % p


def on_curve(pt, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def aff_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def aff_dbl(pt, p):
    x, y = pt
    lam = (3 * x * x) * pow((2 * y) % p, -1, p) % p
    x3 = (lam * lam - 2 * x) % p
    y3 = (lam * (x - x3) - y) % p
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


def find_generator_small(p, b):
    for x in range(1, p):
        rhs = (x * x * x + b) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            for y in range(1, (p + 1) // 2):
                if (y * y) % p == rhs:
                    return (x, y)
    raise RuntimeError(f"No point for p={p}, b={b}")


def verify_curve(name, p, b, r, G, beta, seed, n_triples, n_dbls):
    violations = 0
    g_on = on_curve(G, b, p)
    g_ord = (
        unreduced_scalar_mul(r, G, p) is None
        and unreduced_scalar_mul(r - 1, G, p) == aff_neg(G, p)
    )
    beta_ok = ((beta * beta + beta + 1) % p == 0) and (beta % p != 1)
    if not (g_on and g_ord and beta_ok):
        violations += 1

    beta2 = (beta * beta) % p
    rng = random.Random(seed)

    s3_sym_ok = 0
    cm_equiv_ok = 0
    cm_equiv_sq_ok = 0
    orbit_zero_ok = 0
    for _ in range(n_triples):
        x1 = rng.randrange(p)
        x2 = rng.randrange(p)
        x3 = rng.randrange(p)
        base = f3(b, x1, x2, x3, p)
        perms = [
            (x2, x1, x3), (x1, x3, x2), (x3, x2, x1),
            (x2, x3, x1), (x3, x1, x2),
        ]
        if all(f3(b, a1, a2, a3, p) == base for a1, a2, a3 in perms):
            s3_sym_ok += 1
        else:
            violations += 1

        if f3(b, (beta * x1) % p, (beta * x2) % p, (beta * x3) % p, p) == (beta * base) % p:
            cm_equiv_ok += 1
        else:
            violations += 1

        if f3(b, (beta2 * x1) % p, (beta2 * x2) % p, (beta2 * x3) % p, p) == (beta2 * base) % p:
            cm_equiv_sq_ok += 1
        else:
            violations += 1

        if f3(b, x1, (beta * x1) % p, (beta2 * x1) % p, p) == 0:
            orbit_zero_ok += 1
        else:
            violations += 1

    # Doubling degeneration on n_dbls random curve points
    dbl_formula_ok = 0
    dbl_f3_zero_ok = 0
    for _ in range(n_dbls):
        k = rng.randrange(1, r)
        P = unreduced_scalar_mul(k, G, p)
        x, y = P
        P2 = aff_dbl(P, p)
        x2_tan = P2[0]
        x3_val = pow(x, 3, p)
        x2_rat = (x * (x3_val - 8 * b) % p) * pow((4 * (x3_val + b)) % p, -1, p) % p
        if x2_rat == x2_tan:
            dbl_formula_ok += 1
        else:
            violations += 1
        if f3(b, x, x, x2_tan, p) == 0:
            dbl_f3_zero_ok += 1
        else:
            violations += 1

    return {
        f"{name}_g_order_unreduced": g_on and g_ord,
        f"{name}_beta_ok": beta_ok,
        f"{name}_s3_sym_ok": s3_sym_ok,
        f"{name}_cm_equiv_ok": cm_equiv_ok,
        f"{name}_cm_equiv_sq_ok": cm_equiv_sq_ok,
        f"{name}_orbit_zero_ok": orbit_zero_ok,
        f"{name}_dbl_formula_ok": dbl_formula_ok,
        f"{name}_dbl_f3_zero_ok": dbl_f3_zero_ok,
    }, violations


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8746",
        "theorem": "ECDLP.R410J0.H2",
        "triples_per_curve": 250,
        "dbls_per_curve": 100,
    }

    g1009 = find_generator_small(1009, 11)
    g2029 = find_generator_small(2029, 10)
    curves = [
        ("p1009", 1009, 11, 967, g1009, 374, 874601),
        ("p2029", 2029, 10, 1951, g2029, 975, 874602),
        ("secp256k1", SECP_P, 7, SECP_N, SECP_G, SECP_BETA, 874603),
    ]
    for name, p, b, r, G, beta, seed in curves:
        res, v = verify_curve(name, p, b, r, G, beta, seed, 250, 100)
        out.update(res)
        violations += v

    # Also verify phi(G) == [lambda]G on secp256k1
    secp_phiG_eq_lamG = (
        (SECP_LAMBDA * SECP_LAMBDA + SECP_LAMBDA + 1) % SECP_N == 0
        and unreduced_scalar_mul(SECP_LAMBDA, SECP_G, SECP_P)
        == ((SECP_BETA * SECP_GX) % SECP_P, SECP_GY)
    )
    if not secp_phiG_eq_lamG:
        violations += 1

    ok = (
        violations == 0
        and secp_phiG_eq_lamG
        and out["p1009_cm_equiv_ok"] == 250
        and out["p2029_cm_equiv_ok"] == 250
        and out["secp256k1_cm_equiv_ok"] == 250
        and out["p1009_dbl_f3_zero_ok"] == 100
        and out["p2029_dbl_f3_zero_ok"] == 100
        and out["secp256k1_dbl_f3_zero_ok"] == 100
    )
    out.update({
        "secp256k1_phiG_eq_lamG": secp_phiG_eq_lamG,
        "total_triples_verified": 750,
        "total_dbls_verified": 300,
        "violations": violations,
        "ok": ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8746 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
