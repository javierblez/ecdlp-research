#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8745 (R410J0.1 / ECDLP.R410J0.H1).

Verifies Semaev's 3rd summation polynomial f_3(b; x1, x2, x3) on j = 0 curves
E_b : y^2 = x^3 + b across:
  - E_{11}(F_{1009}) (prime order r = 967)
  - E_{10}(F_{2029}) (prime order r = 1951)
  - exact secp256k1 E_7(F_p) (prime order n)

For each curve:
  1. Certifies generator G on curve and unreduced [r]G = O, [r-1]G = -G.
  2. Across 250 random distinct-abscissa pairs (P1, P2) (750 total):
     - Computes chord sum P1 + P2 and P3 = -(P1 + P2) on E_b.
     - Verifies Vieta collinearity relations e1 = m^2, e2 = -2*m*c, e3 = c^2 - b.
     - Verifies f3(b; x1, x2, x3) == 0 (mod p), symmetric form f3Sym == f3,
       all 6 coordinate permutations == 0, and cleared-denominator f3Cleared == 0.
  3. Across 100 random doublings P3 = -[2]P1 per curve (300 total):
     - Verifies f3(b; x1, x1, x3) == 0 (mod p).
  4. Across 100 random non-collinear control triples per curve (300 total):
     - Confirms f3 is non-trivial (non-zero when P1 +- P2 +- P3 != O).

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


def f3_expanded(b, x1, x2, x3, p):
    t1 = ((x1 - x2) * (x1 - x2) % p) * (x3 * x3 % p) % p
    t2 = 2 * ((x1 * x2 % p) * (x1 + x2) % p + 2 * b) % p * x3 % p
    t3 = ((x1 * x1 % p) * (x2 * x2 % p) - 4 * b * (x1 + x2)) % p
    return (t1 - t2 + t3) % p


def f3_sym(b, x1, x2, x3, p):
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
    e3 = (x1 * x2 % p) * x3 % p
    return (e2 * e2 - 4 * e1 * (e3 + b)) % p


def f3_cleared(b, x1, y1, x2, y2, p):
    dx = (x2 - x1) % p
    D3 = (dx * dx) % p
    dy = (y2 - y1) % p
    N3 = (dy * dy - (x1 + x2) * D3) % p
    t1 = (D3 * (N3 * N3 % p)) % p
    t2 = (2 * ((x1 * x2 % p) * (x1 + x2) % p + 2 * b) % p) * (N3 * D3 % p) % p
    t3 = (((x1 * x1 % p) * (x2 * x2 % p) - 4 * b * (x1 + x2)) % p) * (D3 * D3 % p) % p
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


def find_generator_small(p, b):
    for x in range(1, p):
        rhs = (x * x * x + b) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            for y in range(1, (p + 1) // 2):
                if (y * y) % p == rhs:
                    return (x, y)
    raise RuntimeError(f"No point found for p={p}, b={b}")


def verify_curve(name, p, b, r, G, seed, n_pairs, n_dbls, n_ctrl):
    violations = 0
    g_on = on_curve(G, b, p)
    g_ord = (
        unreduced_scalar_mul(r, G, p) is None
        and unreduced_scalar_mul(r - 1, G, p) == aff_neg(G, p)
    )
    if not (g_on and g_ord):
        violations += 1

    rng = random.Random(seed)
    # Build a pool of 60 random curve points so 250 pairs run in <0.2s
    pool = []
    for _ in range(60):
        k = rng.randrange(1, r)
        pool.append(unreduced_scalar_mul(k, G, p))

    pairs_ok = 0
    vieta_ok = 0
    sym_perm_ok = 0
    cleared_ok = 0
    tested = 0
    while tested < n_pairs:
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        if P1[0] == P2[0]:
            continue
        tested += 1
        Psum = aff_add(P1, P2, p)
        P3 = aff_neg(Psum, p)
        x1, y1 = P1
        x2, y2 = P2
        x3, y3 = P3

        # Secant line y = m*x + c through P1, P2, P3
        m = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
        c = (y1 - m * x1) % p
        if (
            (x1 + x2 + x3 - m * m) % p == 0
            and (x1 * x2 + x2 * x3 + x3 * x1 + 2 * m * c) % p == 0
            and (x1 * x2 % p * x3 - (c * c - b)) % p == 0
        ):
            vieta_ok += 1
        else:
            violations += 1

        val = f3_expanded(b, x1, x2, x3, p)
        val_sym = f3_sym(b, x1, x2, x3, p)
        if val == 0 and val_sym == 0:
            pairs_ok += 1
        else:
            violations += 1

        perms = [
            (x1, x2, x3), (x1, x3, x2), (x2, x1, x3),
            (x2, x3, x1), (x3, x1, x2), (x3, x2, x1),
        ]
        if all(f3_expanded(b, a1, a2, a3, p) == 0 for a1, a2, a3 in perms):
            sym_perm_ok += 1
        else:
            violations += 1

        if f3_cleared(b, x1, y1, x2, y2, p) == 0:
            cleared_ok += 1
        else:
            violations += 1

    dbl_ok = 0
    for i in range(n_dbls):
        P1 = pool[i % len(pool)]
        P2 = aff_add(P1, P1, p)
        if (
            f3_expanded(b, P1[0], P1[0], P2[0], p) == 0
            and f3_sym(b, P1[0], P1[0], P2[0], p) == 0
        ):
            dbl_ok += 1
        else:
            violations += 1

    ctrl_nonzero = 0
    ctrl_tested = 0
    while ctrl_tested < n_ctrl:
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        P3 = pool[rng.randrange(len(pool))]
        s_plus = aff_add(P1, P2, p)
        s_minus = aff_add(P1, aff_neg(P2, p), p)
        if s_plus is not None and s_plus[0] == P3[0]:
            continue
        if s_minus is not None and s_minus[0] == P3[0]:
            continue
        ctrl_tested += 1
        if f3_expanded(b, P1[0], P2[0], P3[0], p) != 0:
            ctrl_nonzero += 1
        else:
            violations += 1

    return {
        f"{name}_g_order_unreduced": g_on and g_ord,
        f"{name}_pairs_f3_zero": pairs_ok,
        f"{name}_pairs_vieta_ok": vieta_ok,
        f"{name}_pairs_sym_perm_ok": sym_perm_ok,
        f"{name}_pairs_cleared_ok": cleared_ok,
        f"{name}_dbl_f3_zero": dbl_ok,
        f"{name}_ctrl_nonzero": ctrl_nonzero,
    }, violations


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8745",
        "theorem": "ECDLP.R410J0.H1",
        "pairs_per_curve": 250,
        "dbls_per_curve": 100,
        "ctrl_per_curve": 100,
    }

    g1009 = find_generator_small(1009, 11)
    g2029 = find_generator_small(2029, 10)
    curves = [
        ("p1009", 1009, 11, 967, g1009, 874501),
        ("p2029", 2029, 10, 1951, g2029, 874502),
        ("secp256k1", SECP_P, 7, SECP_N, SECP_G, 874503),
    ]
    for name, p, b, r, G, seed in curves:
        res, v = verify_curve(name, p, b, r, G, seed, 250, 100, 100)
        out.update(res)
        violations += v

    total_pairs = 750
    total_dbls = 300
    total_ctrl = 300
    ok = (
        violations == 0
        and out["p1009_pairs_f3_zero"] == 250
        and out["p2029_pairs_f3_zero"] == 250
        and out["secp256k1_pairs_f3_zero"] == 250
        and out["p1009_ctrl_nonzero"] == 100
        and out["p2029_ctrl_nonzero"] == 100
        and out["secp256k1_ctrl_nonzero"] == 100
    )
    out.update({
        "total_pairs_verified": total_pairs,
        "total_dbls_verified": total_dbls,
        "total_ctrl_nonzero": total_ctrl,
        "violations": violations,
        "ok": ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8745 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
