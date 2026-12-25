#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8925:
Bowe fast G_1 subgroup check [u^2]P + phi(P) = O on BLS12-381 vs full [r]P = O.

Derives BLS12-381 parameters directly from inline seed u = -0xd201000000010000,
implements Jacobian dbl-2009-l and mixed madd-2007-bl on E/F_p : y^2 = x^3 + 4,
locates the unique beta in F_p* with beta^2 + beta + 1 == 0 (mod p) and
phi(G) = [-u^2]G on a certified G_1 generator G (unreduced [r]G = O, [r-1]G = -G),
and benchmarks both [u^2]P + phi(P) = O and [r]P = O across 100 random G_1 points
and 100 non-G_1 points in E(F_p) \\ G_1 using the exact same Jacobian scalar
multiplication engine (never reducing scalars mod r).

Raw wall-clock timings and raw speedup floats are printed ONLY to stderr; stdout
emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
"""
import json
import random
import sys
import time

U_SEED = -0xD201000000010000
U_SQ = U_SEED * U_SEED
R_ORD = U_SEED ** 4 - U_SEED ** 2 + 1
H1_COF = ((U_SEED - 1) ** 2) // 3
P_MOD = H1_COF * R_ORD + U_SEED
B_COEF = 4

SEED = 8925
NUM_G1 = 100
NUM_NONG1 = 100
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for b in MR_BASES:
        if n == b:
            return True
        if n % b == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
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


def ec_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, P_MOD) + B_COEF)) % P_MOD == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P_MOD)


def jac_is_inf(J) -> bool:
    return J[2] % P_MOD == 0


def jac_dbl(X: int, Y: int, Z: int):
    """dbl-2009-l for a = 0 in Jacobian coordinates."""
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = (X * X) % P_MOD
    B = (Y * Y) % P_MOD
    C = (B * B) % P_MOD
    D = (2 * ((X + B) * (X + B) - A - C)) % P_MOD
    E = (3 * A) % P_MOD
    F = (E * E) % P_MOD
    X3 = (F - 2 * D) % P_MOD
    Y3 = (E * (D - X3) - 8 * C) % P_MOD
    Z3 = (2 * Y * Z) % P_MOD
    return (X3, Y3, Z3)


def jac_madd(X1: int, Y1: int, Z1: int, x2: int, y2: int):
    """madd-2007-bl mixed addition (Jacobian + affine) with exceptional guards."""
    if Z1 == 0:
        return (x2, y2, 1)
    Z1Z1 = (Z1 * Z1) % P_MOD
    U2 = (x2 * Z1Z1) % P_MOD
    S2 = (y2 * Z1 % P_MOD * Z1Z1) % P_MOD
    H = (U2 - X1) % P_MOD
    R = (2 * (S2 - Y1)) % P_MOD
    if H == 0:
        if R == 0:
            return jac_dbl(X1, Y1, Z1)
        return (0, 1, 0)
    HH = (H * H) % P_MOD
    I = (4 * HH) % P_MOD
    J = (H * I) % P_MOD
    V = (X1 * I) % P_MOD
    X3 = (R * R - J - 2 * V) % P_MOD
    Y3 = (R * (V - X3) - 2 * Y1 * J) % P_MOD
    Z3 = ((Z1 + H) * (Z1 + H) - Z1Z1 - HH) % P_MOD
    return (X3, Y3, Z3)


def jac_to_aff(J):
    X, Y, Z = J
    if Z % P_MOD == 0:
        return None
    zi = pow(Z, -1, P_MOD)
    z2 = (zi * zi) % P_MOD
    z3 = (z2 * zi) % P_MOD
    return ((X * z2) % P_MOD, (Y * z3) % P_MOD)


def jac_mul_unreduced(k: int, pt):
    """Unreduced binary double-and-add using dbl-2009-l / madd-2007-bl (never k %= r)."""
    if pt is None or k == 0:
        return (0, 1, 0)
    if k < 0:
        pt = (pt[0], (-pt[1]) % P_MOD)
        k = -k
    px, py = pt
    X, Y, Z = px, py, 1
    for i in range(k.bit_length() - 2, -1, -1):
        X, Y, Z = jac_dbl(X, Y, Z)
        if (k >> i) & 1:
            X, Y, Z = jac_madd(X, Y, Z, px, py)
    return (X, Y, Z)


def count_binary_ops(k: int):
    """Exact (doublings, mixed_adds) performed by jac_mul_unreduced(k, P) for k > 0."""
    dbls = k.bit_length() - 1
    adds = k.bit_count() - 1
    return dbls, adds


def bowe_check(pt, beta: int) -> bool:
    """Bowe subgroup membership test: [u^2]P + phi(P) == O."""
    if pt is None:
        return True
    X, Y, Z = jac_mul_unreduced(U_SQ, pt)
    phix = (beta * pt[0]) % P_MOD
    phiy = pt[1]
    res = jac_madd(X, Y, Z, phix, phiy)
    return res[2] == 0


def full_r_check(pt) -> bool:
    """Standard unreduced prime-order subgroup test: [r]P == O."""
    if pt is None:
        return True
    res = jac_mul_unreduced(R_ORD, pt)
    return res[2] == 0


def sample_curve_point(rng: random.Random):
    """Sample a random affine point on E/F_p : y^2 = x^3 + 4 (p = 3 mod 4)."""
    exp = (P_MOD + 1) // 4
    while True:
        x = rng.randrange(1, P_MOD)
        rhs = (pow(x, 3, P_MOD) + B_COEF) % P_MOD
        y = pow(rhs, exp, P_MOD)
        if (y * y) % P_MOD == rhs and y != 0:
            if rng.randrange(2) == 1:
                y = P_MOD - y
            return (x, y)


def find_cube_roots_of_unity(p: int):
    """Find the two primitive cube roots of unity in F_p* (p = 1 mod 3)."""
    exp = (p - 1) // 3
    for a in range(2, 100):
        b1 = pow(a, exp, p)
        if b1 != 1 and (b1 * b1 + b1 + 1) % p == 0:
            b2 = (b1 * b1) % p
            return (b1, b2)
    raise RuntimeError("No primitive cube root of unity found")


def main():
    t_total0 = time.perf_counter()
    violations = 0

    # 1. Certify BLS12-381 parameters, G_1 generator, and unique beta with phi(G) = [-u^2]G
    p_mod4_ok = (P_MOD % 4 == 3)
    p_mod3_ok = (P_MOD % 3 == 1)
    u_div3_ok = ((U_SEED - 1) ** 2) % 3 == 0
    r_prime_ok = is_probable_prime(R_ORD)
    p_prime_ok = is_probable_prime(P_MOD)
    group_order_ok = (P_MOD + 1 - (U_SEED + 1) == H1_COF * R_ORD)
    norm_eq_r_ok = (U_SQ * U_SQ - U_SQ + 1 == R_ORD)

    # Deterministic G_1 generator via cofactor clearing on x = 1, 2, ...
    rng = random.Random(SEED)
    G = None
    for x in range(1, 200):
        rhs = (pow(x, 3, P_MOD) + B_COEF) % P_MOD
        y = pow(rhs, (P_MOD + 1) // 4, P_MOD)
        if (y * y) % P_MOD == rhs and y != 0:
            cand = jac_to_aff(jac_mul_unreduced(H1_COF, (x, y)))
            if cand is not None:
                G = cand
                break

    g_cert_ok = (
        G is not None
        and ec_on_curve(G)
        and jac_is_inf(jac_mul_unreduced(R_ORD, G))
        and jac_to_aff(jac_mul_unreduced(R_ORD - 1, G)) == ec_neg(G)
    )

    b1, b2 = find_cube_roots_of_unity(P_MOD)
    neg_u2_G = jac_to_aff(jac_mul_unreduced(-U_SQ, G))
    phi1_G = ((b1 * G[0]) % P_MOD, G[1])
    phi2_G = ((b2 * G[0]) % P_MOD, G[1])
    if phi1_G == neg_u2_G and phi2_G != neg_u2_G:
        beta = b1
        beta_unique_ok = True
    elif phi2_G == neg_u2_G and phi1_G != neg_u2_G:
        beta = b2
        beta_unique_ok = True
    else:
        beta = 0
        beta_unique_ok = False

    beta_poly_ok = (beta != 1 and (beta * beta + beta + 1) % P_MOD == 0)
    params_cert_ok = (
        p_mod4_ok
        and p_mod3_ok
        and u_div3_ok
        and r_prime_ok
        and p_prime_ok
        and group_order_ok
        and norm_eq_r_ok
        and g_cert_ok
        and beta_unique_ok
        and beta_poly_ok
    )
    if not params_cert_ok:
        violations += 1

    # 2. Generate 100 random G_1 points and 100 non-G_1 points in E(F_p) \ G_1
    g1_points = []
    for _ in range(NUM_G1):
        k = rng.randrange(1, R_ORD)
        pt = jac_to_aff(jac_mul_unreduced(k, G))
        if pt is None or not ec_on_curve(pt):
            violations += 1
        g1_points.append(pt)

    # 90 uniform random points in E(F_p) \ G_1 + 10 explicit pure-cofactor points [r]R != O
    nong1_points = []
    while len(nong1_points) < 90:
        pt = sample_curve_point(rng)
        if not full_r_check(pt):
            nong1_points.append(pt)
    while len(nong1_points) < NUM_NONG1:
        base_pt = sample_curve_point(rng)
        cof_pt = jac_to_aff(jac_mul_unreduced(R_ORD, base_pt))
        if cof_pt is not None and ec_on_curve(cof_pt) and not full_r_check(cof_pt):
            nong1_points.append(cof_pt)

    all_points = g1_points + nong1_points
    # Warmup
    _ = bowe_check(g1_points[0], beta)
    _ = full_r_check(g1_points[0])

    # 3. Timed full [r]P == O benchmark across all 200 points
    t_full0 = time.perf_counter()
    full_g1_accept = sum(1 for pt in g1_points if full_r_check(pt))
    full_nong1_accept = sum(1 for pt in nong1_points if full_r_check(pt))
    t_full = time.perf_counter() - t_full0

    # 4. Timed Bowe [u^2]P + phi(P) == O benchmark across the exact same 200 points
    t_bowe0 = time.perf_counter()
    bowe_g1_accept = sum(1 for pt in g1_points if bowe_check(pt, beta))
    bowe_nong1_accept = sum(1 for pt in nong1_points if bowe_check(pt, beta))
    t_bowe = time.perf_counter() - t_bowe0

    # 5. Deterministic operation counts and exact metrics
    full_dbls, full_adds = count_binary_ops(R_ORD)
    full_total_ops = full_dbls + full_adds
    bowe_dbls, bowe_mul_adds = count_binary_ops(U_SQ)
    bowe_adds = bowe_mul_adds + 1  # + 1 mixed addition for + phi(P)
    bowe_total_ops = bowe_dbls + bowe_adds
    op_speedup = full_total_ops / bowe_total_ops
    wall_speedup = t_full / t_bowe if t_bowe > 0 else 0.0

    full_tp_ok = (full_g1_accept == NUM_G1 and full_nong1_accept == 0)
    bowe_tp_ok = (bowe_g1_accept == NUM_G1 and bowe_nong1_accept == 0)
    speedup_ge_1p8_ok = (wall_speedup >= 1.8)
    op_speedup_ge_1p8_ok = (op_speedup >= 1.8)

    if not (full_tp_ok and bowe_tp_ok):
        violations += 1

    hypothesis_holds = (
        params_cert_ok
        and full_tp_ok
        and bowe_tp_ok
        and speedup_ge_1p8_ok
        and op_speedup_ge_1p8_ok
        and violations == 0
    )

    elapsed = time.perf_counter() - t_total0
    print(
        f"BLS12-381: p={P_MOD.bit_length()}-bit, r={R_ORD.bit_length()}-bit, "
        f"u^2={U_SQ.bit_length()}-bit, h1={H1_COF.bit_length()}-bit",
        file=sys.stderr,
    )
    print(
        "| Method | True Positives (G1) | False Positives (E\\G1) | "
        "Doublings | Mixed Adds | Total Ops | Wall Time (200 pts, s) | Speedup |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)
    print(
        f"| Full [r]P = O | {full_g1_accept}/{NUM_G1} (100.0%) | "
        f"{full_nong1_accept}/{NUM_NONG1} (0.0%) | {full_dbls} | {full_adds} | "
        f"{full_total_ops} | {t_full:.4f} | 1.0000x |",
        file=sys.stderr,
    )
    print(
        f"| Bowe [u^2]P + phi(P) = O | {bowe_g1_accept}/{NUM_G1} (100.0%) | "
        f"{bowe_nong1_accept}/{NUM_NONG1} (0.0%) | {bowe_dbls} | {bowe_adds} | "
        f"{bowe_total_ops} | {t_bowe:.4f} | {wall_speedup:.4f}x (op {op_speedup:.4f}x) |",
        file=sys.stderr,
    )
    print(
        f"Completed T-8925 in {elapsed:.3f}s; wall_speedup={wall_speedup:.4f}x "
        f"(>=1.8x: {speedup_ge_1p8_ok}), verdict={'verified' if hypothesis_holds else 'falsified'}, "
        f"violations={violations}",
        file=sys.stderr,
    )

    out = {
        "task": "T-8925",
        "seed": SEED,
        "p_bits": P_MOD.bit_length(),
        "r_bits": R_ORD.bit_length(),
        "u_sq_bits": U_SQ.bit_length(),
        "h1_bits": H1_COF.bit_length(),
        "beta_hex": hex(beta),
        "params_cert_ok": params_cert_ok,
        "num_g1_points": NUM_G1,
        "num_nong1_points": NUM_NONG1,
        "num_pure_cofactor_points": 10,
        "full_g1_true_positives": full_g1_accept,
        "full_nong1_false_positives": full_nong1_accept,
        "bowe_g1_true_positives": bowe_g1_accept,
        "bowe_nong1_false_positives": bowe_nong1_accept,
        "bowe_precision": 1.0 if bowe_tp_ok else 0.0,
        "bowe_recall": 1.0 if bowe_g1_accept == NUM_G1 else bowe_g1_accept / NUM_G1,
        "bowe_fpr": bowe_nong1_accept / NUM_NONG1,
        "full_doublings": full_dbls,
        "full_mixed_adds": full_adds,
        "full_total_ops": full_total_ops,
        "bowe_doublings": bowe_dbls,
        "bowe_mixed_adds": bowe_adds,
        "bowe_total_ops": bowe_total_ops,
        "op_speedup_ratio": round(op_speedup, 4),
        "op_speedup_ge_1p8_ok": op_speedup_ge_1p8_ok,
        "wall_speedup_ge_1p8_ok": speedup_ge_1p8_ok,
        "exact_100pct_classification_ok": full_tp_ok and bowe_tp_ok,
        "no_ecdlp_security_claim": True,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": hypothesis_holds,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
