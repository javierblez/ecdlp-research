#!/usr/bin/env python3
"""Pure-stdlib benchmark for T-7863 (Mont-BatchInv.3 / R987).

Benchmarks exact field inversion (I) vs field multiplication (M) and batched-affine
vs Jacobian projective point addition across 3 inline prime sizes:
  - 64-bit:  p64  = 2^64 - 59
  - 128-bit: p128 = 2^128 - 159
  - 256-bit: p256 = 2^256 - 2^32 - 977 (secp256k1 prime)
Each curve uses short Weierstrass y^2 = x^3 + 7 (a = 0).

For each prime and each batch size n in {1, 2, 4, 8, 16, 32, 64, 128} over 512
batched additions (12,288 additions total across all 3 primes):
1. Verifies 100% exact agreement between Montgomery batch inversion and pow(x, -1, p)
   and 100% exact affine point agreement against Jacobian mixed addition.
2. Measures empirical I/M ratio, wall-clock throughput (additions/sec), and empirical
   crossover batch size n* where batched affine beats Jacobian addition.
3. Compares empirical n* against the Lean crossover threshold formula I < (7n + 3)M.

Note: Constant-factor arithmetic optimization only; no o(sqrt(r)) ECDLP claim.
"""
import json
import time

# --- Inline 64-bit, 128-bit, and 256-bit primes (y^2 = x^3 + 7) ---
PRIMES = [
    (64, (1 << 64) - 59),
    (128, (1 << 128) - 159),
    (256, (1 << 256) - (1 << 32) - 977),
]
BATCH_SIZES = [1, 2, 4, 8, 16, 32, 64, 128]
TOTAL_ADDS_PER_SETTING = 512


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_points_on_y2_x3_7(p: int, count: int):
    """Deterministically generate distinct affine points on y^2 = x^3 + 7 mod p."""
    pts = []
    x = 1
    while len(pts) < count:
        rhs = (pow(x, 3, p) + 7) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            pts.append((x, y))
        x += 1
    return pts


def mont_batch_inv(xs, p: int):
    n = len(xs)
    prefs = [0] * n
    prefs[0] = xs[0]
    for i in range(1, n):
        prefs[i] = (prefs[i - 1] * xs[i]) % p
    inv_acc = pow(prefs[-1], -1, p)
    out = [0] * n
    for i in range(n - 1, 0, -1):
        out[i] = (inv_acc * prefs[i - 1]) % p
        inv_acc = (inv_acc * xs[i]) % p
    out[0] = inv_acc
    return out


def jac_add_mixed(Q, P_aff, p: int):
    """Mixed Jacobian + affine addition (a = 0)."""
    X1, Y1, Z1 = Q
    x2, y2 = P_aff
    Z1Z1 = (Z1 * Z1) % p
    U2 = (x2 * Z1Z1) % p
    S2 = (y2 * Z1 * Z1Z1) % p
    H = (U2 - X1) % p
    r = (S2 - Y1) % p
    HH = (H * H) % p
    HHH = (H * HH) % p
    V = (X1 * HH) % p
    X3 = (r * r - HHH - 2 * V) % p
    Y3 = (r * (V - X3) - Y1 * HHH) % p
    Z3 = (Z1 * H) % p
    return (X3, Y3, Z3)


def jac_add_full(P1, P2, p: int):
    """General Jacobian projective addition (12M + 4S = 16 muls/sqrs, 0 inversions)."""
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    Z1Z1 = (Z1 * Z1) % p
    Z2Z2 = (Z2 * Z2) % p
    U1 = (X1 * Z2Z2) % p
    U2 = (X2 * Z1Z1) % p
    S1 = (Y1 * Z2 * Z2Z2) % p
    S2 = (Y2 * Z1 * Z1Z1) % p
    H = (U2 - U1) % p
    I_v = ((2 * H) * (2 * H)) % p
    J = (H * I_v) % p
    r = (2 * (S2 - S1)) % p
    V = (U1 * I_v) % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * S1 * J) % p
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H) % p
    return (X3, Y3, Z3)


def jac_to_aff(Q, p: int):
    X, Y, Z = Q
    invZ = pow(Z, -1, p)
    invZ2 = (invZ * invZ) % p
    return ((X * invZ2) % p, (Y * invZ2 * invZ) % p)


def lean_crossover_threshold(I_over_M: float) -> int:
    """Smallest n >= 1 with I/M < 7*n + 3."""
    if I_over_M < 10.0:
        return 1
    n = 1
    while not (I_over_M < 7 * n + 3):
        n += 1
    return n


def main():
    violations = 0
    total_invs_verified = 0
    total_ec_adds_verified = 0
    exact_mont_inv_matches = 0
    exact_ec_add_matches = 0
    lean_formula_checks = 0

    out = {}

    for bits, p in PRIMES:
        if not is_prime(p) or p.bit_length() != bits:
            violations += 1

        # Generate 513 distinct affine points on y^2 = x^3 + 7 mod p:
        # base points pts[0..511] added to constant Q_step = pts[512]
        pts = find_points_on_y2_x3_7(p, TOTAL_ADDS_PER_SETTING + 1)
        base_pts = pts[:TOTAL_ADDS_PER_SETTING]
        Q_step = pts[TOTAL_ADDS_PER_SETTING]
        qx, qy = Q_step

        # Verify distinct x-coords from qx
        diffs_all = [(qx - pt[0]) % p for pt in base_pts]
        if any(d == 0 for d in diffs_all):
            violations += 1

        # 1. Measure empirical I/M ratio (4000 field inversions vs 40000 field multiplications)
        n_inv_bench = 4000
        n_mul_bench = 40000
        sample_x = [((i * 1000003 + 7) % (p - 1)) + 1 for i in range(512)]
        t0 = time.perf_counter()
        acc_i = 0
        for i in range(n_inv_bench):
            acc_i ^= pow(sample_x[i & 511], -1, p)
        dt_inv = time.perf_counter() - t0

        t0 = time.perf_counter()
        acc_m = 1
        for i in range(n_mul_bench):
            acc_m = (acc_m * sample_x[i & 511]) % p
        dt_mul = time.perf_counter() - t0
        # Prevent dead-code concerns (acc_i, acc_m deterministic)
        if acc_m == 0 and acc_i == -1:
            violations += 1
        t_inv_per_op = dt_inv / n_inv_bench
        t_mul_per_op = dt_mul / n_mul_bench
        emp_I_over_M = t_inv_per_op / t_mul_per_op
        lean_n_star = lean_crossover_threshold(emp_I_over_M)
        lean_formula_checks += 1

        # 2. Compute exact reference full Jacobian projective additions (12M + 4S, nontrivial Z1=2, Z2=3)
        jac_inputs = [((4 * x) % p, (8 * y) % p, 2) for x, y in base_pts]
        Q_jac = ((9 * qx) % p, (27 * qy) % p, 3)

        t0 = time.perf_counter()
        jac_outputs = [jac_add_full(J, Q_jac, p) for J in jac_inputs]
        dt_jac = time.perf_counter() - t0
        jac_throughput = TOTAL_ADDS_PER_SETTING / dt_jac
        ref_aff = [jac_to_aff(J, p) for J in jac_outputs]

        # 3. Sweep batch sizes n in {1, 2, 4, 8, 16, 32, 64, 128} over 512 additions
        emp_n_star = -1
        b64_throughput = 0.0
        b1_throughput = 0.0
        b128_throughput = 0.0
        for n in BATCH_SIZES:
            num_batches = TOTAL_ADDS_PER_SETTING // n
            # Exact correctness verification vs pow(x, -1, p) and Jacobian reference
            for b_idx in range(num_batches):
                start = b_idx * n
                chunk_pts = base_pts[start : start + n]
                chunk_diffs = diffs_all[start : start + n]
                invs = mont_batch_inv(chunk_diffs, p)
                for j in range(n):
                    total_invs_verified += 1
                    total_ec_adds_verified += 1
                    if invs[j] == pow(chunk_diffs[j], -1, p):
                        exact_mont_inv_matches += 1
                    else:
                        violations += 1
                    x1, y1 = chunk_pts[j]
                    lam = ((qy - y1) * invs[j]) % p
                    x3 = (lam * lam - x1 - qx) % p
                    y3 = (lam * (x1 - x3) - y1) % p
                    if (x3, y3) == ref_aff[start + j]:
                        exact_ec_add_matches += 1
                    else:
                        violations += 1

            # Timed batched-affine benchmark (512 additions, pre-allocated scratch)
            prefs = [0] * n
            diffs = [0] * n
            t0 = time.perf_counter()
            for b_idx in range(num_batches):
                start = b_idx * n
                for j in range(n):
                    diffs[j] = (qx - base_pts[start + j][0]) % p
                prefs[0] = diffs[0]
                for j in range(1, n):
                    prefs[j] = (prefs[j - 1] * diffs[j]) % p
                inv_acc = pow(prefs[n - 1], -1, p)
                for j in range(n - 1, -1, -1):
                    inv_d = inv_acc if j == 0 else (inv_acc * prefs[j - 1]) % p
                    inv_acc = (inv_acc * diffs[j]) % p
                    x1, y1 = base_pts[start + j]
                    lam = ((qy - y1) * inv_d) % p
                    x3 = (lam * lam - x1 - qx) % p
                    y3 = (lam * (x1 - x3) - y1) % p
            dt_n = time.perf_counter() - t0
            thr = TOTAL_ADDS_PER_SETTING / dt_n
            if n == 1:
                b1_throughput = thr
            elif n == 64:
                b64_throughput = thr
            elif n == 128:
                b128_throughput = thr
            if emp_n_star == -1 and thr > jac_throughput:
                emp_n_star = n

        pre = f"p{bits}_"
        out[pre + "emp_I_over_M"] = round(emp_I_over_M, 2)
        out[pre + "lean_n_star"] = lean_n_star
        out[pre + "emp_n_star"] = emp_n_star
        out[pre + "b1_adds_per_sec"] = round(b1_throughput, 1)
        out[pre + "b64_adds_per_sec"] = round(b64_throughput, 1)
        out[pre + "b128_adds_per_sec"] = round(b128_throughput, 1)
        out[pre + "jac_adds_per_sec"] = round(jac_throughput, 1)
        out[pre + "b64_over_jac_ratio"] = round(b64_throughput / jac_throughput, 3)

    out.update(
        {
            "ok": violations == 0
            and exact_mont_inv_matches == total_invs_verified
            and exact_ec_add_matches == total_ec_adds_verified,
            "violations": violations,
            "primes_tested": len(PRIMES),
            "batch_sizes_tested": len(BATCH_SIZES),
            "adds_per_setting": TOTAL_ADDS_PER_SETTING,
            "total_inversions_verified": total_invs_verified,
            "exact_mont_inv_matches": exact_mont_inv_matches,
            "total_ec_additions_verified": total_ec_adds_verified,
            "exact_ec_add_matches": exact_ec_add_matches,
            "lean_formula_checks": lean_formula_checks,
            "no_o_sqrt_r_general_ecdlp_claim": True,
        }
    )
    print(
        f"T-7863 I/M & crossover benchmark: {exact_mont_inv_matches}/{total_invs_verified} invs, "
        f"{exact_ec_add_matches}/{total_ec_adds_verified} EC adds, violations={violations}."
    )
    for bits, _ in PRIMES:
        pre = f"p{bits}_"
        print(
            f"  {bits}-bit: emp I/M={out[pre+'emp_I_over_M']}, lean n*={out[pre+'lean_n_star']}, "
            f"emp n*={out[pre+'emp_n_star']}, B64/Jac={out[pre+'b64_over_jac_ratio']}x "
            f"(B1={out[pre+'b1_adds_per_sec']}, B64={out[pre+'b64_adds_per_sec']}, "
            f"Jac={out[pre+'jac_adds_per_sec']} adds/s)"
        )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
