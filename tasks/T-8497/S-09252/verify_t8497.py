#!/usr/bin/env python3
"""
T-8497 Verifier: Montgomery Prefix-Product Batch Inversion (1I + 3(N-1)M)
and Batched Affine Pollard's Rho Stepping on secp256k1 (pure Python stdlib).

Checks:
  1. Exact inline secp256k1 certification (G on curve, unreduced [n]G == O, [n-1]G == -G).
  2. Exact 1I + 3(N-1)M counts and 100% elementwise inverse identity a_i * inv_i == 1 (mod p)
     across batch sizes N in {16, 64, 256, 1024, 4096} plus zero-handling edge cases
     (empty, all-zero, singleton, embedded zeros, multiples of p).
  3. Wall-clock benchmark vs individual pow(x, -1, p) across N in {16..4096} and empirical
     I/M cost ratio (printed to stdout; deterministic threshold flag in ECDLP_RESULT_JSON).
  4. 256 parallel Pollard's rho walks on secp256k1 advanced for 32 steps (8,192 affine
     point additions): exact coordinate match between batched affine stepping and individual
     affine stepping on 100% of steps, plus W_j == [a_j]G + [b_j]Q invariant check.
"""

import hashlib
import json
import time

# Exact secp256k1 parameters (SEC 2 v2)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0
B = 7
N_ORD = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

BATCH_SIZES = (16, 64, 256, 1024, 4096)
RHO_WALKS = 256
RHO_STEPS = 32
RHO_BRANCHES = 16
SEED_TAG = b"T-8497-montgomery-batch-inv-v1"


def is_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def affine_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_add_affine(p1, p2):
    """Exact individual affine addition/doubling on y^2 = x^3 + 7 (a = 0)."""
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    """Unreduced binary double-and-add (never reduces k mod n)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        k = -k
        pt = affine_neg(pt)
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add_affine(res, cur)
        cur = ec_add_affine(cur, cur)
        k >>= 1
    return res


def montgomery_batch_inv_safe(vals, p):
    """
    Zero-safe Montgomery prefix-product batch inversion over F_p.
    Returns (inverses, mul_count, inv_count, nonzero_count).
    For k >= 1 nonzero entries, uses strictly 1 inversion and 3*(k - 1) field muls.
    Zero entries (mod p) safely map to 0 without corrupting the prefix product.
    """
    n = len(vals)
    res = [0] * n
    nz_idx = []
    nz_val = []
    for i, v in enumerate(vals):
        vm = v % p
        if vm != 0:
            nz_idx.append(i)
            nz_val.append(vm)
    k = len(nz_val)
    if k == 0:
        return res, 0, 0, 0
    if k == 1:
        res[nz_idx[0]] = pow(nz_val[0], -1, p)
        return res, 0, 1, 1

    prefix = [0] * k
    acc = nz_val[0]
    prefix[0] = acc
    muls = 0
    for i in range(1, k):
        acc = (acc * nz_val[i]) % p
        muls += 1
        prefix[i] = acc

    inv_acc = pow(acc, -1, p)
    invs = 1

    for i in range(k - 1, 0, -1):
        res[nz_idx[i]] = (inv_acc * prefix[i - 1]) % p
        inv_acc = (inv_acc * nz_val[i]) % p
        muls += 2
    res[nz_idx[0]] = inv_acc
    return res, muls, invs, k


def montgomery_batch_inv_fast(vals, p):
    """Fast zero-safe Montgomery batch inversion for wall-clock benchmarking."""
    n = len(vals)
    if n == 0:
        return []
    # Fast path when all entries are nonzero (typical case), falling back on zero
    prefix = [0] * n
    acc = vals[0]
    if acc == 0:
        out, _, _, _ = montgomery_batch_inv_safe(vals, p)
        return out
    prefix[0] = acc
    for i in range(1, n):
        v = vals[i]
        if v == 0:
            out, _, _, _ = montgomery_batch_inv_safe(vals, p)
            return out
        acc = (acc * v) % p
        prefix[i] = acc
    inv_acc = pow(acc, -1, p)
    res = [0] * n
    for i in range(n - 1, 0, -1):
        res[i] = (inv_acc * prefix[i - 1]) % p
        inv_acc = (inv_acc * vals[i]) % p
    res[0] = inv_acc
    return res


def generate_field_elements(count, tag):
    """Deterministically generate `count` nonzero elements in F_p*."""
    out = []
    ctr = 0
    while len(out) < count:
        h = hashlib.sha256(tag + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        v = int.from_bytes(h, "big") % P
        if v != 0:
            out.append(v)
    return out


def generate_scalars(count, tag):
    """Deterministically generate `count` uniform scalars in [1, N_ORD - 1]."""
    out = []
    ctr = 0
    while len(out) < count:
        h = hashlib.sha256(tag + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        v = int.from_bytes(h, "big") % N_ORD
        if 1 <= v < N_ORD:
            out.append(v)
    return out


def batched_rho_step(walkers, jumps):
    """
    Advance all parallel Pollard's rho walkers simultaneously by 1 step using a
    single Montgomery batch inversion for all affine slopes.
    Returns (next_walkers, mul_count, inv_count, nz_count).
    """
    m = len(walkers)
    denoms = [0] * m
    nums = [0] * m
    modes = [0] * m  # 0=skip/special, 1=add, 2=double
    chosen = [None] * m

    for j in range(m):
        w_pt = walkers[j]
        if w_pt is None:
            modes[j] = 0
            continue
        idx = w_pt[0] & (RHO_BRANCHES - 1)
        j_pt = jumps[idx]
        chosen[j] = j_pt
        x1, y1 = w_pt
        x2, y2 = j_pt
        if x1 == x2:
            if (y1 + y2) % P == 0:
                modes[j] = 0
            else:
                modes[j] = 2
                nums[j] = (3 * x1 * x1) % P
                denoms[j] = (2 * y1) % P
        else:
            modes[j] = 1
            nums[j] = (y2 - y1) % P
            denoms[j] = (x2 - x1) % P

    invs, muls, inv_cnt, nz_cnt = montgomery_batch_inv_safe(denoms, P)
    next_w = [None] * m
    for j in range(m):
        mode = modes[j]
        if mode == 0:
            w_pt = walkers[j]
            next_w[j] = None if w_pt is not None else jumps[0]
            continue
        x1, y1 = walkers[j]
        x2 = chosen[j][0]
        lam = (nums[j] * invs[j]) % P
        x3 = (lam * lam - x1 - x2) % P
        y3 = (lam * (x1 - x3) - y1) % P
        next_w[j] = (x3, y3)
    return next_w, muls, inv_cnt, nz_cnt


def main():
    violations = 0

    # 1. Certify secp256k1 domain parameters
    g_on_curve = is_on_curve(G)
    order_nG_is_O = (ec_mul_unreduced(N_ORD, G) is None)
    order_nm1G_is_negG = (ec_mul_unreduced(N_ORD - 1, G) == affine_neg(G))
    for ok in (g_on_curve, order_nG_is_O, order_nm1G_is_negG):
        if not ok:
            violations += 1

    out = {
        "task": "T-8497",
        "curve": "secp256k1",
        "p_hex": hex(P),
        "g_on_curve": g_on_curve,
        "order_nG_is_O": order_nG_is_O,
        "order_nm1G_is_negG": order_nm1G_is_negG,
    }

    # 2. Exact batch inversion correctness, 1I + 3(N-1)M counts, and wall-clock benchmark
    all_batch_exact = True
    all_op_formula_exact = True
    speedup_gt_5x_ge_256 = True
    bench_lines = []

    # Measure empirical field-mul vs field-inv ratio (for stdout report only)
    sample_a = generate_field_elements(2048, SEED_TAG + b"-im")
    sample_b = generate_field_elements(2048, SEED_TAG + b"-im2")
    t0 = time.perf_counter()
    for _ in range(10):
        _ = [(x * y) % P for x, y in zip(sample_a, sample_b)]
    t_mul_each = (time.perf_counter() - t0) / (10 * 2048)
    t0 = time.perf_counter()
    for _ in range(4):
        _ = [pow(x, -1, P) for x in sample_a]
    t_inv_each = (time.perf_counter() - t0) / (4 * 2048)
    emp_i_over_m = t_inv_each / t_mul_each if t_mul_each > 0 else 0.0
    bench_lines.append(
        f"Empirical field op cost: 1M={t_mul_each*1e6:.3f}us, 1I={t_inv_each*1e6:.3f}us, I/M={emp_i_over_m:.2f}x"
    )

    for N in BATCH_SIZES:
        vals = generate_field_elements(N, SEED_TAG + f"-n{N}-".encode())
        bat_invs, muls, invs, nz = montgomery_batch_inv_safe(vals, P)
        ref_invs = [pow(x, -1, P) for x in vals]

        exact_cnt = 0
        for a, inv_a, ref_a in zip(vals, bat_invs, ref_invs):
            if inv_a == ref_a and (a * inv_a) % P == 1:
                exact_cnt += 1
            else:
                violations += 1
        op_ok = (invs == 1) and (muls == 3 * (N - 1)) and (nz == N)
        if exact_cnt != N:
            all_batch_exact = False
        if not op_ok:
            all_op_formula_exact = False
            violations += 1

        # Wall-clock benchmark (fast zero-safe batch vs individual pow(-1, P))
        reps = max(4, 8192 // N)
        t0 = time.perf_counter()
        for _ in range(reps):
            _ = [pow(x, -1, P) for x in vals]
        t_ind = (time.perf_counter() - t0) / reps

        t0 = time.perf_counter()
        for _ in range(reps):
            chk = montgomery_batch_inv_fast(vals, P)
        t_bat = (time.perf_counter() - t0) / reps
        if chk != ref_invs:
            violations += 1

        spd = t_ind / t_bat if t_bat > 0 else 0.0
        if N >= 256 and spd <= 5.0:
            speedup_gt_5x_ge_256 = False
            violations += 1
        bench_lines.append(
            f"N={N:4d}: ind={t_ind*1e3:7.3f}ms, batch={t_bat*1e3:7.3f}ms, speedup={spd:6.2f}x, "
            f"ops=1I+{muls}M ({muls/N:.4f}M/inv)"
        )

        out[f"n{N}_exact_matches"] = exact_cnt
        out[f"n{N}_invs"] = invs
        out[f"n{N}_muls"] = muls
        out[f"n{N}_muls_per_inv"] = round(muls / N, 4)
        out[f"n{N}_formula_1I_3Nm1_ok"] = op_ok

    # 3. Zero-handling edge cases
    zero_cases_ok = 0
    zero_cases_total = 0

    # (a) Empty
    r, m, iv, nz = montgomery_batch_inv_safe([], P)
    zero_cases_total += 1
    if r == [] and m == 0 and iv == 0 and nz == 0:
        zero_cases_ok += 1
    else:
        violations += 1

    # (b) All zeros
    r, m, iv, nz = montgomery_batch_inv_safe([0, 0, P, 2 * P], P)
    zero_cases_total += 1
    if r == [0, 0, 0, 0] and m == 0 and iv == 0 and nz == 0:
        zero_cases_ok += 1
    else:
        violations += 1

    # (c) Single nonzero and single zero
    single_a = generate_field_elements(1, SEED_TAG + b"-single")[0]
    r1, m1, iv1, nz1 = montgomery_batch_inv_safe([single_a], P)
    r0, m0, iv0, nz0 = montgomery_batch_inv_safe([0], P)
    zero_cases_total += 2
    if len(r1) == 1 and (r1[0] * single_a) % P == 1 and m1 == 0 and iv1 == 1 and nz1 == 1:
        zero_cases_ok += 1
    else:
        violations += 1
    if r0 == [0] and m0 == 0 and iv0 == 0 and nz0 == 0:
        zero_cases_ok += 1
    else:
        violations += 1

    # (d) N=64 with embedded zeros (start, adjacent, middle, end) and multiples of p
    base64 = generate_field_elements(64, SEED_TAG + b"-z64")
    zero_positions = {0, 1, 17, 31, 32, 63}
    for idx in zero_positions:
        base64[idx] = 0 if idx != 32 else P
    base64[10] = base64[10] + P  # nonzero congruent mod P
    r64, m64, iv64, nz64 = montgomery_batch_inv_safe(base64, P)
    expected_nz = 64 - len(zero_positions)
    z64_ok = (iv64 == 1) and (m64 == 3 * (expected_nz - 1)) and (nz64 == expected_nz)
    for idx, (a, inv_a) in enumerate(zip(base64, r64)):
        if idx in zero_positions:
            if inv_a != 0:
                z64_ok = False
        else:
            if (a * inv_a) % P != 1:
                z64_ok = False
    zero_cases_total += 1
    if z64_ok:
        zero_cases_ok += 1
    else:
        violations += 1

    # 4. 256 parallel Pollard's rho walks on secp256k1 (32 steps = 8,192 affine additions)
    d_secret = generate_scalars(1, SEED_TAG + b"-secret")[0]
    Q_target = ec_mul_unreduced(d_secret, G)
    if not is_on_curve(Q_target):
        violations += 1

    jump_us = generate_scalars(RHO_BRANCHES, SEED_TAG + b"-ju")
    jump_vs = generate_scalars(RHO_BRANCHES, SEED_TAG + b"-jv")
    jumps = [
        ec_add_affine(ec_mul_unreduced(u, G), ec_mul_unreduced(v, Q_target))
        for u, v in zip(jump_us, jump_vs)
    ]

    # Generate 256 deterministic starting points W_j = [a_j]G + [b_j]Q
    # Fast chain initialization: W_0 = [a_0]G + [b_0]Q, W_{j+1} = W_j + J_{j mod 16}
    a0 = generate_scalars(1, SEED_TAG + b"-w0a")[0]
    b0 = generate_scalars(1, SEED_TAG + b"-w0b")[0]
    w_a = [0] * RHO_WALKS
    w_b = [0] * RHO_WALKS
    walkers_init = [None] * RHO_WALKS
    cur_a, cur_b = a0, b0
    cur_pt = ec_add_affine(ec_mul_unreduced(cur_a, G), ec_mul_unreduced(cur_b, Q_target))
    for j in range(RHO_WALKS):
        w_a[j] = cur_a
        w_b[j] = cur_b
        walkers_init[j] = cur_pt
        jm = j % RHO_BRANCHES
        cur_a = (cur_a + jump_us[jm]) % N_ORD
        cur_b = (cur_b + jump_vs[jm]) % N_ORD
        cur_pt = ec_add_affine(cur_pt, jumps[jm])

    # Run 32 parallel batched steps vs 32 parallel individual steps
    w_bat = list(walkers_init)
    w_ind = list(walkers_init)
    rho_total_additions = 0
    rho_exact_matches = 0
    rho_on_curve_ok = 0
    rho_batched_invs = 0
    rho_batched_muls = 0
    rho_step_formula_ok = True

    t0 = time.perf_counter()
    for step in range(RHO_STEPS):
        # Track linear combination coefficients alongside steps
        for j in range(RHO_WALKS):
            pt = w_bat[j]
            if pt is not None:
                idx = pt[0] & (RHO_BRANCHES - 1)
                w_a[j] = (w_a[j] + jump_us[idx]) % N_ORD
                w_b[j] = (w_b[j] + jump_vs[idx]) % N_ORD
        w_bat, s_muls, s_invs, s_nz = batched_rho_step(w_bat, jumps)
        rho_batched_invs += s_invs
        rho_batched_muls += s_muls
        if s_invs != 1 or s_muls != 3 * (s_nz - 1):
            rho_step_formula_ok = False
            violations += 1
    t_rho_bat = time.perf_counter() - t0

    t0 = time.perf_counter()
    for step in range(RHO_STEPS):
        for j in range(RHO_WALKS):
            pt = w_ind[j]
            idx = 0 if pt is None else (pt[0] & (RHO_BRANCHES - 1))
            w_ind[j] = ec_add_affine(pt, jumps[idx])
    t_rho_ind = time.perf_counter() - t0

    # Also step-by-step verify all 32 steps x 256 walks = 8,192 additions identically
    wb2 = list(walkers_init)
    wi2 = list(walkers_init)
    for step in range(RHO_STEPS):
        wb2, _, _, _ = batched_rho_step(wb2, jumps)
        for j in range(RHO_WALKS):
            pt = wi2[j]
            idx = 0 if pt is None else (pt[0] & (RHO_BRANCHES - 1))
            wi2[j] = ec_add_affine(pt, jumps[idx])
            rho_total_additions += 1
            if wb2[j] == wi2[j]:
                rho_exact_matches += 1
            else:
                violations += 1
            if is_on_curve(wb2[j]):
                rho_on_curve_ok += 1
            else:
                violations += 1

    # Verify final linear combination W_j == [a_j]G + [b_j]Q on 16 walkers
    rho_lincomb_checks = 16
    rho_lincomb_matches = 0
    for j in range(rho_lincomb_checks):
        expected_pt = ec_mul_unreduced((w_a[j] + w_b[j] * d_secret) % N_ORD, G)
        if w_bat[j] == expected_pt and w_bat[j] == w_ind[j]:
            rho_lincomb_matches += 1
        else:
            violations += 1

    rho_spd = t_rho_ind / t_rho_bat if t_rho_bat > 0 else 0.0
    bench_lines.append(
        f"Rho 256w x 32 steps (8192 adds): ind={t_rho_ind*1e3:.2f}ms, batch={t_rho_bat*1e3:.2f}ms, "
        f"speedup={rho_spd:.2f}x, batched_invs={rho_batched_invs} (vs {rho_total_additions}), "
        f"muls/inv={rho_batched_muls/rho_total_additions:.4f}"
    )

    out["all_batch_exact"] = all_batch_exact
    out["all_op_formula_exact"] = all_op_formula_exact
    out["speedup_gt_5x_for_N_ge_256"] = speedup_gt_5x_ge_256
    out["zero_cases_total"] = zero_cases_total
    out["zero_cases_ok"] = zero_cases_ok
    out["z64_nonzero_count"] = expected_nz
    out["z64_muls"] = m64
    out["z64_invs"] = iv64
    out["rho_walks"] = RHO_WALKS
    out["rho_steps"] = RHO_STEPS
    out["rho_total_additions"] = rho_total_additions
    out["rho_exact_matches"] = rho_exact_matches
    out["rho_on_curve_ok"] = rho_on_curve_ok
    out["rho_batched_invs"] = rho_batched_invs
    out["rho_batched_muls"] = rho_batched_muls
    out["rho_muls_per_inv"] = round(rho_batched_muls / rho_total_additions, 4)
    out["rho_step_formula_ok"] = rho_step_formula_ok
    out["rho_lincomb_checks"] = rho_lincomb_checks
    out["rho_lincomb_matches"] = rho_lincomb_matches
    out["violations"] = violations
    out["hypothesis_supported"] = (
        violations == 0
        and all_batch_exact
        and all_op_formula_exact
        and speedup_gt_5x_ge_256
        and zero_cases_ok == zero_cases_total
        and rho_exact_matches == rho_total_additions
        and rho_lincomb_matches == rho_lincomb_checks
    )

    for ln in bench_lines:
        print(ln)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
