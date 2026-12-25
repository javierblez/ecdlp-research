#!/usr/bin/env python3
"""
Verification & benchmark script for T-9072:
Order-6 CM automorphism BSGS (min(x, beta*x, beta^2*x) key) vs. optimal standard BSGS
on an explicit 20-bit prime-order j=0 curve E_b/F_p: y^2 = x^3 + b (p = 1 mod 3).

Also computes the exact full-group population hitting-time expectation over all r
elements of Z/rZ, and includes a multi-prime Eisenstein/GLV resonance diagnostic
across 10 consecutive 20-bit primes r = 1 (mod 3) plus a resonant example.

Pure Python standard library only. Deterministic, timing-free ECDLP_RESULT_JSON
is emitted on the final line of stdout; wall-clock timings go only to stderr.
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9072
NUM_TARGETS = 200

# Primary certified 20-bit prime-order j=0 curve: E: y^2 = x^3 + 3 over F_{1050151}
PRIMARY_P = 1050151
PRIMARY_B = 3
# Resonant diagnostic curve (short GLV component 91 << M*=296): E: y^2 = x^3 + 2 over F_{700237}
RESONANT_P = 700237
RESONANT_B = 2


def is_prime(n: int) -> bool:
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


def exact_curve_order_legendre(p: int, b: int) -> int:
    """Exact O(p) point count #E_b(F_p) via Legendre symbol sum."""
    exp = (p - 1) // 2
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            total += 1
        else:
            leg = pow(rhs, exp, p)
            if leg == 1:
                total += 2
    return total


def tonelli_shanks(n: int, p: int):
    """Return sqrt(n) mod p if n is a quadratic residue mod odd prime p, else None."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b_ = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b_ * b_) % p
        t = (t * c) % p
        r = (r * b_) % p
    return r


def find_generator(p: int, b: int):
    for x in range(1, p):
        rhs = (x * x * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, min(y, p - y))
    raise RuntimeError("No affine point found")


def find_primitive_cube_root(mod: int) -> int:
    """Find smallest element w in [2, mod-1] with w^2 + w + 1 = 0 (mod)."""
    assert (mod - 1) % 3 == 0
    exp = (mod - 1) // 3
    for g in range(2, mod):
        w = pow(g, exp, mod)
        if w != 1 and (w * w + w + 1) % mod == 0:
            w2 = (w * w) % mod
            return min(w, w2)
    raise RuntimeError("No primitive cube root found")


def ec_add(p1, p2, p: int):
    """Affine addition on y^2 = x^3 + b (a = 0)."""
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(pt, p: int):
    if pt is None:
        return None
    return (pt[0], (p - pt[1]) % p)


def ec_mul_unreduced(k: int, pt, p: int):
    """Unreduced binary scalar multiplication (never k %= r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(pt, p), p)
    acc = None
    addend = pt
    kk = k
    while kk > 0:
        if kk & 1:
            acc = ec_add(acc, addend, p)
        addend = ec_add(addend, addend, p)
        kk >>= 1
    return acc


# ---------------------------------------------------------------------------
# (a) Optimal Standard BSGS: M = floor(sqrt(r / 2)), giant step (M + 1)*P
# ---------------------------------------------------------------------------

def build_standard_bsgs_table(P_gen, M: int, p: int):
    """Build table {j*P: j} for 0 <= j <= M."""
    table = {None: 0, P_gen: 1}
    curr = P_gen
    baby_ops = 0
    for j in range(2, M + 1):
        curr = ec_add(curr, P_gen, p)
        baby_ops += 1
        table[curr] = j
    stride_pt = ec_add(curr, P_gen, p)
    neg_stride = ec_neg(stride_pt, p)
    return table, neg_stride, baby_ops


def solve_standard_bsgs(Q, table, neg_stride, M: int, r: int, p: int):
    stride = M + 1
    max_giant = r // stride + 2
    curr = Q
    for i in range(max_giant):
        j = table.get(curr)
        if j is not None:
            return (i * stride + j) % r, i
        curr = ec_add(curr, neg_stride, p)
    raise RuntimeError("Standard BSGS failed")


# ---------------------------------------------------------------------------
# (b) Order-6 CM-Orbit BSGS: M* = floor(sqrt(r / 8)), key min(x, bx, b^2 x),
#     giant step (2*M* + 1)*P
# ---------------------------------------------------------------------------

def orbit6_key(pt, beta: int, beta2: int, p: int):
    if pt is None:
        return None
    x = pt[0]
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    return x if (x <= x1 and x <= x2) else (x1 if x1 <= x2 else x2)


def build_cm6_bsgs_table(P_gen, M_star: int, beta: int, beta2: int, p: int):
    """
    Build table {min(x, beta*x, beta^2*x): (j, x_j, y_j)} for 0 <= j <= M_star.
    Since j1^2 +/- j1*j2 + j2^2 <= 3*(M_star)^2 <= (3/8)*r < r, zero collisions are guaranteed.
    """
    table = {None: (0, 0, 0)}
    collisions = 0
    k1 = orbit6_key(P_gen, beta, beta2, p)
    if k1 in table:
        collisions += 1
    table[k1] = (1, P_gen[0], P_gen[1])

    curr = P_gen
    baby_ops = 0
    for j in range(2, M_star + 1):
        curr = ec_add(curr, P_gen, p)
        baby_ops += 1
        key = orbit6_key(curr, beta, beta2, p)
        if key in table:
            collisions += 1
        table[key] = (j, curr[0], curr[1])

    two_m_p = ec_add(curr, curr, p)
    stride_pt = ec_add(two_m_p, P_gen, p)
    neg_stride = ec_neg(stride_pt, p)
    return table, neg_stride, baby_ops, collisions


def solve_cm6_bsgs(Q, table, neg_stride, M_star: int, beta: int, beta2: int, lam: int, lam2: int, r: int, p: int):
    stride = 2 * M_star + 1
    max_giant = r // stride + 2
    curr = Q
    for i in range(max_giant):
        key = orbit6_key(curr, beta, beta2, p)
        entry = table.get(key)
        if entry is not None:
            j, xj, yj = entry
            if curr is None:
                return (i * stride) % r, i, 0
            cx, cy = curr
            if cx == xj:
                mult, branch = 1, 0
            elif cx == (beta * xj) % p:
                mult, branch = lam, 1
            elif cx == (beta2 * xj) % p:
                mult, branch = lam2, 2
            else:
                raise RuntimeError("Orbit key mismatch")
            sign = 1 if cy == yj else -1
            return (i * stride + sign * mult * j) % r, i, branch
        curr = ec_add(curr, neg_stride, p)
    raise RuntimeError("CM-6 BSGS failed")


def exact_population_cm6_stats(r: int, lam: int):
    """
    Exact population mean giant steps and branch hit shares over all r elements of Z/rZ
    for order-6 CM-orbit BSGS with M* = floor(sqrt(r/8)) and stride 2*M* + 1.
    """
    M = math.isqrt(r // 8)
    S = 2 * M + 1
    lam2 = (lam * lam) % r
    offsets_0 = [0]
    offsets_1 = []
    offsets_2 = []
    for j in range(1, M + 1):
        offsets_0.append(j)
        offsets_0.append(r - j)
        a = (lam * j) % r
        offsets_1.append(a)
        offsets_1.append(r - a)
        b = (lam2 * j) % r
        offsets_2.append(b)
        offsets_2.append(r - b)

    seen = bytearray(r)
    rem = r
    total_steps = 0
    br_counts = [0, 0, 0]
    i = 0
    base = 0
    while rem > 0:
        for br_idx, offs in ((0, offsets_0), (1, offsets_1), (2, offsets_2)):
            for off in offs:
                k = base + off
                if k >= r:
                    k -= r
                if not seen[k]:
                    seen[k] = 1
                    total_steps += i
                    br_counts[br_idx] += 1
                    rem -= 1
        base += S
        if base >= r:
            base -= r
        i += 1

    mean_g = total_steps / r
    norm = (M + mean_g) / math.sqrt(r)
    return mean_g, norm, br_counts


def run_curve_benchmark(p: int, b: int, r: int, seed: int, num_targets: int):
    P_gen = find_generator(p, b)
    beta = find_primitive_cube_root(p)
    beta2 = (beta * beta) % p
    lam_cand = find_primitive_cube_root(r)
    lam_cand2 = (lam_cand * lam_cand) % r

    phi_P = ((beta * P_gen[0]) % p, P_gen[1])
    if ec_mul_unreduced(lam_cand, P_gen, p) == phi_P:
        lam, lam2 = lam_cand, lam_cand2
    elif ec_mul_unreduced(lam_cand2, P_gen, p) == phi_P:
        lam, lam2 = lam_cand2, lam_cand
    else:
        raise RuntimeError("CM eigenvalue lambda mismatch")

    # Certify group order (unreduced!) and CM relations
    n_p_inf = ec_mul_unreduced(r, P_gen, p) is None
    nm1_p_neg = ec_mul_unreduced(r - 1, P_gen, p) == ec_neg(P_gen, p)
    beta_ok = (beta * beta + beta + 1) % p == 0
    lam_ok = (lam * lam + lam + 1) % r == 0
    phi_ok = ec_mul_unreduced(lam, P_gen, p) == phi_P
    assert n_p_inf and nm1_p_neg and beta_ok and lam_ok and phi_ok

    sqrt_r = math.sqrt(r)
    M_std = math.isqrt(r // 2)
    M_cm6 = math.isqrt(r // 8)

    rng = random.Random(seed)
    ks = rng.sample(range(1, r), num_targets)
    targets = [ec_mul_unreduced(k, P_gen, p) for k in ks]

    # Standard BSGS
    t0 = time.perf_counter()
    std_table, std_neg_stride, std_baby_ops = build_standard_bsgs_table(P_gen, M_std, p)
    std_giant_steps = []
    std_exact = 0
    for k_true, Q in zip(ks, targets):
        k_rec, g_steps = solve_standard_bsgs(Q, std_table, std_neg_stride, M_std, r, p)
        if k_rec == k_true and ec_mul_unreduced(k_rec, P_gen, p) == Q:
            std_exact += 1
        std_giant_steps.append(g_steps)
    t1 = time.perf_counter()

    # Order-6 CM-orbit BSGS
    t2 = time.perf_counter()
    cm6_table, cm6_neg_stride, cm6_baby_ops, cm6_collisions = build_cm6_bsgs_table(
        P_gen, M_cm6, beta, beta2, p
    )
    cm6_giant_steps = []
    cm6_branches = [0, 0, 0]
    cm6_exact = 0
    for k_true, Q in zip(ks, targets):
        k_rec, g_steps, branch = solve_cm6_bsgs(
            Q, cm6_table, cm6_neg_stride, M_cm6, beta, beta2, lam, lam2, r, p
        )
        if k_rec == k_true and ec_mul_unreduced(k_rec, P_gen, p) == Q:
            cm6_exact += 1
        cm6_giant_steps.append(g_steps)
        cm6_branches[branch] += 1
    t3 = time.perf_counter()

    std_mean_giant = statistics.mean(std_giant_steps)
    cm6_mean_giant = statistics.mean(cm6_giant_steps)
    std_mean_total = M_std + std_mean_giant
    cm6_mean_total = M_cm6 + cm6_mean_giant
    std_actual_total = std_baby_ops + std_mean_giant
    cm6_actual_total = cm6_baby_ops + cm6_mean_giant

    pop_cm6_giant, pop_cm6_norm, pop_br_counts = exact_population_cm6_stats(r, lam)
    # Exact population mean giant steps for standard BSGS with stride (M_std + 1)
    stride_std = M_std + 1
    q_full, rem_full = divmod(r, stride_std)
    pop_std_giant = (stride_std * (q_full * (q_full - 1) // 2) + rem_full * q_full) / r
    pop_std_norm = (M_std + pop_std_giant) / sqrt_r

    return {
        "p": p, "b": b, "r": r, "P": P_gen, "beta": beta, "lam": lam,
        "M_std": M_std, "M_cm6": M_cm6,
        "std_baby_ops": std_baby_ops, "cm6_baby_ops": cm6_baby_ops,
        "cm6_collisions": cm6_collisions,
        "std_exact": std_exact, "cm6_exact": cm6_exact,
        "std_mean_giant": std_mean_giant, "cm6_mean_giant": cm6_mean_giant,
        "std_mean_total": std_mean_total, "cm6_mean_total": cm6_mean_total,
        "std_actual_total": std_actual_total, "cm6_actual_total": cm6_actual_total,
        "std_norm": std_mean_total / sqrt_r, "cm6_norm": cm6_mean_total / sqrt_r,
        "op_speedup": std_mean_total / cm6_mean_total,
        "actual_op_speedup": std_actual_total / cm6_actual_total,
        "cm6_branches": cm6_branches,
        "pop_std_giant": pop_std_giant, "pop_std_norm": pop_std_norm,
        "pop_cm6_giant": pop_cm6_giant, "pop_cm6_norm": pop_cm6_norm,
        "pop_op_speedup": (M_std + pop_std_giant) / (M_cm6 + pop_cm6_giant),
        "pop_br_counts": pop_br_counts,
        "cm6_giant_ratio_to_r_over_8M": cm6_mean_giant / (r / (8.0 * M_cm6)),
        "std_giant_ratio_to_r_over_2M": std_mean_giant / (r / (2.0 * M_std)),
        "wall_std": t1 - t0, "wall_cm6": t3 - t2,
    }


def main():
    t0_all = time.perf_counter()
    violations = 0

    # 1. Primary certified 20-bit j=0 curve
    assert PRIMARY_P % 3 == 1 and is_prime(PRIMARY_P)
    r_prim = exact_curve_order_legendre(PRIMARY_P, PRIMARY_B)
    assert 500_000 <= r_prim <= 2_000_000 and is_prime(r_prim)
    res = run_curve_benchmark(PRIMARY_P, PRIMARY_B, r_prim, SEED, NUM_TARGETS)

    # 2. Secondary resonant curve diagnostic (E: y^2 = x^3 + 2 over F_{700237}, r = 700933)
    assert RESONANT_P % 3 == 1 and is_prime(RESONANT_P)
    r_res = exact_curve_order_legendre(RESONANT_P, RESONANT_B)
    assert 500_000 <= r_res <= 2_000_000 and is_prime(r_res)
    res_diag = run_curve_benchmark(RESONANT_P, RESONANT_B, r_res, SEED + 1, NUM_TARGETS)

    # 3. 10-prime exact population census for consecutive primes r = 1 (mod 3) >= 1,000,003
    census_norms = []
    q = 1000003
    while len(census_norms) < 10:
        if q % 3 == 1 and is_prime(q):
            lam_q = find_primitive_cube_root(q)
            _, norm_q, _ = exact_population_cm6_stats(q, lam_q)
            census_norms.append(norm_q)
        q += 6
    census_in_band = sum(0.64 <= x <= 0.78 for x in census_norms)

    if res["std_exact"] != NUM_TARGETS or res["cm6_exact"] != NUM_TARGETS or res["cm6_collisions"] != 0:
        violations += 1
    if res_diag["std_exact"] != NUM_TARGETS or res_diag["cm6_exact"] != NUM_TARGETS or res_diag["cm6_collisions"] != 0:
        violations += 1

    elapsed = time.perf_counter() - t0_all

    # Timing diagnostics to stderr only
    print(
        f"[PRIMARY p={res['p']} b={res['b']} r={res['r']}] "
        f"M_std={res['M_std']} std_giant={res['std_mean_giant']:.3f} (pop {res['pop_std_giant']:.3f}) "
        f"std/sqrt(r)={res['std_norm']:.4f} (pop {res['pop_std_norm']:.4f}) | "
        f"M_cm6={res['M_cm6']} cm6_giant={res['cm6_mean_giant']:.3f} (pop {res['pop_cm6_giant']:.3f}) "
        f"cm6/sqrt(r)={res['cm6_norm']:.4f} (pop {res['pop_cm6_norm']:.4f}) | "
        f"speedup={res['op_speedup']:.4f}x (pop {res['pop_op_speedup']:.4f}x) "
        f"wall={res['wall_std']*1000:.1f}ms/{res['wall_cm6']*1000:.1f}ms ({res['wall_std']/res['wall_cm6']:.2f}x)",
        file=sys.stderr,
    )
    print(
        f"[RESONANT p={res_diag['p']} b={res_diag['b']} r={res_diag['r']}] "
        f"cm6/sqrt(r)={res_diag['cm6_norm']:.4f} (pop {res_diag['pop_cm6_norm']:.4f}), "
        f"speedup={res_diag['op_speedup']:.4f}x, branches={res_diag['cm6_branches']}",
        file=sys.stderr,
    )
    print(
        f"[10-PRIME CENSUS near 1e6] in [0.64,0.78]={census_in_band}/10, "
        f"median={statistics.median(census_norms):.4f}, mean={statistics.mean(census_norms):.4f}, "
        f"min={min(census_norms):.4f}, max={max(census_norms):.4f}",
        file=sys.stderr,
    )
    print(f"[T-9072] total wall time = {elapsed:.3f} s", file=sys.stderr)

    in_band = 0.64 <= res["cm6_norm"] <= 0.78
    results = {
        "seed": SEED,
        "num_targets": NUM_TARGETS,
        "p": res["p"],
        "b": res["b"],
        "r": res["r"],
        "p_mod_3": res["p"] % 3,
        "gen_x": res["P"][0],
        "gen_y": res["P"][1],
        "beta": res["beta"],
        "lambda": res["lam"],
        "M_std": res["M_std"],
        "M_cm6": res["M_cm6"],
        "cm6_baby_collisions": res["cm6_collisions"],
        "std_exact_recoveries": res["std_exact"],
        "cm6_exact_recoveries": res["cm6_exact"],
        "std_mean_giant_steps": round(res["std_mean_giant"], 6),
        "cm6_mean_giant_steps": round(res["cm6_mean_giant"], 6),
        "std_mean_total_ops": round(res["std_mean_total"], 6),
        "cm6_mean_total_ops": round(res["cm6_mean_total"], 6),
        "std_ops_over_sqrt_r": round(res["std_norm"], 6),
        "cm6_ops_over_sqrt_r": round(res["cm6_norm"], 6),
        "op_speedup_ratio": round(res["op_speedup"], 6),
        "actual_op_speedup_ratio": round(res["actual_op_speedup"], 6),
        "cm6_giant_over_r_over_8M": round(res["cm6_giant_ratio_to_r_over_8M"], 6),
        "std_giant_over_r_over_2M": round(res["std_giant_ratio_to_r_over_2M"], 6),
        "pop_std_ops_over_sqrt_r": round(res["pop_std_norm"], 6),
        "pop_cm6_ops_over_sqrt_r": round(res["pop_cm6_norm"], 6),
        "pop_op_speedup_ratio": round(res["pop_op_speedup"], 6),
        "cm6_hits_branch_1": res["cm6_branches"][0],
        "cm6_hits_branch_lam": res["cm6_branches"][1],
        "cm6_hits_branch_lam2": res["cm6_branches"][2],
        "cm6_in_064_078_band": in_band,
        "census10_in_band": census_in_band,
        "census10_median_norm": round(statistics.median(census_norms), 6),
        "census10_mean_norm": round(statistics.mean(census_norms), 6),
        "resonant_p": res_diag["p"],
        "resonant_r": res_diag["r"],
        "resonant_cm6_ops_over_sqrt_r": round(res_diag["cm6_norm"], 6),
        "resonant_pop_cm6_ops_over_sqrt_r": round(res_diag["pop_cm6_norm"], 6),
        "resonant_exact_recoveries": res_diag["cm6_exact"],
        "violations": violations,
        "computation_ok": (
            violations == 0
            and res["std_exact"] == NUM_TARGETS
            and res["cm6_exact"] == NUM_TARGETS
            and in_band
        ),
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
