#!/usr/bin/env python3
"""
T-9415 (Wave R1071 on T-0001): Analyze BSGS solve time vs. curve invariants.

Pure-stdlib, deterministic (SEED=9414), unreduced scalar multiplication
([r]P=O and [n_rec]P==Q), flat timing-free ECDLP_RESULT_JSON on final stdout
line (wall-clock timing analysis emitted on stderr only).

Evaluates:
  - Dataset A (100 curves): 128..160-bit ordinary curves with certified
    14..16-bit prime subgroups r | #E(F_p) (exact SEED=9414 Wave R1071 set),
    plus 5-target curve-averaged BSGS (500 blind solves total) to suppress
    single-target uniform U[1,2] sampling variance.
  - Dataset B (40 curves): 14..18-bit generic prime-order curves (r ~ p,
    cofactor 1), testing the full prime-order regime where sqrt(r)/p ~ p^(-1/2).

Computes exact Spearman rank correlation coefficients rho_s (mid-rank ties)
and two-sided p-values for raw BSGS ops, deterministic field-weighted cost
(ops * p_bits^2), and normalized BSGS work (ops / sqrt(r)) against:
  - j-invariant (j / p)
  - discriminant (Delta / p)
  - ratio sqrt(r) / p (monotonically rank-identical to log2(sqrt(r) / p))
  - baseline sqrt(r)
and renders deterministic ASCII scatter plots.
"""

import json
import math
import random
import sys
import time


SEED = 9414
NUM_128_160 = 100
NUM_PRIME_ORDER = 40
MULTI_TARGET_K = 5

HEEGNER_CM = [
    (-7, -3375),
    (-8, 8000),
    (-11, -32768),
    (-19, -884736),
    (-43, -884736000),
    (-67, -147197952000),
    (-163, -262537412640768000),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if a % n == 0:
            continue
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    """Unreduced double-and-add scalar multiplication (never k %= r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def disc_and_j(a: int, b: int, p: int):
    d4 = (4 * pow(a, 3, p) + 27 * b * b) % p
    delta = (-16 * d4) % p
    j = (1728 * 4 * pow(a, 3, p) * pow(d4, -1, p)) % p
    return delta, j


def find_point(a: int, b: int, p: int, start_x: int = 1):
    for x in range(start_x, start_x + 500):
        y = mod_sqrt((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no point found")


def find_non_square(p: int) -> int:
    for d in range(2, 1000):
        if pow(d, (p - 1) // 2, p) == p - 1:
            return d
    raise RuntimeError("no non-square found")


def velu2_step(a: int, b: int, N: int, p: int):
    if N % 2 != 0:
        return a, b
    cof = N
    while cof % 2 == 0:
        cof //= 2
    for x in range(1, 200):
        y = mod_sqrt((x * x * x + a * x + b) % p, p)
        if y is None or y == 0:
            continue
        Q = ec_mul(cof, (x, y), a, p)
        if Q is None:
            continue
        while True:
            Q2 = ec_add(Q, Q, a, p)
            if Q2 is None:
                break
            Q = Q2
        if Q[1] == 0:
            x0 = Q[0]
            t = (3 * x0 * x0 + a) % p
            if t != 0:
                a_p = (a - 5 * t) % p
                b_p = (b - 7 * x0 * t) % p
                if (4 * pow(a_p, 3, p) + 27 * b_p * b_p) % p != 0:
                    return a_p, b_p
    return a, b


def generate_128_160_instance(idx: int, rng: random.Random, used_p: set, used_j: set):
    D, j_D = HEEGNER_CM[idx % len(HEEGNER_CM)]
    target_bits = 128 + (idx % 33)
    r_bits = 14 + (idx % 3)
    while True:
        cand_r = rng.randrange(1 << (r_bits - 1), 1 << r_bits) | 1
        if is_prime(cand_r) and pow(D % cand_r, (cand_r - 1) // 2, cand_r) == 1:
            r = cand_r
            break
    sqD = mod_sqrt(D % r, r)
    absD = -D
    y_lo = math.isqrt((1 << (target_bits + 1)) // absD)
    y_hi = math.isqrt(((1 << (target_bits + 2)) - 1) // absD)

    for _ in range(5000):
        y = rng.randrange(max(3, y_lo), max(y_lo + 1000, y_hi))
        if y % r == 0:
            continue
        if absD % 2 == 1 and y % 2 == 1:
            y += 1
        t0 = (2 + y * sqD) % r
        if t0 % 2 == 1:
            t0 += r
        k_mul = rng.randrange(0, 8) * 2
        t = t0 + k_mul * r
        num = t * t + absD * y * y
        if num % 4 != 0:
            continue
        p = num // 4
        if p.bit_length() != target_bits or p in used_p or not is_prime(p):
            continue
        N = p + 1 - t
        if N % r != 0:
            continue
        j_mod = j_D % p
        if j_mod in (0, 1728 % p):
            continue
        k0 = (j_mod * pow((1728 - j_mod) % p, -1, p)) % p
        a = (3 * k0) % p
        b = (2 * k0) % p
        G = find_point(a, b, p)
        if ec_mul(N, G, a, p) is not None:
            d_ns = find_non_square(p)
            a = (a * d_ns * d_ns) % p
            b = (b * d_ns * d_ns * d_ns) % p
            G = find_point(a, b, p)
            if ec_mul(N, G, a, p) is not None:
                continue
        if idx >= len(HEEGNER_CM) and N % 2 == 0:
            a2, b2 = velu2_step(a, b, N, p)
            _, j2 = disc_and_j(a2, b2, p)
            if j2 not in used_j:
                a, b = a2, b2
                G = find_point(a, b, p)
                if ec_mul(N, G, a, p) is not None:
                    continue
        cof = N // r
        P = None
        for sx in range(1, 200):
            cand = find_point(a, b, p, sx)
            Pt = ec_mul(cof, cand, a, p)
            if Pt is not None and ec_mul(r, Pt, a, p) is None:
                P = Pt
                break
        if P is None:
            continue
        delta, j_final = disc_and_j(a, b, p)
        if delta == 0:
            continue
        used_p.add(p)
        used_j.add(j_final)
        return {
            "regime": "subgroup_128_160",
            "D": D,
            "p": p,
            "p_bits": p.bit_length(),
            "a": a,
            "b": b,
            "r": r,
            "P": P,
            "delta": delta,
            "j": j_final,
        }
    raise RuntimeError(f"failed 128-160 instance {idx}")


def bsgs_find_prime_order(a: int, b: int, p: int):
    P = find_point(a, b, p, 1)
    B = 2 * math.isqrt(p) + 2
    m = math.isqrt(2 * B) + 1
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)
    step = ec_mul(m, P, a, p)
    low = p + 1 - B
    cur = ec_mul(low, P, a, p)
    for i in range((2 * B) // m + 3):
        nc = ec_neg(cur, p)
        if nc in baby:
            cand = low + i * m + baby[nc]
            if abs(cand - (p + 1)) <= 2 * math.isqrt(p) and cand != p and is_prime(cand):
                if ec_mul(cand, P, a, p) is None:
                    P2 = find_point(a, b, p, P[0] + 1)
                    if ec_mul(cand, P2, a, p) is None:
                        return cand, P
        cur = ec_add(cur, step, a, p)
    return None, None


def generate_prime_order_generic_curves(rng: random.Random, count: int):
    """Certify generic prime-order curves (r ~ p, cofactor 1) across 14..18-bit primes."""
    curves = []
    # Span 14..18-bit primes cleanly so sqrt(r)/p varies across ~4x (2 octaves)
    targets = [int(10000 * (25.0 ** (i / max(1, count - 1)))) for i in range(count)]
    used_p = set()
    for p_start in targets:
        p = p_start | 1
        found = False
        while not found:
            if p not in used_p and is_prime(p):
                a = rng.randrange(1, p)
                for b_off in range(1, 300):
                    b = (b_off * 7 + 3) % p
                    if b == 0 or (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                        continue
                    delta, jv = disc_and_j(a, b, p)
                    if jv in (0, 1728 % p):
                        continue
                    r, P = bsgs_find_prime_order(a, b, p)
                    if r is not None:
                        used_p.add(p)
                        curves.append({
                            "regime": "prime_order_14_18",
                            "D": 0,
                            "p": p,
                            "p_bits": p.bit_length(),
                            "a": a,
                            "b": b,
                            "r": r,
                            "P": P,
                            "delta": delta,
                            "j": jv,
                        })
                        found = True
                        break
            p += 2
    return curves


def bsgs_solve(P, Q, a: int, p: int, r: int):
    """Genuine blind Baby-Step Giant-Step (M = ceil(sqrt(r)))."""
    M = math.isqrt(r)
    if M * M < r:
        M += 1
    table = {}
    cur = None
    ops = 0
    for j in range(M):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, P, a, p)
        ops += 1
    giant = ec_neg(cur, p)
    gamma = Q
    for i in range(M + 1):
        if gamma in table:
            return i * M + table[gamma], ops
        gamma = ec_add(gamma, giant, a, p)
        ops += 1
    return None, ops


def ranks_avg_ties(vals):
    n = len(vals)
    order = sorted(range(n), key=lambda i: vals[i])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and vals[order[j + 1]] == vals[order[i]]:
            j += 1
        avg_r = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg_r
        i = j + 1
    return ranks


def pearson_r_and_p(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    r = num / (dx * dy) if dx > 0 and dy > 0 else 0.0
    if abs(r) >= 1.0 - 1e-12:
        p_val = 0.0
    else:
        z = 0.5 * math.log((1.0 + r) / (1.0 - r)) * math.sqrt(max(1, n - 3))
        p_val = math.erfc(abs(z) / math.sqrt(2.0))
    return r, p_val


def spearman_rho_and_p(xs, ys):
    return pearson_r_and_p(ranks_avg_ties(xs), ranks_avg_ties(ys))


def ascii_scatter(xs, ys, title: str, xlabel: str, ylabel: str, width: int = 44, height: int = 10):
    xmin, xmax = min(xs), max(xs)
    ymin, ymax = min(ys), max(ys)
    if xmax == xmin:
        xmax = xmin + 1.0
    if ymax == ymin:
        ymax = ymin + 1.0
    grid = [[0] * width for _ in range(height)]
    for x, y in zip(xs, ys):
        col = int((x - xmin) / (xmax - xmin) * (width - 1) + 0.5)
        row = int((ymax - y) / (ymax - ymin) * (height - 1) + 0.5)
        col = max(0, min(width - 1, col))
        row = max(0, min(height - 1, row))
        grid[row][col] += 1

    lines = [f"Plot: {title} (n={len(xs)})"]
    for r_idx, row in enumerate(grid):
        yv = ymax - (ymax - ymin) * r_idx / (height - 1)
        chars = []
        for cnt in row:
            if cnt == 0:
                chars.append(" ")
            elif cnt == 1:
                chars.append(".")
            elif cnt <= 3:
                chars.append("*")
            else:
                chars.append("#")
        lines.append(f"{yv:7.2f} |{''.join(chars)}|")
    lines.append(f"        +{'-' * width}+")
    lines.append(f"        {xmin:<12.3f}{xlabel:^{width - 24}}{xmax:>12.3f}")
    lines.append(f"        y = {ylabel}  (legend: .=1, *=2-3, #>=4 pts)")
    return "\n".join(lines)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    used_p = set()
    used_j = set()
    curves_a = [generate_128_160_instance(i, rng, used_p, used_j) for i in range(NUM_128_160)]
    curves_b = generate_prime_order_generic_curves(rng, NUM_PRIME_ORDER)

    # Solve single-target BSGS on all 140 curves + measure wall-clock ms (stderr only)
    rows_a = []
    wall_ms_a = []
    for c in curves_a:
        p, a, r, P = c["p"], c["a"], c["r"], c["P"]
        n_true = rng.randrange(2, r - 1)
        Q = ec_mul(n_true, P, a, p)
        ts = time.perf_counter()
        n_rec, ops = bsgs_solve(P, Q, a, p, r)
        dt_ms = (time.perf_counter() - ts) * 1000.0
        wall_ms_a.append(dt_ms)
        if n_rec != n_true or ec_mul(n_rec, P, a, p) != Q:
            violations += 1
        sqrt_r = math.sqrt(r)
        # Multi-target 5-solve curve average (1 canonical + 4 extra blind targets)
        ops_list = [ops]
        for _ in range(MULTI_TARGET_K - 1):
            nt = rng.randrange(2, r - 1)
            Qt = ec_mul(nt, P, a, p)
            nr, op_k = bsgs_solve(P, Qt, a, p, r)
            if nr != nt or ec_mul(nr, P, a, p) != Qt:
                violations += 1
            ops_list.append(op_k)
        mean_ops_k = sum(ops_list) / MULTI_TARGET_K
        rows_a.append({
            "p": p,
            "p_bits": c["p_bits"],
            "r": r,
            "sqrt_r": sqrt_r,
            "j_frac": c["j"] / p,
            "delta_frac": c["delta"] / p,
            "log2_sqrtr_over_p": 0.5 * math.log2(r) - math.log2(p),
            "ops": ops,
            "norm_ops": ops / sqrt_r,
            "field_work": ops * (c["p_bits"] ** 2),
            "mean5_norm_ops": mean_ops_k / sqrt_r,
        })

    rows_b = []
    wall_ms_b = []
    for c in curves_b:
        p, a, r, P = c["p"], c["a"], c["r"], c["P"]
        n_true = rng.randrange(2, r - 1)
        Q = ec_mul(n_true, P, a, p)
        ts = time.perf_counter()
        n_rec, ops = bsgs_solve(P, Q, a, p, r)
        dt_ms = (time.perf_counter() - ts) * 1000.0
        wall_ms_b.append(dt_ms)
        if n_rec != n_true or ec_mul(n_rec, P, a, p) != Q:
            violations += 1
        sqrt_r = math.sqrt(r)
        rows_b.append({
            "p": p,
            "p_bits": c["p_bits"],
            "r": r,
            "sqrt_r": sqrt_r,
            "j_frac": c["j"] / p,
            "delta_frac": c["delta"] / p,
            "log2_sqrtr_over_p": 0.5 * math.log2(r) - math.log2(p),
            "ops": ops,
            "norm_ops": ops / sqrt_r,
            "field_work": ops * (c["p_bits"] ** 2),
        })

    rows_all = rows_a + rows_b

    # Compute exact Spearman correlations
    def stats_pack(rows, prefix: str):
        j_v = [x["j_frac"] for x in rows]
        d_v = [x["delta_frac"] for x in rows]
        srp_v = [x["log2_sqrtr_over_p"] for x in rows]
        sr_v = [x["sqrt_r"] for x in rows]
        ops_v = [x["ops"] for x in rows]
        nops_v = [x["norm_ops"] for x in rows]
        fw_v = [x["field_work"] for x in rows]

        out = {}
        pairs = [
            ("raw_vs_sqrtr", ops_v, sr_v),
            ("raw_vs_j", ops_v, j_v),
            ("raw_vs_delta", ops_v, d_v),
            ("raw_vs_sqrtr_over_p", ops_v, srp_v),
            ("field_work_vs_sqrtr_over_p", fw_v, srp_v),
            ("norm_vs_j", nops_v, j_v),
            ("norm_vs_delta", nops_v, d_v),
            ("norm_vs_sqrtr_over_p", nops_v, srp_v),
        ]
        for label, ys, xs in pairs:
            rho, pv = spearman_rho_and_p(xs, ys)
            out[f"{prefix}_rho_{label}"] = round(rho, 6)
            out[f"{prefix}_p_{label}"] = round(pv, 6)
        return out

    sa = stats_pack(rows_a, "sub128")
    sb = stats_pack(rows_b, "po14")
    sp = stats_pack(rows_all, "pooled")

    # Multi-target 5-solve curve-averaged Spearman on Dataset A
    m5_v = [x["mean5_norm_ops"] for x in rows_a]
    rho_m5_j, p_m5_j = spearman_rho_and_p([x["j_frac"] for x in rows_a], m5_v)
    rho_m5_d, p_m5_d = spearman_rho_and_p([x["delta_frac"] for x in rows_a], m5_v)
    rho_m5_srp, p_m5_srp = spearman_rho_and_p([x["log2_sqrtr_over_p"] for x in rows_a], m5_v)

    # Check if any beyond-baseline normalized invariant correlation is significant at alpha=0.05
    beyond_baseline_pvals = [
        sa["sub128_p_norm_vs_j"], sa["sub128_p_norm_vs_delta"], sa["sub128_p_norm_vs_sqrtr_over_p"],
        sb["po14_p_norm_vs_j"], sb["po14_p_norm_vs_delta"], sb["po14_p_norm_vs_sqrtr_over_p"],
        sp["pooled_p_norm_vs_j"], sp["pooled_p_norm_vs_delta"], sp["pooled_p_norm_vs_sqrtr_over_p"],
        p_m5_j, p_m5_d, p_m5_srp,
    ]
    significant_beyond_baseline_count = sum(1 for pv in beyond_baseline_pvals if pv < 0.05)
    bonf_alpha = 0.05 / len(beyond_baseline_pvals)
    bonferroni_significant_count = sum(1 for pv in beyond_baseline_pvals if pv < bonf_alpha)

    # Wall-clock timing correlations (stderr ONLY, never in ECDLP_RESULT_JSON)
    w_rho_sr_a, w_p_sr_a = spearman_rho_and_p([x["sqrt_r"] for x in rows_a], wall_ms_a)
    w_rho_j_a, w_p_j_a = spearman_rho_and_p([x["j_frac"] for x in rows_a], [w / x["sqrt_r"] for w, x in zip(wall_ms_a, rows_a)])
    w_rho_d_a, w_p_d_a = spearman_rho_and_p([x["delta_frac"] for x in rows_a], [w / x["sqrt_r"] for w, x in zip(wall_ms_a, rows_a)])
    w_rho_srp_a, w_p_srp_a = spearman_rho_and_p([x["log2_sqrtr_over_p"] for x in rows_a], [w / x["sqrt_r"] for w, x in zip(wall_ms_a, rows_a)])
    w_rho_sr_b, w_p_sr_b = spearman_rho_and_p([x["sqrt_r"] for x in rows_b], wall_ms_b)

    print("T-9415: BSGS Solve Work vs. Curve Invariants (Wave R1071 on T-0001)")
    print(f"Dataset A (128-160b subgroup): n={len(rows_a)}, distinct_j={len(used_j)}, 5-target solves={len(rows_a)*MULTI_TARGET_K}")
    print(f"Dataset B (14-18b prime-order): n={len(rows_b)}, total_blind_BSGS_solves={len(rows_a)*MULTI_TARGET_K + len(rows_b)}, violations={violations}")
    print("\n--- Spearman Rank Correlations (rho_s, two-sided p) ---")
    print(f"  [128-160b subgroup, n=100]")
    print(f"    raw_ops    vs sqrt(r)        : rho={sa['sub128_rho_raw_vs_sqrtr']:+.4f} (p={sa['sub128_p_raw_vs_sqrtr']:.4g})  [baseline Omega(sqrt(r))]")
    print(f"    raw_ops    vs sqrt(r)/p      : rho={sa['sub128_rho_raw_vs_sqrtr_over_p']:+.4f} (p={sa['sub128_p_raw_vs_sqrtr_over_p']:.4g})")
    print(f"    ops*b^2    vs sqrt(r)/p      : rho={sa['sub128_rho_field_work_vs_sqrtr_over_p']:+.4f} (p={sa['sub128_p_field_work_vs_sqrtr_over_p']:.4g})  [field-width effect]")
    print(f"    norm_ops   vs j/p            : rho={sa['sub128_rho_norm_vs_j']:+.4f} (p={sa['sub128_p_norm_vs_j']:.4g})")
    print(f"    norm_ops   vs Delta/p        : rho={sa['sub128_rho_norm_vs_delta']:+.4f} (p={sa['sub128_p_norm_vs_delta']:.4g})")
    print(f"    norm_ops   vs sqrt(r)/p      : rho={sa['sub128_rho_norm_vs_sqrtr_over_p']:+.4f} (p={sa['sub128_p_norm_vs_sqrtr_over_p']:.4g})")
    print(f"    mean5_norm vs j/p            : rho={rho_m5_j:+.4f} (p={p_m5_j:.4g})")
    print(f"    mean5_norm vs Delta/p        : rho={rho_m5_d:+.4f} (p={p_m5_d:.4g})")
    print(f"    mean5_norm vs sqrt(r)/p      : rho={rho_m5_srp:+.4f} (p={p_m5_srp:.4g})")
    print(f"  [14-18b prime-order, n=40]")
    print(f"    raw_ops    vs sqrt(r)        : rho={sb['po14_rho_raw_vs_sqrtr']:+.4f} (p={sb['po14_p_raw_vs_sqrtr']:.4g})  [baseline Omega(sqrt(r))]")
    print(f"    raw_ops    vs sqrt(r)/p      : rho={sb['po14_rho_raw_vs_sqrtr_over_p']:+.4f} (p={sb['po14_p_raw_vs_sqrtr_over_p']:.4g})  [trivial sqrt(r)/p ~ 1/sqrt(r)]")
    print(f"    norm_ops   vs j/p            : rho={sb['po14_rho_norm_vs_j']:+.4f} (p={sb['po14_p_norm_vs_j']:.4g})")
    print(f"    norm_ops   vs Delta/p        : rho={sb['po14_rho_norm_vs_delta']:+.4f} (p={sb['po14_p_norm_vs_delta']:.4g})")
    print(f"    norm_ops   vs sqrt(r)/p      : rho={sb['po14_rho_norm_vs_sqrtr_over_p']:+.4f} (p={sb['po14_p_norm_vs_sqrtr_over_p']:.4g})")
    print(f"  [Pooled, n=140]")
    print(f"    raw_ops    vs sqrt(r)        : rho={sp['pooled_rho_raw_vs_sqrtr']:+.4f} (p={sp['pooled_p_raw_vs_sqrtr']:.4g})")
    print(f"    norm_ops   vs j/p            : rho={sp['pooled_rho_norm_vs_j']:+.4f} (p={sp['pooled_p_norm_vs_j']:.4g})")
    print(f"    norm_ops   vs Delta/p        : rho={sp['pooled_rho_norm_vs_delta']:+.4f} (p={sp['pooled_p_norm_vs_delta']:.4g})")
    print(f"    norm_ops   vs sqrt(r)/p      : rho={sp['pooled_rho_norm_vs_sqrtr_over_p']:+.4f} (p={sp['pooled_p_norm_vs_sqrtr_over_p']:.4g})")
    print(f"  Significant beyond-baseline correlations: nominal(p<0.05)={significant_beyond_baseline_count}/{len(beyond_baseline_pvals)}, "
          f"Bonferroni(p<{bonf_alpha:.5f})={bonferroni_significant_count}/{len(beyond_baseline_pvals)}")

    print("\n" + ascii_scatter([x["sqrt_r"] for x in rows_all], [x["ops"] for x in rows_all],
                               "Raw BSGS ops vs sqrt(r) [Pooled]", "sqrt(r)", "BSGS ops"))
    print("\n" + ascii_scatter([x["j_frac"] for x in rows_all], [x["norm_ops"] for x in rows_all],
                               "Normalized BSGS ops/sqrt(r) vs j/p [Pooled]", "j/p", "ops/sqrt(r)"))
    print("\n" + ascii_scatter([x["delta_frac"] for x in rows_all], [x["norm_ops"] for x in rows_all],
                               "Normalized BSGS ops/sqrt(r) vs Delta/p [Pooled]", "Delta/p", "ops/sqrt(r)"))
    print("\n" + ascii_scatter([x["log2_sqrtr_over_p"] for x in rows_a], [x["norm_ops"] for x in rows_a],
                               "Normalized BSGS ops/sqrt(r) vs log2(sqrt(r)/p) [128-160b]", "log2(sqrt(r)/p)", "ops/sqrt(r)"))

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)
    print(f"[stderr] wall_ms_128b: mean={sum(wall_ms_a)/len(wall_ms_a):.3f}ms, rho(wall,sqrt_r)={w_rho_sr_a:+.4f} (p={w_p_sr_a:.4g}), "
          f"rho(wall/sqrt_r, j/p)={w_rho_j_a:+.4f} (p={w_p_j_a:.4g}), "
          f"rho(wall/sqrt_r, Delta/p)={w_rho_d_a:+.4f} (p={w_p_d_a:.4g}), "
          f"rho(wall/sqrt_r, sqrt_r/p)={w_rho_srp_a:+.4f} (p={w_p_srp_a:.4g})", file=sys.stderr)
    print(f"[stderr] wall_ms_po14b: mean={sum(wall_ms_b)/len(wall_ms_b):.3f}ms, rho(wall,sqrt_r)={w_rho_sr_b:+.4f} (p={w_p_sr_b:.4g})", file=sys.stderr)

    result = {
        "task": "T-9415",
        "seed": SEED,
        "curves_subgroup_128_160": len(rows_a),
        "curves_prime_order_14_18": len(rows_b),
        "curves_total": len(rows_all),
        "distinct_j_128_160": len(used_j),
        "multi_target_k": MULTI_TARGET_K,
        "total_bsgs_solves_verified": len(rows_a) * MULTI_TARGET_K + len(rows_b),
        "mean_norm_ops_sub128": round(sum(x["norm_ops"] for x in rows_a) / len(rows_a), 6),
        "mean_norm_ops_po14": round(sum(x["norm_ops"] for x in rows_b) / len(rows_b), 6),
        "mean_norm_ops_pooled": round(sum(x["norm_ops"] for x in rows_all) / len(rows_all), 6),
        "mean5_norm_ops_sub128": round(sum(m5_v) / len(m5_v), 6),
        "sub128_rho_mean5_norm_vs_j": round(rho_m5_j, 6),
        "sub128_p_mean5_norm_vs_j": round(p_m5_j, 6),
        "sub128_rho_mean5_norm_vs_delta": round(rho_m5_d, 6),
        "sub128_p_mean5_norm_vs_delta": round(p_m5_d, 6),
        "sub128_rho_mean5_norm_vs_sqrtr_over_p": round(rho_m5_srp, 6),
        "sub128_p_mean5_norm_vs_sqrtr_over_p": round(p_m5_srp, 6),
        "beyond_baseline_tests_total": len(beyond_baseline_pvals),
        "significant_beyond_baseline_count": significant_beyond_baseline_count,
        "bonferroni_significant_count": bonferroni_significant_count,
        "min_beyond_baseline_p": round(min(beyond_baseline_pvals), 6),
        "violations": violations,
    }
    result.update(sa)
    result.update(sb)
    result.update(sp)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
