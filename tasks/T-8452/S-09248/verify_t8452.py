#!/usr/bin/env python3
"""
T-8452 Verifier: Pohlig-Hellman Prime-Power Lift Cost O(sum e_i (log N + sqrt(p_i)))
vs. Full-Group sqrt(N) BSGS on Smooth-Order Elliptic Curves (pure Python stdlib).

Curves (all inline, p == 11 mod 12 => E_{0,b}(F_p) is provably cyclic of exact order N = p + 1):
  - C1 (36.36-bit smooth): E_{0,7}(F_p), p=88162073999,
      N = 88162074000 = 2^4 * 3^3 * 5^3 * 7^2 * 11 * 13 * 233
  - C2 (41.77-bit smooth): E_{0,5}(F_p), p=3737239505999,
      N = 3737239506000 = 2^4 * 3^3 * 5^3 * 7^3 * 11 * 13 * 17 * 83
  - C3 (47.16-bit smooth): E_{0,11}(F_p), p=156867572861999,
      N = 156867572862000 = 2^4 * 3^4 * 5^3 * 7^2 * 11^2 * 13 * 17 * 739
  - C4 (46.21-bit contrast with prime q > 2^30): E_{0,7}(F_p), p=81174892856399,
      N = 81174892856400 = 2^4 * 3^3 * 5^2 * 7 * 1073741969
"""

import hashlib
import json
import math

SMOOTH_CURVES = [
    {
        "name": "c1",
        "p": 88162073999,
        "b": 7,
        "N": 88162074000,
        "G": (1, 64832723764),
        "factors": [(2, 4), (3, 3), (5, 3), (7, 2), (11, 1), (13, 1), (233, 1)],
    },
    {
        "name": "c2",
        "p": 3737239505999,
        "b": 5,
        "N": 3737239506000,
        "G": (3, 964440930352),
        "factors": [(2, 4), (3, 3), (5, 3), (7, 3), (11, 1), (13, 1), (17, 1), (83, 1)],
    },
    {
        "name": "c3",
        "p": 156867572861999,
        "b": 11,
        "N": 156867572862000,
        "G": (4, 70316941859781),
        "factors": [(2, 4), (3, 4), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1), (739, 1)],
    },
]

CONTRAST_CURVE = {
    "name": "c4",
    "p": 81174892856399,
    "b": 7,
    "N": 81174892856400,
    "G": (2, 71474130998609),
    "factors": [(2, 4), (3, 3), (5, 2), (7, 1), (1073741969, 1)],
}

TRIALS_PER_SMOOTH = 30
TRIALS_CONTRAST = 3
SEED_TAG = b"T-8452-pohlig-hellman-v1"


def is_prime_64(m):
    """Deterministic Miller-Rabin for all m < 2^64."""
    if m < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m == sp:
            return True
        if m % sp == 0:
            return False
    d = m - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % m == 0:
            continue
        x = pow(a, d, m)
        if x == 1 or x == m - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % m
            if x == m - 1:
                break
        else:
            return False
    return True


def on_curve(pt, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def ec_add(p1, p2, p):
    """Exact affine group addition/doubling on y^2 = x^3 + b (a = 0)."""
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
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, pt, p):
    """Unreduced binary double-and-add (never reduces k mod N). Returns (pt, ops)."""
    if k == 0 or pt is None:
        return None, 0
    if k < 0:
        k = -k
        pt = ec_neg(pt, p)
    res = None
    cur = pt
    ops = 0
    while k > 0:
        if k & 1:
            if res is None:
                res = cur
            else:
                res = ec_add(res, cur, p)
                ops += 1
        k >>= 1
        if k > 0:
            cur = ec_add(cur, cur, p)
            ops += 1
    return res, ops


def bsgs_prime_subgroup(base_pt, target_pt, order_q, p):
    """
    Exact Baby-Step Giant-Step in prime-order subgroup <base_pt> of order q.
    Returns (digit in [0, q-1], bsgs_adds).
    """
    if target_pt is None:
        return 0, 0
    if order_q == 2:
        # Only nonzero element is base_pt itself (0 additions needed)
        return (1 if target_pt == base_pt else None), 0

    m = math.isqrt(order_q)
    if m * m < order_q:
        m += 1

    adds = 0
    baby = {None: 0, base_pt: 1}
    cur = base_pt
    for j in range(2, m):
        cur = ec_add(cur, base_pt, p)
        adds += 1
        if cur not in baby:
            baby[cur] = j

    # Stride = [m] base_pt
    stride = ec_add(cur, base_pt, p)
    adds += 1
    neg_stride = ec_neg(stride, p)

    gamma = target_pt
    for i in range(m + 1):
        if gamma in baby:
            d = i * m + baby[gamma]
            if d < order_q:
                return d, adds
        gamma = ec_add(gamma, neg_stride, p)
        adds += 1
    return None, adds


def crt_combine(residues, moduli):
    x = 0
    prod = 1
    for r, m in zip(residues, moduli):
        inv = pow(prod, -1, m)
        t = ((r - x) % m) * inv % m
        x += prod * t
        prod *= m
    return x, prod


def pohlig_hellman(G, Q, N, factors, p):
    """
    Full Pohlig-Hellman with digit-by-digit prime-power Hensel lifting for p_i^{e_i},
    subgroup BSGS in E[p_i], and exact CRT recombination.
    Returns (k, bsgs_adds, lift_and_proj_ops).
    """
    residues = []
    moduli = []
    total_bsgs_adds = 0
    total_lift_ops = 0

    for pr, exp in factors:
        pe = pr ** exp
        cofac = N // pe
        # Project base G and target Q into the p_i^{e_i}-torsion subgroup
        G_pe, ops1 = ec_mul_unreduced(cofac, G, p)
        Q_pe, ops2 = ec_mul_unreduced(cofac, Q, p)
        total_lift_ops += ops1 + ops2

        # Generator of prime-order-p_i subgroup: gamma = [p_i^{e_i - 1}] G_pe
        gamma, ops3 = ec_mul_unreduced(pr ** (exp - 1), G_pe, p)
        total_lift_ops += ops3

        x_pe = 0
        pr_pow = 1
        cur_Q = Q_pe
        cur_G_pow = G_pe  # equals [pr^j] G_pe

        for j in range(exp):
            # Target in prime-order subgroup: h_j = [p_i^{e_i - 1 - j}] cur_Q
            shift_exp = pr ** (exp - 1 - j)
            h_j, ops_h = ec_mul_unreduced(shift_exp, cur_Q, p)
            total_lift_ops += ops_h

            d_j, b_adds = bsgs_prime_subgroup(gamma, h_j, pr, p)
            total_bsgs_adds += b_adds
            if d_j is None:
                return None, total_bsgs_adds, total_lift_ops

            x_pe += d_j * pr_pow
            if j + 1 < exp:
                if d_j != 0:
                    sub_pt, ops_sub = ec_mul_unreduced(d_j, cur_G_pow, p)
                    total_lift_ops += ops_sub
                    cur_Q = ec_add(cur_Q, ec_neg(sub_pt, p), p)
                    total_lift_ops += 1
                cur_G_pow, ops_step = ec_mul_unreduced(pr, cur_G_pow, p)
                total_lift_ops += ops_step
            pr_pow *= pr

        residues.append(x_pe)
        moduli.append(pe)

    k_rec, m_prod = crt_combine(residues, moduli)
    if m_prod != N:
        return None, total_bsgs_adds, total_lift_ops
    return k_rec, total_bsgs_adds, total_lift_ops


def generate_scalars(count, N, tag):
    out = []
    ctr = 0
    while len(out) < count:
        h = hashlib.sha256(tag + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        k = int.from_bytes(h[:8], "big") % N
        if 1 <= k < N:
            out.append(k)
    return out


def certify_curve(cfg):
    p = cfg["p"]
    b = cfg["b"]
    N = cfg["N"]
    G = cfg["G"]
    factors = cfg["factors"]

    p_prime = is_prime_64(p)
    supersingular_cyclic_mod12 = (p % 12 == 11) and (N == p + 1)
    prod = 1
    primes_ok = True
    for pr, e in factors:
        if not is_prime_64(pr) or e < 1:
            primes_ok = False
        prod *= pr ** e
    fac_ok = primes_ok and (prod == N)
    g_on = on_curve(G, b, p)
    nG, _ = ec_mul_unreduced(N, G, p)
    nm1G, _ = ec_mul_unreduced(N - 1, G, p)
    exact_order_ok = (nG is None) and (nm1G == ec_neg(G, p))
    for pr, _ in factors:
        sub, _ = ec_mul_unreduced(N // pr, G, p)
        if sub is None:
            exact_order_ok = False
    return p_prime and supersingular_cyclic_mod12 and fac_ok and g_on and exact_order_ok


def main():
    violations = 0
    out = {"task": "T-8452"}

    total_smooth_trials = 0
    total_smooth_solved = 0
    all_smooth_under_3x = True
    all_smooth_speedup_gt_1000 = True
    has_exp_ge_3 = False

    for cfg in SMOOTH_CURVES:
        name = cfg["name"]
        p = cfg["p"]
        b = cfg["b"]
        N = cfg["N"]
        G = cfg["G"]
        factors = cfg["factors"]

        cert_ok = certify_curve(cfg)
        if not cert_ok:
            violations += 1

        max_pr = max(pr for pr, _ in factors)
        max_exp = max(e for _, e in factors)
        if max_exp >= 3:
            has_exp_ge_3 = True
        log2_n = math.log2(N)
        if not (36.0 <= log2_n <= 48.0 and max_pr <= 10000):
            violations += 1

        sum_e_sqrt_p = sum(e * math.sqrt(pr) for pr, e in factors)
        sqrt_N = math.sqrt(N)

        scalars = generate_scalars(TRIALS_PER_SMOOTH, N, SEED_TAG + name.encode())
        solved = 0
        bsgs_list = []
        lift_list = []
        tot_list = []

        for k_true in scalars:
            total_smooth_trials += 1
            Q, _ = ec_mul_unreduced(k_true, G, p)
            k_rec, bsgs_adds, lift_ops = pohlig_hellman(G, Q, N, factors, p)
            check_Q, _ = ec_mul_unreduced(k_rec if k_rec is not None else 0, G, p)
            if k_rec == k_true and check_Q == Q and on_curve(Q, b, p):
                solved += 1
                total_smooth_solved += 1
            else:
                violations += 1
            bsgs_list.append(bsgs_adds)
            lift_list.append(lift_ops)
            tot_list.append(bsgs_adds + lift_ops)

        mean_bsgs = sum(bsgs_list) / TRIALS_PER_SMOOTH
        max_bsgs = max(bsgs_list)
        mean_lift = sum(lift_list) / TRIALS_PER_SMOOTH
        mean_tot = sum(tot_list) / TRIALS_PER_SMOOTH
        bsgs_over_theory = max_bsgs / sum_e_sqrt_p
        bsgs_speedup_vs_sqrtN = sqrt_N / mean_bsgs
        tot_speedup_vs_sqrtN = sqrt_N / mean_tot

        if max_bsgs >= 3.0 * sum_e_sqrt_p:
            all_smooth_under_3x = False
            violations += 1
        if bsgs_speedup_vs_sqrtN <= 1000.0:
            all_smooth_speedup_gt_1000 = False
            violations += 1

        out[f"{name}_p"] = p
        out[f"{name}_b"] = b
        out[f"{name}_N"] = N
        out[f"{name}_log2_N"] = round(log2_n, 4)
        out[f"{name}_p_max"] = max_pr
        out[f"{name}_max_exp"] = max_exp
        out[f"{name}_certified"] = cert_ok
        out[f"{name}_trials"] = TRIALS_PER_SMOOTH
        out[f"{name}_solved"] = solved
        out[f"{name}_sum_e_sqrt_p"] = round(sum_e_sqrt_p, 4)
        out[f"{name}_sqrt_N"] = round(sqrt_N, 2)
        out[f"{name}_mean_bsgs_adds"] = round(mean_bsgs, 2)
        out[f"{name}_max_bsgs_adds"] = max_bsgs
        out[f"{name}_max_bsgs_over_sum_esqrt"] = round(bsgs_over_theory, 4)
        out[f"{name}_mean_lift_ops"] = round(mean_lift, 2)
        out[f"{name}_mean_total_ph_ops"] = round(mean_tot, 2)
        out[f"{name}_bsgs_speedup_vs_sqrtN"] = round(bsgs_speedup_vs_sqrtN, 2)
        out[f"{name}_tot_speedup_vs_sqrtN"] = round(tot_speedup_vs_sqrtN, 2)

    # Contrast curve C4 with single prime factor q = 1073741969 > 2^30
    c4 = CONTRAST_CURVE
    c4_cert = certify_curve(c4)
    if not c4_cert:
        violations += 1
    q_big = c4["factors"][-1][0]
    c4_sqrt_q = math.sqrt(q_big)
    c4_scalars = generate_scalars(TRIALS_CONTRAST, c4["N"], SEED_TAG + b"c4")
    c4_solved = 0
    c4_bsgs_list = []
    c4_tot_list = []
    for k_true in c4_scalars:
        Q, _ = ec_mul_unreduced(k_true, c4["G"], c4["p"])
        k_rec, bsgs_adds, lift_ops = pohlig_hellman(c4["G"], Q, c4["N"], c4["factors"], c4["p"])
        check_Q, _ = ec_mul_unreduced(k_rec if k_rec is not None else 0, c4["G"], c4["p"])
        if k_rec == k_true and check_Q == Q:
            c4_solved += 1
        else:
            violations += 1
        c4_bsgs_list.append(bsgs_adds)
        c4_tot_list.append(bsgs_adds + lift_ops)

    c4_mean_bsgs = sum(c4_bsgs_list) / TRIALS_CONTRAST
    c4_min_bsgs = min(c4_bsgs_list)
    c4_blowup_vs_c3 = c4_mean_bsgs / out["c3_mean_bsgs_adds"]
    if c4_min_bsgs < c4_sqrt_q:
        violations += 1

    out["c4_p"] = c4["p"]
    out["c4_N"] = c4["N"]
    out["c4_log2_N"] = round(math.log2(c4["N"]), 4)
    out["c4_q_big"] = q_big
    out["c4_q_gt_2_30"] = (q_big > (1 << 30))
    out["c4_sqrt_q"] = round(c4_sqrt_q, 2)
    out["c4_certified"] = c4_cert
    out["c4_trials"] = TRIALS_CONTRAST
    out["c4_solved"] = c4_solved
    out["c4_mean_bsgs_adds"] = round(c4_mean_bsgs, 2)
    out["c4_min_bsgs_adds"] = c4_min_bsgs
    out["c4_bsgs_over_sqrt_q"] = round(c4_mean_bsgs / c4_sqrt_q, 4)
    out["c4_blowup_vs_c3_bsgs"] = round(c4_blowup_vs_c3, 2)

    out["has_exp_ge_3"] = has_exp_ge_3
    out["total_smooth_trials"] = total_smooth_trials
    out["total_smooth_solved"] = total_smooth_solved
    out["all_smooth_under_3x"] = all_smooth_under_3x
    out["all_smooth_speedup_gt_1000"] = all_smooth_speedup_gt_1000
    out["violations"] = violations
    out["hypothesis_supported"] = (
        violations == 0
        and has_exp_ge_3
        and total_smooth_solved == total_smooth_trials
        and all_smooth_under_3x
        and all_smooth_speedup_gt_1000
        and c4_solved == TRIALS_CONTRAST
        and c4_min_bsgs >= c4_sqrt_q
    )

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
