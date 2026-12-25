#!/usr/bin/env python3
"""
T-9402: Falsifiable test of Semaev S_3 3-term factor-base relation yield
vs uniform random expectation on certified prime-order elliptic curves E/F_p.

Pure-stdlib, deterministic (SEED=9402), unreduced scalar multiplication ([r]G=O),
flat timing-free ECDLP_RESULT_JSON output on final stdout line.
"""

import json
import math
import random
import sys
import time

SEED = 9402
PRIMES = [1009, 1499, 2003, 2503, 3001, 3511, 4001, 5003, 5501, 6007, 7001, 8009]
J0_CANDIDATE_PRIMES = {1009, 3001, 3511, 6007}
N_RAND = 30


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre(val: int, p: int) -> int:
    v = val % p
    if v == 0:
        return 0
    r = pow(v, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def tonelli_shanks(n: int, p: int) -> int:
    """Return square root r of n mod odd prime p (assumes legendre(n, p) == 1)."""
    n %= p
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        assert (r * r) % p == n
        return r
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    assert (r * r) % p == n
    return r


def ec_is_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Unreduced double-and-add scalar multiplication (never reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def semaev_s3(x1: int, x2: int, x3: int, a: int, b: int, p: int) -> int:
    """Exact third Semaev summation polynomial S_3(x1, x2, x3) mod p for y^2 = x^3 + ax + b."""
    dx = (x1 - x2) % p
    sx = (x1 + x2) % p
    px = (x1 * x2) % p
    c2 = (dx * dx) % p
    c1 = (-2 * (sx * (px + a) + 2 * b)) % p
    c0 = ((px - a) * (px - a) - 4 * b * sx) % p
    return (c2 * x3 * x3 + c1 * x3 + c0) % p


def count_curve_order(a: int, b: int, p: int) -> int:
    total = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += 1 + legendre(rhs, p)
    return total


def find_certified_curve(p: int, prefer_j0: bool):
    assert is_prime(p) and p > 3
    search_a = [0, 1] if (prefer_j0 and p % 3 == 1) else [1]
    for a in search_a:
        is_j0 = (a == 0)
        seen_sextic = set()
        for b in range(1, p):
            if is_j0:
                cls = pow(b, (p - 1) // 6, p)
                if cls in seen_sextic:
                    if len(seen_sextic) == 6:
                        break
                    continue
                seen_sextic.add(cls)
            disc = (-16 * (4 * a * a * a + 27 * b * b)) % p
            if disc == 0:
                continue
            if not is_j0:
                j_inv = (1728 * 4 * a * a * a * pow((4 * a * a * a + 27 * b * b) % p, -1, p)) % p
                if j_inv in (0, 1728 % p):
                    continue
            else:
                j_inv = 0
            r = count_curve_order(a, b, p)
            if r == p or not is_prime(r):
                continue
            # Hasse bound check: |r - (p + 1)|^2 <= 4p
            t = p + 1 - r
            if t * t > 4 * p:
                continue
            # Enumerate all canonical points (y < p/2)
            canon_pts = []
            for x in range(p):
                rhs = (x * x * x + a * x + b) % p
                leg = legendre(rhs, p)
                if leg == 0:
                    raise AssertionError(f"Unexpected 2-torsion on prime-order curve p={p}")
                if leg == 1:
                    y = tonelli_shanks(rhs, p)
                    if y > p - y:
                        y = p - y
                    canon_pts.append((x, y))
            assert 2 * len(canon_pts) + 1 == r
            G = canon_pts[0]
            assert ec_is_on_curve(G, a, b, p)
            # Unreduced scalar multiplication certification
            assert ec_mul_unreduced(r, G, a, p) is None
            assert ec_mul_unreduced(r - 1, G, a, p) == ec_neg(G, p)
            return {
                "p": p,
                "a": a,
                "b": b,
                "r": r,
                "j": j_inv,
                "G": G,
                "canon_pts": canon_pts,
            }
    raise RuntimeError(f"No prime-order curve found for p={p}")


def enumerate_relations_neg_closed(pts_canon, a: int, b: int, p: int, verify_all: bool = True):
    """
    Given m distinct canonical points P_i = (x_i, y_i) with y_i < p/2 forming
    negation-closed factor base F = {+/- P_i} of size B = 2m:
      - Enumerate every unordered distinct-point 3-term relation {A, B, C} subset F
        with A + B + C = O (returned as u_dist, and half-set u_pos_dist where all y < p/2).
      - Enumerate every doubling 3-term relation [2]A + C = O with A, C in F
        (returned as u_dbl, and half-set u_pos_dbl where all y < p/2).
      - If verify_all, verify BOTH ec_add(ec_add(A, B), C) is None AND
        semaev_s3(A[0], B[0], C[0], a, b, p) == 0 on 100% of discovered relations.
    """
    m = len(pts_canon)
    half_p = p // 2
    x_to_idx = {pt[0]: idx for idx, pt in enumerate(pts_canon)}
    u_dist = 0
    u_dbl = 0
    u_pos_dist = 0
    u_pos_dbl = 0
    verified_ec = 0
    verified_s3 = 0
    violations = 0

    for i in range(m):
        Pi = pts_canon[i]
        xi, yi = Pi
        # Doubling relation [2]Pi + Q = O => Q = -[2]Pi
        D = ec_add(Pi, Pi, a, p)
        if D is not None:
            xd = D[0]
            if xd in x_to_idx:
                Q = ec_neg(D, p)
                u_dbl += 2
                if Q[1] <= half_p:
                    u_pos_dbl += 1
                if verify_all:
                    for A, C in ((Pi, Q), (ec_neg(Pi, p), D)):
                        s = ec_add(ec_add(A, A, a, p), C, a, p)
                        s3 = semaev_s3(A[0], A[0], C[0], a, b, p)
                        if s is not None or s3 != 0:
                            violations += 1
                        else:
                            verified_ec += 1
                            verified_s3 += 1

        # Distinct pairs 0 <= i < j < m
        for j in range(i + 1, m):
            Pj = pts_canon[j]
            neg_Pj = (Pj[0], p - Pj[1])
            for B_pt, b_is_pos in ((Pj, True), (neg_Pj, False)):
                S = ec_add(Pi, B_pt, a, p)
                if S is None:
                    continue
                xs = S[0]
                k = x_to_idx.get(xs)
                if k is not None and k > j:
                    C_pt = ec_neg(S, p)
                    u_dist += 2
                    if b_is_pos and C_pt[1] <= half_p:
                        u_pos_dist += 1
                    if verify_all:
                        neg_Pi = (xi, p - yi)
                        neg_B = ec_neg(B_pt, p)
                        for T1, T2, T3 in ((Pi, B_pt, C_pt), (neg_Pi, neg_B, S)):
                            chk = ec_add(ec_add(T1, T2, a, p), T3, a, p)
                            s3 = semaev_s3(T1[0], T2[0], T3[0], a, b, p)
                            if chk is not None or s3 != 0:
                                violations += 1
                            else:
                                verified_ec += 1
                                verified_s3 += 1

    return {
        "u_dist": u_dist,
        "u_dbl": u_dbl,
        "u_tot": u_dist + u_dbl,
        "o_all": 6 * u_dist + 3 * u_dbl,
        "u_pos_dist": u_pos_dist,
        "u_pos_dbl": u_pos_dbl,
        "verified_ec": verified_ec,
        "verified_s3": verified_s3,
        "violations": violations,
    }


def brute_force_ordered_count(pts_canon, a: int, p: int) -> int:
    """Direct O(B^2) ordered-pair cross-check for exact identity O_all = 6*U_dist + 3*U_dbl."""
    full_pts = []
    for x, y in pts_canon:
        full_pts.append((x, y))
        full_pts.append((x, p - y))
    pt_set = set(full_pts)
    cnt = 0
    for P1 in full_pts:
        for P2 in full_pts:
            S = ec_add(P1, P2, a, p)
            if S is not None and ec_neg(S, p) in pt_set:
                cnt += 1
    return cnt


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    violations = 0
    curves_certified = 0
    j0_count = 0
    generic_count = 0
    bruteforce_cross_checks = 0

    tot_u_dist_int = 0
    tot_u_dbl_int = 0
    tot_u_tot_int = 0
    tot_u_pos_dist_int = 0

    tot_exp_exact_dist = 0.0
    tot_exp_asymp_dist = 0.0
    tot_exp_exact_tot = 0.0
    tot_exp_pos_asymp = 0.0

    tot_rand_mean_dist = 0.0
    tot_rand_var_dist = 0.0
    tot_rand_mean_pos_dist = 0.0

    tot_ap_u_dist = 0
    tot_ap_u_dbl = 0
    ap_closed_form_matches = 0

    tot_verified_ec = 0
    tot_verified_s3 = 0

    ratios_vs_exact = []
    ratios_vs_asymp = []
    ratios_vs_rand = []
    z_vs_rand_list = []
    z_poisson_x_list = []
    ap_ratios_vs_exact = []

    curves_exceed_15pct_exact = 0
    curves_exceed_15pct_asymp = 0
    curves_exceed_15pct_rand = 0

    per_curve_summary = []

    for idx_c, p in enumerate(PRIMES):
        prefer_j0 = p in J0_CANDIDATE_PRIMES
        curve = find_certified_curve(p, prefer_j0)
        curves_certified += 1
        if curve["j"] == 0:
            j0_count += 1
        else:
            generic_count += 1

        a = curve["a"]
        b = curve["b"]
        r = curve["r"]
        G = curve["G"]
        canon_pts = curve["canon_pts"]

        m = math.isqrt(p)
        B = 2 * m

        # 1. Contiguous x-coordinate factor base F_int (first m valid x-coordinates)
        f_int_canon = canon_pts[:m]
        res_int = enumerate_relations_neg_closed(f_int_canon, a, b, p, verify_all=True)
        violations += res_int["violations"]
        tot_verified_ec += res_int["verified_ec"]
        tot_verified_s3 += res_int["verified_s3"]

        # Direct brute-force ordered pair cross-check on first 3 curves
        if idx_c < 3:
            bf_o = brute_force_ordered_count(f_int_canon, a, p)
            if bf_o != res_int["o_all"]:
                violations += 1
            else:
                bruteforce_cross_checks += 1

        # Exact expectations for negation-closed random subset of m x-coords (B = 2m)
        exp_exact_dist = (B * (B - 2) * (B - 4)) / (6.0 * (r - 3))
        exp_exact_dbl = (B * (B - 2)) / float(r - 3)
        exp_exact_tot = exp_exact_dist + exp_exact_dbl
        exp_asymp_dist = (B ** 3) / (6.0 * r)
        exp_pos_asymp = (m ** 3) / (6.0 * r)

        # 2. Matched random x-coordinate factor bases F_rand (N_RAND trials)
        rand_u_dists = []
        rand_u_pos_dists = []
        for _ in range(N_RAND):
            sample_canon = rng.sample(canon_pts, m)
            sample_canon.sort(key=lambda pt: pt[0])
            res_r = enumerate_relations_neg_closed(sample_canon, a, b, p, verify_all=True)
            violations += res_r["violations"]
            tot_verified_ec += res_r["verified_ec"]
            tot_verified_s3 += res_r["verified_s3"]
            rand_u_dists.append(res_r["u_dist"])
            rand_u_pos_dists.append(res_r["u_pos_dist"])

        rand_mean = sum(rand_u_dists) / N_RAND
        rand_var = sum((v - rand_mean) ** 2 for v in rand_u_dists) / (N_RAND - 1)
        rand_sd = math.sqrt(rand_var) if rand_var > 0 else 1.0
        rand_pos_mean = sum(rand_u_pos_dists) / N_RAND

        # 3. Arithmetic-progression positive control S_AP = {+/- [k]G : 1 <= k <= m}
        ap_pts = []
        cur = None
        for _k in range(1, m + 1):
            cur = ec_add(cur, G, a, p)
            cx, cy = cur
            if cy > p - cy:
                cy = p - cy
            ap_pts.append((cx, cy))
        ap_pts.sort(key=lambda pt: pt[0])
        if len({pt[0] for pt in ap_pts}) != m:
            violations += 1
        res_ap = enumerate_relations_neg_closed(ap_pts, a, b, p, verify_all=True)
        violations += res_ap["violations"]
        tot_verified_ec += res_ap["verified_ec"]
        tot_verified_s3 += res_ap["verified_s3"]

        # Exact closed-form check for S_AP (valid whenever 3m < r)
        assert 3 * m < r
        ap_expected_dist = 2 * (((m - 1) ** 2) // 4)
        ap_expected_dbl = 2 * (m // 2)
        if res_ap["u_dist"] == ap_expected_dist and res_ap["u_dbl"] == ap_expected_dbl:
            ap_closed_form_matches += 1
        else:
            violations += 1

        # Curve-level ratios and z-scores
        ratio_exact = res_int["u_dist"] / exp_exact_dist
        ratio_asymp = res_int["u_dist"] / exp_asymp_dist
        ratio_rand = res_int["u_dist"] / rand_mean
        z_rand = (res_int["u_dist"] - rand_mean) / rand_sd
        # Independent x-triple count is U_dist / 2 (each triple pairs with its negation)
        ux_obs = res_int["u_dist"] / 2.0
        ux_exp = exp_exact_dist / 2.0
        z_pois = (ux_obs - ux_exp) / math.sqrt(ux_exp)
        ap_ratio = res_ap["u_dist"] / exp_exact_dist

        ratios_vs_exact.append(ratio_exact)
        ratios_vs_asymp.append(ratio_asymp)
        ratios_vs_rand.append(ratio_rand)
        z_vs_rand_list.append(z_rand)
        z_poisson_x_list.append(z_pois)
        ap_ratios_vs_exact.append(ap_ratio)

        if ratio_exact > 1.15:
            curves_exceed_15pct_exact += 1
        if ratio_asymp > 1.15:
            curves_exceed_15pct_asymp += 1
        if ratio_rand > 1.15:
            curves_exceed_15pct_rand += 1

        tot_u_dist_int += res_int["u_dist"]
        tot_u_dbl_int += res_int["u_dbl"]
        tot_u_tot_int += res_int["u_tot"]
        tot_u_pos_dist_int += res_int["u_pos_dist"]

        tot_exp_exact_dist += exp_exact_dist
        tot_exp_asymp_dist += exp_asymp_dist
        tot_exp_exact_tot += exp_exact_tot
        tot_exp_pos_asymp += exp_pos_asymp

        tot_rand_mean_dist += rand_mean
        tot_rand_var_dist += rand_var
        tot_rand_mean_pos_dist += rand_pos_mean

        tot_ap_u_dist += res_ap["u_dist"]
        tot_ap_u_dbl += res_ap["u_dbl"]

        per_curve_summary.append(
            (p, a, b, r, m, B, res_int["u_dist"], exp_exact_dist, exp_asymp_dist,
             rand_mean, ratio_exact, ratio_asymp, ratio_rand, z_rand, res_ap["u_dist"], ap_ratio)
        )

    # Pooled statistics
    pooled_ratio_vs_exact = tot_u_dist_int / tot_exp_exact_dist
    pooled_ratio_vs_asymp = tot_u_dist_int / tot_exp_asymp_dist
    pooled_ratio_vs_rand = tot_u_dist_int / tot_rand_mean_dist
    pooled_ratio_tot_vs_exact = tot_u_tot_int / tot_exp_exact_tot
    pooled_rand_vs_exact = tot_rand_mean_dist / tot_exp_exact_dist
    pooled_pos_ratio_vs_rand = tot_u_pos_dist_int / tot_rand_mean_pos_dist
    pooled_pos_ratio_vs_asymp = tot_u_pos_dist_int / tot_exp_pos_asymp

    pooled_ux_obs = tot_u_dist_int / 2.0
    pooled_ux_exp = tot_exp_exact_dist / 2.0
    pooled_z_poisson_x = (pooled_ux_obs - pooled_ux_exp) / math.sqrt(pooled_ux_exp)
    pooled_z_vs_rand = (tot_u_dist_int - tot_rand_mean_dist) / math.sqrt(tot_rand_var_dist)
    stouffer_z_vs_rand = sum(z_vs_rand_list) / math.sqrt(len(z_vs_rand_list))
    stouffer_z_poisson_x = sum(z_poisson_x_list) / math.sqrt(len(z_poisson_x_list))

    # 95% CI upper bound for pooled ratio vs exact (using independent x-triple SE)
    pooled_ratio_se = 1.0 / math.sqrt(pooled_ux_exp)
    pooled_ratio_ci95_lo = pooled_ratio_vs_exact - 1.96 * pooled_ratio_se
    pooled_ratio_ci95_hi = pooled_ratio_vs_exact + 1.96 * pooled_ratio_se

    pooled_ap_ratio_vs_exact = tot_ap_u_dist / tot_exp_exact_dist
    mean_ratio_vs_exact = sum(ratios_vs_exact) / len(ratios_vs_exact)
    mean_ratio_vs_asymp = sum(ratios_vs_asymp) / len(ratios_vs_asymp)
    mean_ratio_vs_rand = sum(ratios_vs_rand) / len(ratios_vs_rand)

    # Hypothesis criterion: >15% excess over uniform expectation
    hypothesis_supported = (pooled_ratio_vs_exact > 1.15) and (pooled_ratio_vs_rand > 1.15)
    verdict = "supports" if hypothesis_supported else "refutes"

    print("T-9402 Semaev S_3 3-Term Factor-Base Relation Yield Verification")
    print(f"Curves certified: {curves_certified} (j=0: {j0_count}, generic: {generic_count}), N_RAND={N_RAND}/curve")
    print(f"{'p':>5} {'a':>2} {'b':>3} {'r':>5} {'m':>3} {'B':>4} {'U_int':>6} {'E_ex':>7} {'B3/6r':>7} {'Rand':>7} {'r_ex':>6} {'r_as':>6} {'r_rn':>6} {'z_rn':>6} {'AP':>6} {'AP/E':>6}")
    for row in per_curve_summary:
        p, a, b, r, m, B, u_i, e_ex, e_as, rn, r_ex, r_as, r_rn, z_rn, ap_u, ap_r = row
        print(f"{p:5d} {a:2d} {b:3d} {r:5d} {m:3d} {B:4d} {u_i:6d} {e_ex:7.2f} {e_as:7.2f} {rn:7.2f} {r_ex:6.3f} {r_as:6.3f} {r_rn:6.3f} {z_rn:6.2f} {ap_u:6d} {ap_r:6.2f}")
    print(f"Pooled U_dist(F_int) = {tot_u_dist_int}, E_exact = {tot_exp_exact_dist:.2f}, B^3/(6r) = {tot_exp_asymp_dist:.2f}, Rand_mean = {tot_rand_mean_dist:.2f}")
    print(f"Pooled ratios: vs_exact={pooled_ratio_vs_exact:.4f} (95% CI [{pooled_ratio_ci95_lo:.4f}, {pooled_ratio_ci95_hi:.4f}]), vs_asymp={pooled_ratio_vs_asymp:.4f}, vs_rand={pooled_ratio_vs_rand:.4f}")
    print(f"Pooled z_poisson_x={pooled_z_poisson_x:.4f}, pooled_z_vs_rand={pooled_z_vs_rand:.4f}, stouffer_z_vs_rand={stouffer_z_vs_rand:.4f}")
    print(f"Positive control S_AP: U_dist={tot_ap_u_dist}, exact closed-form matches={ap_closed_form_matches}/{curves_certified}, pooled ratio={pooled_ap_ratio_vs_exact:.2f}x")
    print(f"Verified relations: EC={tot_verified_ec}, S_3={tot_verified_s3}, brute_force_checks={bruteforce_cross_checks}, violations={violations}, verdict={verdict}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9402",
        "seed": SEED,
        "curves_certified": curves_certified,
        "j0_curves": j0_count,
        "generic_curves": generic_count,
        "n_rand_trials_per_curve": N_RAND,
        "total_rand_trials": curves_certified * N_RAND,
        "bruteforce_ordered_cross_checks": bruteforce_cross_checks,
        "total_relations_ec_verified": tot_verified_ec,
        "total_relations_s3_verified": tot_verified_s3,
        "pooled_u_dist_int": tot_u_dist_int,
        "pooled_u_dbl_int": tot_u_dbl_int,
        "pooled_u_tot_int": tot_u_tot_int,
        "pooled_exp_exact_dist": round(tot_exp_exact_dist, 4),
        "pooled_exp_asymp_dist": round(tot_exp_asymp_dist, 4),
        "pooled_rand_mean_dist": round(tot_rand_mean_dist, 4),
        "pooled_ratio_vs_exact": round(pooled_ratio_vs_exact, 6),
        "pooled_ratio_vs_asymp": round(pooled_ratio_vs_asymp, 6),
        "pooled_ratio_vs_rand": round(pooled_ratio_vs_rand, 6),
        "pooled_ratio_tot_vs_exact": round(pooled_ratio_tot_vs_exact, 6),
        "pooled_rand_vs_exact": round(pooled_rand_vs_exact, 6),
        "pooled_ratio_ci95_lo": round(pooled_ratio_ci95_lo, 6),
        "pooled_ratio_ci95_hi": round(pooled_ratio_ci95_hi, 6),
        "mean_curve_ratio_vs_exact": round(mean_ratio_vs_exact, 6),
        "mean_curve_ratio_vs_asymp": round(mean_ratio_vs_asymp, 6),
        "mean_curve_ratio_vs_rand": round(mean_ratio_vs_rand, 6),
        "pooled_z_poisson_x": round(pooled_z_poisson_x, 4),
        "pooled_z_vs_rand": round(pooled_z_vs_rand, 4),
        "stouffer_z_vs_rand": round(stouffer_z_vs_rand, 4),
        "stouffer_z_poisson_x": round(stouffer_z_poisson_x, 4),
        "curves_exceed_15pct_exact": curves_exceed_15pct_exact,
        "curves_exceed_15pct_asymp": curves_exceed_15pct_asymp,
        "curves_exceed_15pct_rand": curves_exceed_15pct_rand,
        "pooled_pos_u_dist_int": tot_u_pos_dist_int,
        "pooled_pos_rand_mean_dist": round(tot_rand_mean_pos_dist, 4),
        "pooled_pos_ratio_vs_rand": round(pooled_pos_ratio_vs_rand, 6),
        "pooled_pos_ratio_vs_asymp": round(pooled_pos_ratio_vs_asymp, 6),
        "ap_closed_form_matches": ap_closed_form_matches,
        "pooled_ap_u_dist": tot_ap_u_dist,
        "pooled_ap_u_dbl": tot_ap_u_dbl,
        "pooled_ap_ratio_vs_exact": round(pooled_ap_ratio_vs_exact, 4),
        "min_ap_ratio_vs_exact": round(min(ap_ratios_vs_exact), 4),
        "max_ap_ratio_vs_exact": round(max(ap_ratios_vs_exact), 4),
        "verdict": verdict,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
