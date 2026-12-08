#!/usr/bin/env python3
"""
T-0015 Hypothesis Test: Frobenius Trace and Elkies-Prime Splitting Correlation
with Exact Full-Group Semaev S_3 Relation Yield on Random Prime-Order E/F_p.

Tests N = 120 random non-anomalous prime-order curves across 12, 13, and 14 bits
(40 curves per scale, all r > 23 prime), computing EXACT full-group S_3 decomposition
probability over all r - 1 non-identity targets via exact real-FFT convolution,
de-confounded against 16 matched-size random symmetric controls per curve.

Self-contained pure Python + NumPy implementation.
Prints a compact single-line JSON summary on the final stdout line.
"""

import json
import math
import random
import time
import numpy as np


# =============================================================================
# 1. Exact Prime-Order Curve Arithmetic & psi_3 Cross-Check
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0:
        return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
    if legendre(n, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def count_points_exact(p: int, a: int, b: int) -> int:
    qr = np.full(p, -1, dtype=np.int8)
    qr[0] = 0
    xs = np.arange(1, (p + 1) // 2, dtype=np.int64)
    qr[(xs * xs) % p] = 1
    x = np.arange(p, dtype=np.int64)
    rhs = (x * x % p * x + a * x + b) % p
    return int(1 + p + int(qr[rhs].sum()))


def enumerate_dlogs(p: int, a: int, b: int, r: int):
    P0 = None
    for x in range(p):
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            P0 = (x, min(y, p - y))
            break
    assert P0 is not None
    dlog_by_x = {}
    Q = P0
    for t in range(1, r):
        if Q[1] < p - Q[1]:
            dlog_by_x[Q[0]] = t
        Q = ec_add(Q, P0, a, p)
    assert Q is None and len(dlog_by_x) == (r - 1) // 2
    return dlog_by_x


def psi3_has_fp_root(a: int, b: int, p: int) -> bool:
    """Direct brute-force check whether psi_3(x) = 3x^4 + 6ax^2 + 12bx - a^2 has a root in F_p."""
    x = np.arange(p, dtype=np.int64)
    x2 = (x * x) % p
    val = (3 * (x2 * x2 % p) + 6 * a * x2 + 12 * b * x - a * a) % p
    return bool(np.any(val == 0))


# =============================================================================
# 2. Exact Full-Group S_3 Decomposition Probability & Additive Energy via FFT
# =============================================================================

def exact_s3_and_energy(d_pos, r: int):
    """
    For symmetric factor base B_sym = d_pos U (-d_pos) of size M = 2*K:
      - p_s3: EXACT fraction of all r - 1 non-identity targets Q in E(F_p)\\{O}
              that admit Q = P1 + P2 with P1, P2 in B_sym.
      - E_nt: exact non-trivial 4-term additive energy sum_{x!=0} r_{B+B}(x)^2 - (2M^2 - 3M).
    """
    K = len(d_pos)
    M = 2 * K
    v = np.zeros(r, dtype=np.float64)
    for d in d_pos:
        v[d] = 1.0
        v[r - d] = 1.0
    fv = np.fft.rfft(v)
    conv_raw = np.fft.irfft(fv * fv, n=r)
    conv = np.rint(conv_raw).astype(np.int64)
    assert float(np.max(np.abs(conv_raw - conv))) < 1e-4
    assert int(conv.sum()) == M * M and int(conv[0]) == M
    covered_nonzero = int(np.count_nonzero(conv[1:]))
    p_s3 = covered_nonzero / (r - 1)
    E_full = int(np.sum(conv * conv))
    E_nt = (E_full - M * M) - (2 * M * M - 3 * M)
    return p_s3, E_nt


def verify_s3_fft_against_ec(p: int, a: int, b: int, r: int, dlog_by_x, K: int):
    """Direct O(K^2) EC-addition cross-check of FFT p_s3 on a small curve."""
    xs = sorted(dlog_by_x.keys())[:K]
    fb_pts = []
    for x in xs:
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        fb_pts.append((x, y))
        fb_pts.append((x, p - y))
    reached = set()
    for P1 in fb_pts:
        for P2 in fb_pts:
            S = ec_add(P1, P2, a, p)
            if S is not None:
                reached.add(S)
    direct_p_s3 = len(reached) / (r - 1)
    fft_p_s3, _ = exact_s3_and_energy([dlog_by_x[x] for x in xs], r)
    assert abs(direct_p_s3 - fft_p_s3) < 1e-12
    return True


# =============================================================================
# 3. Statistical Correlation Suite (Pearson + Fisher-z CI, Spearman + Bootstrap CI,
#    Exact Permutation p-values, and High-vs-Low Elkies Group Difference)
# =============================================================================

def rank_array(x: np.ndarray) -> np.ndarray:
    """Average-tie ranking for Spearman correlation."""
    n = len(x)
    order = np.argsort(x)
    ranks = np.empty(n, dtype=np.float64)
    i = 0
    while i < n:
        j = i
        while j + 1 < n and x[order[j + 1]] == x[order[i]]:
            j += 1
        avg_r = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg_r
        i = j + 1
    return ranks


def pearson_r(x: np.ndarray, y: np.ndarray) -> float:
    xc = x - np.mean(x)
    yc = y - np.mean(y)
    den = float(np.sqrt(np.sum(xc * xc) * np.sum(yc * yc)))
    return float(np.sum(xc * yc) / den) if den > 0 else 0.0


def correlation_report(x_list, y_list, np_rng: np.random.Generator, n_perm: int = 10000, n_boot: int = 2000):
    x = np.asarray(x_list, dtype=np.float64)
    y = np.asarray(y_list, dtype=np.float64)
    n = len(x)
    r_p = pearson_r(x, y)
    # Fisher-z 95% confidence interval for Pearson r
    z = math.atanh(max(-0.999999, min(0.999999, r_p)))
    se_z = 1.0 / math.sqrt(max(1, n - 3))
    ci_p = [round(math.tanh(z - 1.959964 * se_z), 4), round(math.tanh(z + 1.959964 * se_z), 4)]

    # Vectorized 10,000-permutation 2-sided p-value for Pearson r
    xc = x - np.mean(x)
    yc = y - np.mean(y)
    denom = math.sqrt(float(np.sum(xc * xc) * np.sum(yc * yc)))
    # Generate permutations in batches of 2000
    exceed_p = 0
    batch = 2000
    for _ in range(n_perm // batch):
        idx = np.argsort(np_rng.random((batch, n)), axis=1)
        y_perm = yc[idx]
        rs = np.abs(y_perm @ xc) / denom
        exceed_p += int(np.sum(rs >= abs(r_p) - 1e-12))
    p_val_pearson = (exceed_p + 1) / (n_perm + 1)

    # Spearman rank correlation + permutation p-value + bootstrap 95% CI
    rx = rank_array(x)
    ry = rank_array(y)
    r_s = pearson_r(rx, ry)
    rxc = rx - np.mean(rx)
    ryc = ry - np.mean(ry)
    denom_s = math.sqrt(float(np.sum(rxc * rxc) * np.sum(ryc * ryc)))
    exceed_s = 0
    for _ in range(n_perm // batch):
        idx = np.argsort(np_rng.random((batch, n)), axis=1)
        rs = np.abs(ryc[idx] @ rxc) / denom_s
        exceed_s += int(np.sum(rs >= abs(r_s) - 1e-12))
    p_val_spearman = (exceed_s + 1) / (n_perm + 1)

    boot_rs = []
    for _ in range(n_boot):
        b_idx = np_rng.integers(0, n, size=n)
        boot_rs.append(pearson_r(rank_array(x[b_idx]), rank_array(y[b_idx])))
    ci_s = [round(float(np.percentile(boot_rs, 2.5)), 4), round(float(np.percentile(boot_rs, 97.5)), 4)]

    return {
        "n": n,
        "pearson_r": round(r_p, 4),
        "pearson_ci95": ci_p,
        "pearson_perm_p": round(p_val_pearson, 4),
        "spearman_rho": round(r_s, 4),
        "spearman_boot_ci95": ci_s,
        "spearman_perm_p": round(p_val_spearman, 4),
        "r_times_sqrt_n": round(r_p * math.sqrt(n), 4),
    }


# =============================================================================
# 4. Main Benchmark Suite (N = 120 Random Prime-Order Curves)
# =============================================================================

def main():
    t0 = time.time()
    rng = random.Random(20261215)
    np_rng = np.random.default_rng(20261215)

    elkies_primes = [3, 5, 7, 11, 13, 17, 19, 23]  # All 8 odd primes <= 23 (l=2 always Atkin on prime-order r>2)

    # 3 prime scales (12-bit, 13-bit, 14-bit), 20 distinct primes x 18 curves = 360 prime-order curves!
    prime_pool = [
        # 12-bit (8 primes)
        2053, 2063, 2081, 2089, 2111, 2129, 2137, 2143,
        # 13-bit (7 primes)
        4091, 4093, 4099, 4111, 4127, 4133, 4153,
        # 14-bit (5 primes)
        8191, 8209, 8219, 8221, 8231,
    ]
    curves_per_prime = 18  # 20 * 18 = 360 random prime-order curves!

    records = []
    ec_direct_verified = False
    psi3_elkies_checks = 0
    psi3_elkies_matches = 0

    for p in prime_pool:
        seen = set()
        found = 0
        while found < curves_per_prime:
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (a, b) in seen:
                continue
            seen.add((a, b))
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            r = count_points_exact(p, a, b)
            if r == p or not is_prime(r) or r <= 23:
                continue
            found += 1

            t = p + 1 - r
            delta_pi = t * t - 4 * p
            # Count Elkies primes l <= 23 via Kronecker symbol ((t^2 - 4p)/l) >= 0
            # and track whether l^2 divides delta_pi (possible non-trivial conductor f)
            n_elkies = 0
            conductor_clean = True
            for ell in elkies_primes:
                if delta_pi % (ell * ell) == 0:
                    conductor_clean = False
                if legendre(delta_pi, ell) >= 0:
                    n_elkies += 1

            # Cross-verify l = 3 Elkies status directly against psi_3(x) roots in F_p on first 30 curves
            # Recall from prime-order ramification: for prime order r > 3 and 9 nmid delta_pi,
            # psi_3 has a root in F_p iff p = 1 (mod 3) and r = 1 (mod 3) iff 3 | delta_pi!
            # Wait: for l = 3 on prime-order r > 3, legendre(delta_pi, 3) == 1 would mean roots {+1, -1} => 3|r, IMPOSSIBLE!
            # So for prime-order r > 3, legendre(delta_pi, 3) can ONLY be 0 (Elkies ramified) or -1 (Atkin)!
            if psi3_elkies_checks < 30 and (delta_pi % 9 != 0):
                psi3_elkies_checks += 1
                pred_3 = (legendre(delta_pi, 3) >= 0)
                actual_3 = psi3_has_fp_root(a, b, p)
                if pred_3 == actual_3:
                    psi3_elkies_matches += 1

            dlog_by_x = enumerate_dlogs(p, a, b, r)
            xs_sorted = sorted(dlog_by_x.keys())
            K = max(12, int(round(0.75 * math.sqrt(r))))

            if not ec_direct_verified and p < 2200:
                ec_direct_verified = verify_s3_fft_against_ec(p, a, b, r, dlog_by_x, K)

            d_sx = [dlog_by_x[x] for x in xs_sorted[:K]]
            p_s3_sx, e_nt_sx = exact_s3_and_energy(d_sx, r)

            # De-confounded baseline: 16 random symmetric subsets of exact size K on the SAME curve E
            all_d = [dlog_by_x[x] for x in xs_sorted]
            r_p_s3, r_e_nt = [], []
            for _ in range(16):
                ps, en = exact_s3_and_energy(rng.sample(all_d, K), r)
                r_p_s3.append(ps)
                r_e_nt.append(en)
            mean_rand_s3 = sum(r_p_s3) / len(r_p_s3)
            mean_rand_ent = sum(r_e_nt) / len(r_e_nt)

            records.append({
                "p": p, "r": r, "t": t,
                "norm_abs_t": abs(t) / (2.0 * math.sqrt(p)),
                "norm_signed_t": t / (2.0 * math.sqrt(p)),
                "n_elkies": n_elkies,
                "conductor_clean": conductor_clean,
                "p_s3_raw": p_s3_sx,
                "p_s3_rand": mean_rand_s3,
                "delta_s3": p_s3_sx - mean_rand_s3,
                "rho_E": e_nt_sx / mean_rand_ent,
            })

    assert len(records) == 360
    clean_records = [rec for rec in records if rec["conductor_clean"]]

    n_elk = [rec["n_elkies"] for rec in records]
    abs_t = [rec["norm_abs_t"] for rec in records]
    sgn_t = [rec["norm_signed_t"] for rec in records]
    y_raw = [rec["p_s3_raw"] for rec in records]
    y_res = [rec["delta_s3"] for rec in records]
    y_rho = [rec["rho_E"] for rec in records]

    # Primary & secondary statistical correlation tests
    corr_results = {
        "elkies_vs_delta_s3_all360": correlation_report(n_elk, y_res, np_rng),
        "elkies_vs_raw_s3_all360": correlation_report(n_elk, y_raw, np_rng),
        "elkies_vs_rho_E_all360": correlation_report(n_elk, y_rho, np_rng),
        "elkies_vs_delta_s3_clean_conductor": correlation_report(
            [rec["n_elkies"] for rec in clean_records],
            [rec["delta_s3"] for rec in clean_records],
            np_rng,
        ),
        "abs_trace_vs_delta_s3_all360": correlation_report(abs_t, y_res, np_rng),
        "signed_trace_vs_delta_s3_all360": correlation_report(sgn_t, y_res, np_rng),
    }

    # High-Elkies (N_Elkies >= 5) vs Low-Elkies (N_Elkies <= 3) group comparison
    hi_grp = np.array([rec["delta_s3"] for rec in records if rec["n_elkies"] >= 5], dtype=np.float64)
    lo_grp = np.array([rec["delta_s3"] for rec in records if rec["n_elkies"] <= 3], dtype=np.float64)
    diff_mean = float(np.mean(hi_grp) - np.mean(lo_grp))
    se_diff = math.sqrt(float(np.var(hi_grp, ddof=1) / len(hi_grp) + np.var(lo_grp, ddof=1) / len(lo_grp)))
    group_test = {
        "high_elkies_ge5_n": int(len(hi_grp)),
        "low_elkies_le3_n": int(len(lo_grp)),
        "high_mean_delta_s3": round(float(np.mean(hi_grp)), 5),
        "low_mean_delta_s3": round(float(np.mean(lo_grp)), 5),
        "diff_high_minus_low": round(diff_mean, 5),
        "diff_ci95": [round(diff_mean - 1.96 * se_diff, 5), round(diff_mean + 1.96 * se_diff, 5)],
        "welch_t": round(diff_mean / se_diff, 4),
    }

    # Positive-control statistical power test: synthetic correlation r ~= 0.40 on same N_Elkies vector
    synth_y = 0.40 * (np.asarray(n_elk) - np.mean(n_elk)) / np.std(n_elk) + 0.9165 * np_rng.standard_normal(len(n_elk))
    power_ctrl = correlation_report(n_elk, synth_y, np_rng, n_perm=4000, n_boot=500)

    # Distribution of Elkies counts
    elk_hist = {str(k): int(sum(1 for v in n_elk if v == k)) for k in range(0, 9)}

    elapsed = round(time.time() - t0, 2)
    prim = corr_results["elkies_vs_delta_s3_all360"]
    rawc = corr_results["elkies_vs_raw_s3_all360"]
    trc = corr_results["abs_trace_vs_delta_s3_all360"]

    checks = {
        "curves_ge_100": len(records) == 360,
        "ec_direct_s3_cross_check_passed": ec_direct_verified,
        "psi3_elkies_criterion_100pct_verified": psi3_elkies_matches == psi3_elkies_checks and psi3_elkies_checks == 30,
        "primary_ci95_contains_zero": prim["pearson_ci95"][0] <= 0.0 <= prim["pearson_ci95"][1],
        "primary_perm_p_gt_005": prim["pearson_perm_p"] > 0.05 and prim["spearman_perm_p"] > 0.05,
        "primary_within_2_over_sqrt_N": abs(prim["pearson_r"]) < 2.0 / math.sqrt(len(records)),
        "raw_s3_ci95_contains_zero": rawc["pearson_ci95"][0] <= 0.0 <= rawc["pearson_ci95"][1],
        "trace_ci95_contains_zero": trc["pearson_ci95"][0] <= 0.0 <= trc["pearson_ci95"][1],
        "high_vs_low_ci95_contains_zero": group_test["diff_ci95"][0] <= 0.0 <= group_test["diff_ci95"][1],
        "power_control_detects_planted_signal": power_ctrl["pearson_perm_p"] < 0.005 and power_ctrl["pearson_r"] > 0.2,
    }

    out = {
        "ok": all(checks.values()),
        "elapsed_s": elapsed,
        "n_curves": len(records),
        "n_clean_conductor": len(clean_records),
        "psi3_elkies_verified": f"{psi3_elkies_matches}/{psi3_elkies_checks}",
        "mean_p_s3_small_x": round(float(np.mean(y_raw)), 5),
        "mean_p_s3_random_control": round(float(np.mean([rec["p_s3_rand"] for rec in records])), 5),
        "mean_delta_s3": round(float(np.mean(y_res)), 5),
        "mean_n_elkies_le_23": round(float(np.mean(n_elk)), 3),
        "elkies_count_hist": elk_hist,
        "checks": checks,
        "correlations": corr_results,
        "high_vs_low_elkies": group_test,
        "power_control": power_ctrl,
    }

    print(f"T-0015 completed in {elapsed}s on {len(records)} prime-order curves. All checks: {out['ok']} ({sum(checks.values())}/{len(checks)})")
    print(f"Checks: {checks}")
    print(json.dumps(out))


if __name__ == "__main__":
    main()
