#!/usr/bin/env python3
r"""Falsifiable verifier for T-8720:
Decisive test of Straus-Shamir simultaneous k-scalar multiplication (k = 2, 3, 4)
on certified exact secp256k1 (Jacobian-affine arithmetic, pure Python stdlib,
deterministic seed = 8720).

Verifies:
  1. Exact secp256k1 certification (p, n prime; G on curve; unreduced [n]G = O
     and [n - 1]G = -G).
  2. Across 30 seeded trials per k in {2, 3, 4} (random 256-bit scalars in
     [2^255, n - 1] and distinct random basepoints):
     (a) 100% exact curve-point equality vs independent double-and-add sum;
     (b) exact precomputation additions (2^k - 1 - k), online additions, and
         strictly 255 vs 255*k doublings;
     (c) empirical online addition rate within +-0.03 of 1 - 2^(-k);
     (d) exact group-op savings vs independent binary double-and-add (and exact
         asymptotic formula 1 - (2 - 2^(-k)) / (1.5 * k) = 5/12 = 41.67% at k=2,
         7/12 = 58.33% at k=3, 65/96 = 67.71% at k=4), plus field-op (M+S)
         cost comparison (dbl = 3M+4S, madd = 7M+4S, aff_add = 1I+2M+1S).
"""

import json
import random
import sys
import time

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

SEED = 8720
KS = (2, 3, 4)
TRIALS_PER_K = 30

# Exact secp256k1 (a = 0) field-op weights (1M + 1S = 1 unit each for M+S count)
DBL_MS = 7   # dbl-2009-l: 3M + 4S (or 2M + 5S = 7)
MADD_MS = 11  # madd-2007-bl: 7M + 4S = 11


def is_probable_prime_det(m: int) -> bool:
    if m < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for b in bases:
        if m == b:
            return True
        if m % b == 0:
            return False
    d = m - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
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


def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return 0 <= x < P and 0 <= y < P and (y * y - (x * x * x + 7)) % P == 0


def aff_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def aff_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def jac_dbl(jpt):
    x1, y1, z1 = jpt
    if z1 == 0 or y1 == 0:
        return (1, 1, 0)
    y1_sq = (y1 * y1) % P
    s = (4 * x1 * y1_sq) % P
    m = (3 * x1 * x1) % P
    x3 = (m * m - 2 * s) % P
    y3 = (m * (s - x3) - 8 * y1_sq * y1_sq) % P
    z3 = (2 * y1 * z1) % P
    return (x3, y3, z3)


def jac_madd(jpt, apt):
    x1, y1, z1 = jpt
    x2, y2 = apt
    if z1 == 0:
        return (x2, y2, 1)
    z1_sq = (z1 * z1) % P
    u2 = (x2 * z1_sq) % P
    s2 = (y2 * z1_sq % P * z1) % P
    if u2 == x1:
        if s2 == y1:
            return jac_dbl(jpt)
        return (1, 1, 0)
    h = (u2 - x1) % P
    r = (s2 - y1) % P
    h2 = (h * h) % P
    h3 = (h2 * h) % P
    u1h2 = (x1 * h2) % P
    x3 = (r * r - h3 - 2 * u1h2) % P
    y3 = (r * (u1h2 - x3) - y1 * h3) % P
    z3 = (z1 * h) % P
    return (x3, y3, z3)


def jac_to_aff(jpt):
    x, y, z = jpt
    if z == 0:
        return None
    iz = pow(z, -1, P)
    iz2 = (iz * iz) % P
    iz3 = (iz2 * iz) % P
    return ((x * iz2) % P, (y * iz3) % P)


def jac_mul_unreduced(k: int, apt):
    """Unreduced binary double-and-add starting from leading 1 (NEVER reduces k mod n).
    Returns (affine_pt, doublings, additions)."""
    if k == 0 or apt is None:
        return None, 0, 0
    acc = (apt[0], apt[1], 1)
    dbls = 0
    adds = 0
    for bit in bin(k)[3:]:
        acc = jac_dbl(acc)
        dbls += 1
        if bit == "1":
            acc = jac_madd(acc, apt)
            adds += 1
    return jac_to_aff(acc), dbls, adds


def precompute_subset_sums(basepoints):
    """Precompute all 2^k - 1 non-empty subset sums of basepoints using 2^k - 1 - k additions."""
    k = len(basepoints)
    table = {}
    pre_adds = 0
    for mask in range(1, 1 << k):
        if (mask & (mask - 1)) == 0:
            table[mask] = basepoints[mask.bit_length() - 1]
        else:
            lsb = mask & -mask
            table[mask] = aff_add(table[mask ^ lsb], basepoints[lsb.bit_length() - 1])
            pre_adds += 1
    return table, pre_adds


def straus_shamir_mul(scalars, basepoints):
    """Simultaneous binary Straus-Shamir for 256-bit scalars (MSB bit 255 set)."""
    k = len(scalars)
    table, pre_adds = precompute_subset_sums(basepoints)
    top_mask = 0
    for i in range(k):
        if (scalars[i] >> 255) & 1:
            top_mask |= 1 << i
    top_pt = table[top_mask]
    acc = (top_pt[0], top_pt[1], 1)
    dbls = 0
    online_adds = 0
    for bit in range(254, -1, -1):
        acc = jac_dbl(acc)
        dbls += 1
        mask = 0
        for i in range(k):
            if (scalars[i] >> bit) & 1:
                mask |= 1 << i
        if mask != 0:
            acc = jac_madd(acc, table[mask])
            online_adds += 1
    return jac_to_aff(acc), pre_adds, online_adds, dbls


def independent_mul_sum(scalars, basepoints):
    acc = None
    total_dbls = 0
    total_adds = 0
    for sc, bp in zip(scalars, basepoints):
        pt, d, a = jac_mul_unreduced(sc, bp)
        total_dbls += d
        total_adds += a
        if acc is None:
            acc = pt
        else:
            acc = aff_add(acc, pt)
            total_adds += 1
    return acc, total_dbls, total_adds


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify exact secp256k1 parameters & unreduced [n]G = O, [n - 1]G = -G
    p_prime = is_probable_prime_det(P)
    n_prime = is_probable_prime_det(N)
    g_on_curve = on_curve(G)
    ng_pt, _, _ = jac_mul_unreduced(N, G)
    nm1g_pt, _, _ = jac_mul_unreduced(N - 1, G)
    ng_is_o = (ng_pt is None)
    nm1g_is_neg_g = (nm1g_pt == aff_neg(G))
    if not all([p_prime, n_prime, g_on_curve, ng_is_o, nm1g_is_neg_g]):
        violations += 1

    out = {
        "seed": SEED,
        "p_hex": hex(P),
        "n_hex": hex(N),
        "p_is_prime": p_prime,
        "n_is_prime": n_prime,
        "g_on_curve": g_on_curve,
        "unreduced_n_g_is_o": ng_is_o,
        "unreduced_nm1_g_is_neg_g": nm1g_is_neg_g,
        "trials_per_k": TRIALS_PER_K,
    }

    rng = random.Random(SEED)
    total_trials = 0
    total_eq_ok = 0

    for k in KS:
        tag = f"k{k}"
        expected_pre = (1 << k) - 1 - k
        target_rate = 1.0 - (2.0 ** (-k))
        asymp_savings_pct = 100.0 * (1.0 - (2.0 - 2.0 ** (-k)) / (1.5 * k))

        eq_ok = 0
        dbl_exact_ok = 0
        pre_exact_ok = 0
        gt45_trials = 0
        gt65_trials = 0
        ss_ops_list = []
        ind_ops_list = []
        ss_ms_list = []
        ind_ms_list = []
        online_adds_list = []
        ind_dbls_list = []
        ind_adds_list = []

        for _ in range(TRIALS_PER_K):
            total_trials += 1
            scalars = [rng.randrange(1 << 255, N) for _ in range(k)]
            basepoints = []
            seen = set()
            while len(basepoints) < k:
                bi = rng.randrange(1, N)
                bp, _, _ = jac_mul_unreduced(bi, G)
                if bp is not None and bp not in seen and on_curve(bp):
                    seen.add(bp)
                    basepoints.append(bp)

            ss_pt, pre_a, on_a, ss_d = straus_shamir_mul(scalars, basepoints)
            ind_pt, ind_d, ind_a = independent_mul_sum(scalars, basepoints)

            if ss_pt == ind_pt and ss_pt is not None and on_curve(ss_pt):
                eq_ok += 1
                total_eq_ok += 1
            else:
                violations += 1
            if ss_d == 255 and ind_d == 255 * k:
                dbl_exact_ok += 1
            else:
                violations += 1
            if pre_a == expected_pre:
                pre_exact_ok += 1
            else:
                violations += 1

            ss_tot = pre_a + on_a + ss_d
            ind_tot = ind_d + ind_a
            trial_sav = 100.0 * (1.0 - ss_tot / ind_tot)
            if trial_sav > 45.0:
                gt45_trials += 1
            if trial_sav > 65.0:
                gt65_trials += 1

            ss_ops_list.append(ss_tot)
            ind_ops_list.append(ind_tot)
            ss_ms_list.append(ss_d * DBL_MS + (pre_a + on_a) * MADD_MS)
            ind_ms_list.append(ind_d * DBL_MS + ind_a * MADD_MS)
            online_adds_list.append(on_a)
            ind_dbls_list.append(ind_d)
            ind_adds_list.append(ind_a)

        mean_online = sum(online_adds_list) / TRIALS_PER_K
        emp_rate = mean_online / 255.0
        rate_within_003 = abs(emp_rate - target_rate) <= 0.03
        if not rate_within_003:
            violations += 1

        mean_ss_ops = sum(ss_ops_list) / TRIALS_PER_K
        mean_ind_ops = sum(ind_ops_list) / TRIALS_PER_K
        mean_ss_ms = sum(ss_ms_list) / TRIALS_PER_K
        mean_ind_ms = sum(ind_ms_list) / TRIALS_PER_K
        sav_avg_pct = 100.0 * (1.0 - mean_ss_ops / mean_ind_ops)
        sav_ms_pct = 100.0 * (1.0 - mean_ss_ms / mean_ind_ms)
        worst_ind_ops = 255 * k + 255 * k + (k - 1)
        sav_worst_pct = 100.0 * (1.0 - mean_ss_ops / worst_ind_ops)

        out.update({
            f"{tag}_eq_ok": eq_ok,
            f"{tag}_dbl_exact_ok": dbl_exact_ok,
            f"{tag}_pre_adds_exact": expected_pre,
            f"{tag}_pre_exact_ok": pre_exact_ok,
            f"{tag}_ss_doublings": 255,
            f"{tag}_ind_doublings": 255 * k,
            f"{tag}_mean_online_adds": round(mean_online, 4),
            f"{tag}_empirical_online_rate": round(emp_rate, 6),
            f"{tag}_target_rate": round(target_rate, 6),
            f"{tag}_rate_within_003": rate_within_003,
            f"{tag}_mean_ss_total_ops": round(mean_ss_ops, 4),
            f"{tag}_mean_ind_total_ops": round(mean_ind_ops, 4),
            f"{tag}_mean_ind_adds": round(sum(ind_adds_list) / TRIALS_PER_K, 4),
            f"{tag}_savings_avg_binary_pct": round(sav_avg_pct, 4),
            f"{tag}_savings_asymp_exact_pct": round(asymp_savings_pct, 4),
            f"{tag}_savings_field_ms_pct": round(sav_ms_pct, 4),
            f"{tag}_savings_worst_allones_pct": round(sav_worst_pct, 4),
            f"{tag}_trials_gt45_pct": gt45_trials,
            f"{tag}_trials_gt65_pct": gt65_trials,
        })

    k2_gt45_avg = out["k2_savings_avg_binary_pct"] > 45.0
    k4_gt65_avg = out["k4_savings_avg_binary_pct"] > 65.0
    hypothesis_supported = bool(k2_gt45_avg and k4_gt65_avg)

    out.update({
        "total_trials": total_trials,
        "total_eq_ok": total_eq_ok,
        "k2_gt45_avg_binary": k2_gt45_avg,
        "k4_gt65_avg_binary": k4_gt65_avg,
        "hypothesis_supported": hypothesis_supported,
        "violations": violations,
    })

    elapsed = time.perf_counter() - t0
    print(f"T-8720 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
