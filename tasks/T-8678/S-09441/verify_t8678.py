#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8678:
Unsigned sliding-window scalar multiplication for w in {2,3,4,5,6} on
exact secp256k1, counting precomputation/online additions and doublings,
comparing online additions against 256/(w+1), and checking exact curve
point equality [k]_SW_w G = [k]_bin G on 50 full 256-bit scalars per w.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import random
import time

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
WIDTHS = (2, 3, 4, 5, 6)
SCALARS = 100
CURVE_CHECKS = 50


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_dbl(P1):
    if P1 is None:
        return None
    x1, y1 = P1
    lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    x3 = (lam * lam - 2 * x1) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_mul_bin(k):
    R = None
    Q = G
    n = k
    while n > 0:
        if n & 1:
            R = aff_add(R, Q)
        Q = aff_dbl(Q)
        n >>= 1
    return R


def precompute_odd(w):
    """Odd multiples G,3G,...,(2^w-1)G: 1 doubling (2G) + 2^{w-1}-1 adds."""
    table = {1: G}
    twoG = aff_dbl(G)
    prev = G
    adds = 0
    for d in range(3, 1 << w, 2):
        prev = aff_add(prev, twoG)
        table[d] = prev
        adds += 1
    return table, adds, 1


def sw_mul(k, w, table, do_points=True):
    """Unsigned sliding-window multiplication with counts."""
    i = k.bit_length() - 1
    first = True
    result = None
    adds = 0
    dbls = 0
    while i >= 0:
        if ((k >> i) & 1) == 0:
            if not first:
                if do_points:
                    result = aff_dbl(result)
                dbls += 1
            i -= 1
        else:
            l = max(i - w + 1, 0)
            while ((k >> l) & 1) == 0:
                l += 1
            val = (k >> l) & ((1 << (i - l + 1)) - 1)
            if first:
                if do_points:
                    result = table[val]
                first = False
            else:
                for _ in range(i - l + 1):
                    if do_points:
                        result = aff_dbl(result)
                    dbls += 1
                if do_points:
                    result = aff_add(result, table[val])
                adds += 1
            i = l - 1
    return result, adds, dbls


def main():
    t0 = time.perf_counter()
    violations = 0
    # 100 deterministic full 256-bit scalars in [2^255, n-1]
    rng = random.Random(86780026)
    scalars = [rng.randrange(1 << 255, N) for _ in range(SCALARS)]
    ref_points = {}
    for k in scalars[:CURVE_CHECKS]:
        ref_points[k] = aff_mul_bin(k)
    binary_mean_adds = sum(k.bit_count() - 1 for k in scalars) / SCALARS

    out = {
        "task": "T-8678",
        "curve": "secp256k1",
        "scalars_per_width": SCALARS,
        "curve_checks_per_width": CURVE_CHECKS,
        "binary_mean_adds": round(binary_mean_adds, 4),
        "no_o_sqrt_n_claim": True,
    }
    total_adds_by_w = {}
    all_rel_ok = True
    all_points_ok = True

    for w in WIDTHS:
        table, pre_adds, pre_dbls = precompute_odd(w)
        online_adds = []
        online_dbls = []
        points_ok = 0
        for idx, k in enumerate(scalars):
            if idx < CURVE_CHECKS:
                pt, na, nd = sw_mul(k, w, table, do_points=True)
                if pt == ref_points[k]:
                    points_ok += 1
                else:
                    violations += 1
            else:
                _, na, nd = sw_mul(k, w, table, do_points=False)
            online_adds.append(na)
            online_dbls.append(nd)
        mean_adds = sum(online_adds) / SCALARS
        mean_dbls = sum(online_dbls) / SCALARS
        theory = 256.0 / (w + 1)
        rel_pct = 100.0 * (mean_adds - theory) / theory
        rel_ok = abs(rel_pct) <= 6.0
        if not rel_ok:
            all_rel_ok = False
        if points_ok != CURVE_CHECKS:
            all_points_ok = False
        total_adds = pre_adds + mean_adds
        total_adds_by_w[w] = total_adds
        out[f"w{w}_precomp_adds"] = pre_adds
        out[f"w{w}_precomp_doublings"] = pre_dbls
        out[f"w{w}_mean_online_adds"] = round(mean_adds, 4)
        out[f"w{w}_mean_online_doublings"] = round(mean_dbls, 4)
        out[f"w{w}_mean_total_adds"] = round(total_adds, 4)
        out[f"w{w}_theory_256_over_w_plus_1"] = round(theory, 4)
        out[f"w{w}_rel_err_pct"] = round(rel_pct, 4)
        out[f"w{w}_within_6pct_ok"] = rel_ok
        out[f"w{w}_curve_equality_ok"] = points_ok
        if not (rel_ok and points_ok == CURVE_CHECKS):
            violations += 1

    # Optimum total additions over w in {2..6}; confirm top two are {4,5}
    sorted_w = sorted(WIDTHS, key=lambda x: (total_adds_by_w[x], x))
    min_w = sorted_w[0]
    top2 = set(sorted_w[:2])
    optimum_in_4_5 = min_w in (4, 5) and top2 == {4, 5}
    if not optimum_in_4_5:
        violations += 1
    w5_mean = out["w5_mean_online_adds"]
    w5_savings = 100.0 * (1.0 - w5_mean / binary_mean_adds)

    out["optimal_total_addition_width"] = min_w
    out["top2_total_addition_widths_4_5_ok"] = optimum_in_4_5
    out["w5_online_add_savings_vs_binary_pct"] = round(w5_savings, 4)
    out["w5_cuts_additions_over_60pct_ok"] = w5_savings > 60.0
    out["all_within_6pct_ok"] = all_rel_ok
    out["all_curve_equality_ok"] = all_points_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and all_rel_ok
        and all_points_ok
        and optimum_in_4_5
        and w5_savings > 60.0
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8678 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
