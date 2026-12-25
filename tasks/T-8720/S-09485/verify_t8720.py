#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8720:
Straus-Shamir simultaneous k-scalar multiplication for k in {2,3,4} on
exact secp256k1 using Jacobian-affine arithmetic.

Across 30 deterministic seeded instances per k (random 256-bit scalars in
[2^255, n-1] and distinct random basepoints P_i = [b_i]G):
  (a) verify exact point equality sum_i [a_i]P_i against independent
      double-and-add scalar multiplications and summation;
  (b) count exact precomputation additions (2^k-1-k), online additions,
      and doublings (255 per instance);
  (c) compare empirical online addition rate against 1 - 2^(-k) within
      +/-0.03 and report exact measured-baseline and worst-case savings.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import random
import sys
import time

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
KS = (2, 3, 4)
TRIALS = 30
SQRT2 = math.sqrt(2.0)


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 7)) % P == 0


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


def aff_neg(P1):
    if P1 is None:
        return None
    return (P1[0], (-P1[1]) % P)


def jac_dbl(X1, Y1, Z1):
    if Z1 == 0 or Y1 == 0:
        return (0, 1, 0)
    A = X1 * X1 % P
    Bv = Y1 * Y1 % P
    C = Bv * Bv % P
    XB = (X1 + Bv) % P
    D = 2 * (XB * XB - A - C) % P
    E = 3 * A % P
    F = E * E % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = 2 * Y1 * Z1 % P
    return (X3, Y3, Z3)


def jac_madd(X1, Y1, Z1, x2, y2):
    if Z1 == 0:
        return (x2, y2, 1)
    Z1Z1 = Z1 * Z1 % P
    U2 = x2 * Z1Z1 % P
    S2 = y2 * Z1 % P * Z1Z1 % P
    H = (U2 - X1) % P
    r = 2 * (S2 - Y1) % P
    if H == 0:
        if r == 0:
            return jac_dbl(X1, Y1, Z1)
        return (0, 1, 0)
    HH = H * H % P
    I = 4 * HH % P
    J = H * I % P
    V = X1 * I % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * Y1 * J) % P
    Z3 = (((Z1 + H) % P) ** 2 - Z1Z1 - HH) % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    zi = pow(Z, -1, P)
    zi2 = zi * zi % P
    zi3 = zi2 * zi % P
    return (X * zi2 % P, Y * zi3 % P)


def jac_scalar_mul_count(k, pt):
    if pt is None or k == 0:
        return None, 0, 0
    # Standard left-to-right binary double-and-add starting at the leading 1.
    bits = bin(k)[3:]
    X, Y, Z = pt[0], pt[1], 1
    dbls = 0
    adds = 0
    for bit in bits:
        X, Y, Z = jac_dbl(X, Y, Z)
        dbls += 1
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1])
            adds += 1
    return jac_to_aff((X, Y, Z)), dbls, adds


def precompute_subsets(basepoints):
    k = len(basepoints)
    table = {}
    precomp_adds = 0
    for mask in range(1, 1 << k):
        if mask & (mask - 1) == 0:
            bit = mask.bit_length() - 1
            table[mask] = basepoints[bit]
        else:
            lsb = mask & -mask
            bit = lsb.bit_length() - 1
            prev = table[mask ^ lsb]
            table[mask] = aff_add(prev, basepoints[bit])
            precomp_adds += 1
    return table, precomp_adds


def straus_shamir(scalars, basepoints):
    k = len(scalars)
    table, precomp_adds = precompute_subsets(basepoints)
    # Scalars have top bit 255 set -> top column mask is all ones.
    top_mask = (1 << k) - 1
    R = table[top_mask]
    X, Y, Z = R[0], R[1], 1
    online_adds = 0
    doublings = 0
    for bit in range(254, -1, -1):
        X, Y, Z = jac_dbl(X, Y, Z)
        doublings += 1
        mask = 0
        for i in range(k):
            if (scalars[i] >> bit) & 1:
                mask |= 1 << i
        if mask:
            pt = table[mask]
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1])
            online_adds += 1
    return jac_to_aff((X, Y, Z)), precomp_adds, online_adds, doublings


def independent_sum(scalars, basepoints):
    sum_pt = None
    total_dbls = 0
    total_adds = 0
    for a, bp in zip(scalars, basepoints):
        pt, d, ad = jac_scalar_mul_count(a, bp)
        total_dbls += d
        total_adds += ad
        if sum_pt is None:
            sum_pt = pt
        else:
            sum_pt = aff_add(sum_pt, pt)
            total_adds += 1
    return sum_pt, total_dbls, total_adds


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8720",
        "curve": "secp256k1",
        "trials_per_k": TRIALS,
        "sqrt2": round(SQRT2, 6),
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    if not on_curve(G):
        violations += 1

    master = random.Random(8720)
    for k in KS:
        name = f"k{k}"
        equality_ok = 0
        precomp_adds_exact = (1 << k) - 1 - k
        total_precomp = 0
        total_doublings = 0
        online_adds_list = []
        straus_ops_list = []
        ind_ops_list = []
        ind_dbls_list = []
        ind_adds_list = []
        for trial in range(TRIALS):
            rng = random.Random(872000 + k * 1000 + trial)
            scalars = [rng.randrange(1 << 255, N) for _ in range(k)]
            basepoints = []
            seen = set()
            while len(basepoints) < k:
                b_i = rng.randrange(1, N)
                pt, _, _ = jac_scalar_mul_count(b_i, G)
                if pt is not None and pt not in seen and on_curve(pt):
                    seen.add(pt)
                    basepoints.append(pt)
            s_pt, pre_adds, online_adds, doublings = straus_shamir(
                scalars, basepoints
            )
            r_pt, ind_dbls, ind_adds = independent_sum(scalars, basepoints)
            if (s_pt == r_pt and s_pt is not None and on_curve(s_pt)
                    and pre_adds == precomp_adds_exact
                    and doublings == 255):
                equality_ok += 1
            else:
                violations += 1
            total_precomp += pre_adds
            total_doublings += doublings
            online_adds_list.append(online_adds)
            straus_ops_list.append(pre_adds + online_adds + doublings)
            ind_ops_list.append(ind_dbls + ind_adds)
            ind_dbls_list.append(ind_dbls)
            ind_adds_list.append(ind_adds)

        mean_online = sum(online_adds_list) / TRIALS
        online_rate = mean_online / 255.0
        target_rate = 1.0 - 2.0 ** (-k)
        rate_ok = abs(online_rate - target_rate) <= 0.03
        mean_straus_ops = sum(straus_ops_list) / TRIALS
        mean_ind_ops = sum(ind_ops_list) / TRIALS
        mean_ind_dbls = sum(ind_dbls_list) / TRIALS
        mean_ind_adds = sum(ind_adds_list) / TRIALS
        savings_measured = 100.0 * (1.0 - mean_straus_ops / mean_ind_ops)
        worst_ind_ops = 255 * k + 255 * k + (k - 1)
        savings_worst = 100.0 * (1.0 - mean_straus_ops / worst_ind_ops)
        if abs(mean_online - 256.0 * target_rate) > 6.0:
            violations += 1

        out.update({
            f"{name}_trials": TRIALS,
            f"{name}_point_equality_ok": equality_ok,
            f"{name}_precomp_adds_per_trial": precomp_adds_exact,
            f"{name}_total_precomp_adds": total_precomp,
            f"{name}_total_doublings": total_doublings,
            f"{name}_mean_doublings": 255.0,
            f"{name}_independent_mean_doublings": round(mean_ind_dbls, 4),
            f"{name}_mean_online_adds": round(mean_online, 4),
            f"{name}_target_online_adds_256": round(256.0 * target_rate, 4),
            f"{name}_empirical_online_rate_per_bit": round(online_rate, 6),
            f"{name}_target_rate_1_minus_2mink": round(target_rate, 6),
            f"{name}_online_rate_within_0p03_ok": rate_ok,
            f"{name}_mean_straus_total_ops": round(mean_straus_ops, 4),
            f"{name}_mean_independent_total_ops": round(mean_ind_ops, 4),
            f"{name}_independent_mean_adds": round(mean_ind_adds, 4),
            f"{name}_savings_vs_measured_pct": round(savings_measured, 4),
            f"{name}_savings_vs_worstcase_binary_pct": round(savings_worst, 4),
            f"{name}_savings_gt_45pct_measured": savings_measured > 45.0,
            f"{name}_savings_gt_65pct_measured": savings_measured > 65.0,
            f"{name}_savings_gt_45pct_worstcase": savings_worst > 45.0,
            f"{name}_savings_gt_65pct_worstcase": savings_worst > 65.0,
        })
        if equality_ok != TRIALS or not rate_ok:
            violations += 1

    out.update({
        "total_trials": len(KS) * TRIALS,
        "violations": violations,
        "ok": (
            violations == 0
            and on_curve(G)
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8720 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
