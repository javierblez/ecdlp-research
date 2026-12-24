#!/usr/bin/env python3
"""
Standalone pure-stdlib empirical hypothesis test for T-8194:
Falsifiable test: Teske k-adding walk mixing speedup plateaus at k = 16 vs k = 32
on prime-order curves.

Curve: E / F_p : y^2 = x^3 + 7, p = 1000003 (certified prime), exact prime order
r = 999007 (~ 2^19.93, certified via exhaustive Legendre sum + primality +
unreduced binary-ladder [r]G = O and [r-1]G = -G).

Protocol (pre-committed deterministic SHA-256 seeding, zero seed-fishing):
- Primary 60-trial evaluation (trials 0..59) for each k in {3, 8, 16, 32}:
    * k = 3: classical Pollard 3-partition walk (x % 3 -> +G, 2X, +Q)
    * k in {8, 16, 32}: Teske k-adding walk (x % k -> +M_j, M_j = u_j G + v_j Q)
  Measures exact first-collision step count S (tail + cycle, DP theta = 1)
  normalized by sqrt(pi * r / 2). Every solve is blind and verified via [d]G == Q.
- High-precision N = 1200 evaluation (20 disjoint 60-trial blocks = 4,800 blind
  ECDLP solves total) to resolve the 1.63% theoretical plateau against Rayleigh
  sampling noise (SE ~ 0.523 / sqrt(N) -> 6.75% at N=60 vs 1.51% at N=1200).
"""

import hashlib
import json
import math

P = 1000003
B = 7
R = 999007
PRIMARY_TRIALS = 60
EXTENDED_TRIALS = 1200
NUM_BLOCKS = EXTENDED_TRIALS // PRIMARY_TRIALS
PARTITION_SIZES = (3, 8, 16, 32)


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


def exact_order_legendre(p: int, b: int) -> int:
    exp = (p - 1) // 2
    total = p + 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs != 0:
            leg = pow(rhs, exp, p)
            total += 1 if leg == 1 else -1
    return total


def find_generator(p: int, b: int):
    exp = (p - 1) // 2
    assert p % 4 == 3
    sq_exp = (p + 1) // 4
    for x in range(1, p):
        rhs = (x * x * x + b) % p
        if rhs != 0 and pow(rhs, exp, p) == 1:
            y = pow(rhs, sq_exp, p)
            assert (y * y) % p == rhs
            return (x, y)
    raise RuntimeError("No generator found")


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_dbl(P1):
    if P1 is None:
        return None
    x1, y1 = P1
    if y1 == 0:
        return None
    lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    x3 = (lam * lam - 2 * x1) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, pt):
    """Exact binary double-and-add with NO modulo reduction on k."""
    assert k >= 0
    acc = None
    addend = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, addend)
        addend = ec_dbl(addend)
        k >>= 1
    return acc


def det_scalar(label: str, lo: int = 1, hi: int = R - 1) -> int:
    digest = hashlib.sha256(label.encode("ascii")).digest()
    val = int.from_bytes(digest[:8], "big")
    return lo + (val % (hi - lo + 1))


def solve_pollard_rho(G, Q, k: int, trial_idx: int):
    p = P
    r = R
    restarts = 0
    while True:
        salt = f":r{restarts}" if restarts > 0 else ""
        a = det_scalar(f"T-8194:startA:{k}:{trial_idx}{salt}", 1, r - 1)
        b = det_scalar(f"T-8194:startB:{k}:{trial_idx}{salt}", 1, r - 1)
        X = ec_add(ec_mul_unreduced(a, G), ec_mul_unreduced(b, Q))

        if k == 3:
            seen = {X: (a, b)}
            steps = 0
            Gx, Gy = G
            Qx, Qy = Q
            while True:
                steps += 1
                branch = 0 if X is None else (X[0] % 3)
                if branch == 0:
                    if X is None:
                        X = G
                    else:
                        x1, y1 = X
                        if x1 == Gx:
                            if (y1 + Gy) % p == 0:
                                X = None
                            else:
                                lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
                                x3 = (lam * lam - 2 * x1) % p
                                X = (x3, (lam * (x1 - x3) - y1) % p)
                        else:
                            lam = ((Gy - y1) * pow((Gx - x1) % p, -1, p)) % p
                            x3 = (lam * lam - x1 - Gx) % p
                            X = (x3, (lam * (x1 - x3) - y1) % p)
                    a = (a + 1) % r
                elif branch == 1:
                    if X is not None:
                        x1, y1 = X
                        if y1 == 0:
                            X = None
                        else:
                            lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
                            x3 = (lam * lam - 2 * x1) % p
                            X = (x3, (lam * (x1 - x3) - y1) % p)
                    a = (a + a) % r
                    b = (b + b) % r
                else:
                    if X is None:
                        X = Q
                    else:
                        x1, y1 = X
                        if x1 == Qx:
                            if (y1 + Qy) % p == 0:
                                X = None
                            else:
                                lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
                                x3 = (lam * lam - 2 * x1) % p
                                X = (x3, (lam * (x1 - x3) - y1) % p)
                        else:
                            lam = ((Qy - y1) * pow((Qx - x1) % p, -1, p)) % p
                            x3 = (lam * lam - x1 - Qx) % p
                            X = (x3, (lam * (x1 - x3) - y1) % p)
                    b = (b + 1) % r

                prev = seen.get(X)
                if prev is not None:
                    a0, b0 = prev
                    db = (b - b0) % r
                    if db != 0:
                        d_found = ((a0 - a) * pow(db, -1, r)) % r
                        return d_found, steps, restarts
                    restarts += 1
                    break
                seen[X] = (a, b)
        else:
            u_list = []
            v_list = []
            Mx_list = []
            My_list = []
            for j in range(k):
                uj = det_scalar(f"T-8194:multU:{k}:{trial_idx}:{j}{salt}", 1, r - 1)
                vj = det_scalar(f"T-8194:multV:{k}:{trial_idx}:{j}{salt}", 1, r - 1)
                Mj = ec_add(ec_mul_unreduced(uj, G), ec_mul_unreduced(vj, Q))
                while Mj is None:
                    uj = (uj + 1) % r
                    Mj = ec_add(ec_mul_unreduced(uj, G), ec_mul_unreduced(vj, Q))
                u_list.append(uj)
                v_list.append(vj)
                Mx_list.append(Mj[0])
                My_list.append(Mj[1])

            seen = {X: (a, b)}
            steps = 0
            mask = k - 1
            while True:
                steps += 1
                idx = 0 if X is None else (X[0] & mask)
                mx = Mx_list[idx]
                my = My_list[idx]
                if X is None:
                    X = (mx, my)
                else:
                    x1, y1 = X
                    if x1 == mx:
                        if (y1 + my) % p == 0:
                            X = None
                        else:
                            lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
                            x3 = (lam * lam - 2 * x1) % p
                            X = (x3, (lam * (x1 - x3) - y1) % p)
                    else:
                        lam = ((my - y1) * pow((mx - x1) % p, -1, p)) % p
                        x3 = (lam * lam - x1 - mx) % p
                        X = (x3, (lam * (x1 - x3) - y1) % p)
                a = (a + u_list[idx]) % r
                b = (b + v_list[idx]) % r

                prev = seen.get(X)
                if prev is not None:
                    a0, b0 = prev
                    db = (b - b0) % r
                    if db != 0:
                        d_found = ((a0 - a) * pow(db, -1, r)) % r
                        return d_found, steps, restarts
                    restarts += 1
                    break
                seen[X] = (a, b)


def stats(samples: list, norm: float):
    n = len(samples)
    mean = sum(samples) / n
    var = sum((s - mean) ** 2 for s in samples) / (n - 1)
    se = math.sqrt(var / n)
    ratio = mean / norm
    ratio_se = se / norm
    return mean, se, ratio, ratio_se


def main():
    violations = 0
    p_prime = is_prime(P)
    r_prime = is_prime(R)
    exact_N = exact_order_legendre(P, B)
    G = find_generator(P, B)
    unreduced_rG_O = ec_mul_unreduced(R, G) is None
    negG = (G[0], (-G[1]) % P)
    unreduced_rm1G_negG = ec_mul_unreduced(R - 1, G) == negG

    if not (p_prime and r_prime and exact_N == R and unreduced_rG_O and unreduced_rm1G_negG):
        violations += 1

    norm = math.sqrt(math.pi * R / 2.0)

    targets = []
    for i in range(EXTENDED_TRIALS):
        di = det_scalar(f"T-8194:target:{i}", 2, R - 2)
        Qi = ec_mul_unreduced(di, G)
        targets.append((di, Qi))

    result = {
        "b": B,
        "curve": "y^2 = x^3 + 7",
        "exact_order_legendre": exact_N,
        "extended_trials_per_k": EXTENDED_TRIALS,
        "G_x": G[0],
        "G_y": G[1],
        "num_60_trial_blocks": NUM_BLOCKS,
        "p": P,
        "p_is_prime": p_prime,
        "primary_trials_per_k": PRIMARY_TRIALS,
        "r": R,
        "r_is_prime": r_prime,
        "sqrt_pi_r_over_2": round(norm, 6),
        "task_id": "T-8194",
        "theo_delta_16_32_rel": round(1.0 - math.sqrt(30.0 / 31.0), 6),
        "unreduced_rG_eq_O": unreduced_rG_O,
        "unreduced_rm1G_eq_negG": unreduced_rm1G_negG,
    }

    steps_by_k = {}
    prim_ratios = {}
    prim_ses = {}
    ext_ratios = {}
    ext_ses = {}

    for k in PARTITION_SIZES:
        steps_all = []
        verified_prim = 0
        verified_ext = 0
        restarts_ext = 0
        for i in range(EXTENDED_TRIALS):
            di, Qi = targets[i]
            d_found, s, rst = solve_pollard_rho(G, Qi, k, i)
            if d_found == di and ec_mul_unreduced(d_found, G) == Qi:
                verified_ext += 1
                if i < PRIMARY_TRIALS:
                    verified_prim += 1
            else:
                violations += 1
            steps_all.append(s)
            restarts_ext += rst

        steps_by_k[k] = steps_all
        m60, se60, r60, rse60 = stats(steps_all[:PRIMARY_TRIALS], norm)
        m1200, se1200, r1200, rse1200 = stats(steps_all, norm)
        prim_ratios[k] = r60
        prim_ses[k] = rse60
        ext_ratios[k] = r1200
        ext_ses[k] = rse1200

        result[f"k{k}_theo_sqrt_k_over_km1"] = round(math.sqrt(k / (k - 1)), 6)
        result[f"k{k}_60_verified"] = verified_prim
        result[f"k{k}_60_mean_steps"] = round(m60, 4)
        result[f"k{k}_60_se_steps"] = round(se60, 4)
        result[f"k{k}_60_ratio"] = round(r60, 6)
        result[f"k{k}_60_ratio_se"] = round(rse60, 6)

        result[f"k{k}_1200_verified"] = verified_ext
        result[f"k{k}_1200_mean_steps"] = round(m1200, 4)
        result[f"k{k}_1200_se_steps"] = round(se1200, 4)
        result[f"k{k}_1200_ratio"] = round(r1200, 6)
        result[f"k{k}_1200_ratio_se"] = round(rse1200, 6)
        result[f"k{k}_1200_restarts"] = restarts_ext

    # Evaluate across all 20 disjoint 60-trial blocks to measure finite-sample power
    blocks_k3_gt_120 = 0
    blocks_k16_le_105 = 0
    blocks_delta_lt_3pct = 0
    blocks_all_three = 0
    for b_idx in range(NUM_BLOCKS):
        lo = b_idx * PRIMARY_TRIALS
        hi = lo + PRIMARY_TRIALS
        r3_b = (sum(steps_by_k[3][lo:hi]) / PRIMARY_TRIALS) / norm
        r16_b = (sum(steps_by_k[16][lo:hi]) / PRIMARY_TRIALS) / norm
        r32_b = (sum(steps_by_k[32][lo:hi]) / PRIMARY_TRIALS) / norm
        d_b = abs(r32_b - r16_b) / r16_b
        p1 = r3_b > 1.20
        p2 = r16_b <= 1.05
        p3 = d_b < 0.03
        if p1:
            blocks_k3_gt_120 += 1
        if p2:
            blocks_k16_le_105 += 1
        if p3:
            blocks_delta_lt_3pct += 1
        if p1 and p2 and p3:
            blocks_all_three += 1

    delta_60 = abs(prim_ratios[32] - prim_ratios[16]) / prim_ratios[16]
    delta_1200 = abs(ext_ratios[32] - ext_ratios[16]) / ext_ratios[16]
    z_diff_60 = abs(prim_ratios[32] - prim_ratios[16]) / math.hypot(prim_ses[16], prim_ses[32])
    z_diff_1200 = abs(ext_ratios[32] - ext_ratios[16]) / math.hypot(ext_ses[16], ext_ses[32])

    c1_60 = prim_ratios[3] > 1.20
    c2_60 = prim_ratios[16] <= 1.05
    c3_60 = delta_60 < 0.03

    c1_1200 = ext_ratios[3] > 1.20
    c2_1200 = ext_ratios[16] <= 1.05
    c3_1200 = delta_1200 < 0.03

    result["blocks_k3_gt_120"] = blocks_k3_gt_120
    result["blocks_k16_le_105"] = blocks_k16_le_105
    result["blocks_delta_lt_3pct"] = blocks_delta_lt_3pct
    result["blocks_all_three_pass"] = blocks_all_three
    result["delta_16_32_rel_60"] = round(delta_60, 6)
    result["delta_16_32_rel_1200"] = round(delta_1200, 6)
    result["z_diff_16_32_60"] = round(z_diff_60, 4)
    result["z_diff_16_32_1200"] = round(z_diff_1200, 4)
    result["thresh_k3_gt_120_60"] = c1_60
    result["thresh_k16_le_105_60"] = c2_60
    result["thresh_delta_lt_3pct_60"] = c3_60
    result["all_thresholds_pass_60"] = bool(c1_60 and c2_60 and c3_60)
    result["thresh_k3_gt_120_1200"] = c1_1200
    result["thresh_k16_le_105_1200"] = c2_1200
    result["thresh_delta_lt_3pct_1200"] = c3_1200
    result["all_thresholds_pass_1200"] = bool(c1_1200 and c2_1200 and c3_1200)
    result["violations"] = violations

    assert violations == 0, f"Violations: {violations}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
