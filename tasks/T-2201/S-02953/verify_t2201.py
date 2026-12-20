#!/usr/bin/env python3
"""Stdlib-only verifier for T-2201: Escape-rule ablation bridge (A=2 negation walk)."""
import base64
import hashlib
import json
import lzma
import math
from pathlib import Path

EXPECTED_DATA_SHA256 = "f40e6b01694fc3ad129613c810e0ad8d05f151697d64683287db924afcf8b854"

REFS_2699 = {
    (14, 1): 20.419, (16, 1): 39.616, (18, 1): 83.461,
    (14, 2):  3.861, (16, 2):  4.815, (18, 2):  6.524,
}
REFS_2722 = {
    (14, 1): 22.892, (16, 1): 44.702, (18, 1): 82.663,
    (14, 2):  4.007, (16, 2):  4.779, (18, 2):  6.345,
}
MASK64 = (1 << 64) - 1


class SplitMix64:
    def __init__(self, seed: int):
        self.state = seed & MASK64

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def randrange(self, lo: int, hi: int) -> int:
        return lo + (self.next_u64() % (hi - lo))


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ci95(vals):
    s = sorted(vals)
    n = len(s)
    return [round(s[int(0.025 * n)], 4), round(s[int(0.975 * n)], 4)]


def main():
    data_path = Path(__file__).resolve().parent / "data_t2201.lzma.b64"
    raw_bytes = data_path.read_bytes()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    assert sha == EXPECTED_DATA_SHA256, f"SHA-256 mismatch: {sha}"

    blob = lzma.decompress(base64.b64decode(b"".join(raw_bytes.split())))
    pack = json.loads(blob.decode("utf-8"))

    arms = pack["arms"]
    curves = pack["curves"]
    targets = pack["targets"]
    rows = pack["rows"]

    # 1. Certify all 10 curves
    curve_errors = 0
    for c in curves:
        p, a, b, r = c["p"], c["a"], c["b"], c["r"]
        P = (c["Px"], c["Py"])
        ok = (
            is_prime(p)
            and is_prime(r)
            and ((4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0)
            and (r * r > 16 * p)
            and (abs(p + 1 - r) <= 2 * math.isqrt(p) + 1)
            and ((P[1] * P[1] - (pow(P[0], 3, p) + a * P[0] + b)) % p == 0)
            and (ec_mul(r, P, a, p) is None)
        )
        if not ok:
            curve_errors += 1

    # 2. Certify all 160 targets Q = [n]P on curve
    target_map = {}
    q_map = {}
    target_errors = 0
    for ci, ti, n_t, seed in targets:
        c = curves[ci]
        P = (c["Px"], c["Py"])
        Q = ec_mul(n_t, P, c["a"], c["p"])
        if Q is None or ((Q[1] * Q[1] - (pow(Q[0], 3, c["p"]) + c["a"] * Q[0] + c["b"])) % c["p"] != 0):
            target_errors += 1
        target_map[(ci, ti)] = n_t
        q_map[(ci, ti)] = Q

    # 3. Verify all 6,720 rows directly ([k_rec]P == Q and k_rec == target_n)
    sqrt_r = [math.sqrt(c["r"]) for c in curves]
    row_errors = 0
    scalars_verified = 0
    cells = {(arm, db, em): [] for arm in arms for db in (14, 16, 18) for em in (1, 2)}

    for rec in rows:
        aid, db, em, ci, ti, adds, dps, esc, bh, l5, cap, udp, krec = rec
        arm = arms[aid]
        n_t = target_map[(ci, ti)]
        c = curves[ci]
        if krec != n_t or adds <= 0 or ec_mul(krec, (c["Px"], c["Py"]), c["a"], c["p"]) != q_map[(ci, ti)]:
            row_errors += 1
        else:
            scalars_verified += 1
        cells[(arm, db, em)].append((ci, adds / sqrt_r[ci], adds, dps, esc, bh, l5, cap, udp))

    assert len(rows) == 6720 and row_errors == 0 and curve_errors == 0 and target_errors == 0

    # 4. Per-arm/cell summary, curve-subset means, 3% flags, escape densities, cap stats
    arm_rand_costs = {}
    arm_det_costs = {}
    arm_rand_s2722 = {}
    arm_rand_s2699 = {}
    arm_esc_rand = {}
    arm_cap_rand = {}
    agree_2699 = {}
    agree_2722 = {}
    cmean = {}

    for arm in arms:
        rc, dc, s0_list, s1_list, er_list, cap_list = [], [], [], [], [], []
        a2699_r = a2699_d = a2722_r = a2722_d = 0
        for em in (1, 2):
            for db in (14, 16, 18):
                rs = cells[(arm, db, em)]
                assert len(rs) == 160
                mu = sum(x[1] for x in rs) / 160.0
                for ci in range(10):
                    vals = [x[1] for x in rs if x[0] == ci]
                    cmean[(arm, db, em, ci)] = sum(vals) / len(vals)
                ok2699 = abs(mu / REFS_2699[(db, em)] - 1.0) <= 0.03
                ok2722 = abs(mu / REFS_2722[(db, em)] - 1.0) <= 0.03
                if em == 1:
                    rc.append(round(mu, 3))
                    s0_list.append(round(sum(x[1] for x in rs if x[0] < 5) / 80.0, 3))
                    s1_list.append(round(sum(x[1] for x in rs if x[0] >= 5) / 80.0, 3))
                    er_list.append(round(sum(x[4] for x in rs) / sum(x[2] for x in rs), 6))
                    cap_list.append(sum(x[7] for x in rs))
                    if ok2699:
                        a2699_r += 1
                    if ok2722:
                        a2722_r += 1
                else:
                    dc.append(round(mu, 3))
                    if ok2699:
                        a2699_d += 1
                    if ok2722:
                        a2722_d += 1
        arm_rand_costs[arm] = rc
        arm_det_costs[arm] = dc
        arm_rand_s2722[arm] = s0_list
        arm_rand_s2699[arm] = s1_list
        arm_esc_rand[arm] = er_list
        arm_cap_rand[arm] = cap_list
        agree_2699[arm] = [a2699_r, a2699_d]
        agree_2722[arm] = [a2722_r, a2722_d]

    # 5. Deterministic SplitMix64 stratified curve-cluster bootstrap (B=4000, seed 22012026)
    rng = SplitMix64(22012026)
    B = 4000
    d0s = [[rng.randrange(0, 5) for _ in range(5)] for _ in range(B)]
    d1s = [[rng.randrange(5, 10) for _ in range(5)] for _ in range(B)]
    dalls = [a + b for a, b in zip(d0s, d1s)]

    rule_rel_pct_rand = {}
    for arm in ("B", "C", "D", "E", "F", "G"):
        out_arm = {}
        for db in (14, 16, 18):
            mA = sum(cmean[("A", db, 1, c)] for c in range(10)) / 10.0
            mX = sum(cmean[(arm, db, 1, c)] for c in range(10)) / 10.0
            pt = round(100.0 * (mX / mA - 1.0), 2)
            boot = [
                100.0 * (sum(cmean[(arm, db, 1, c)] for c in d) / sum(cmean[("A", db, 1, c)] for c in d) - 1.0)
                for d in dalls
            ]
            lo, hi = ci95(boot)
            out_arm[str(db)] = [pt, round(lo, 2), round(hi, 2)]
        rule_rel_pct_rand[arm] = out_arm

    curve_set_7arm_rand = {}
    for db in (14, 16, 18):
        pt = sum(
            sum(cmean[(a, db, 1, c)] for c in range(5)) / 5.0 - sum(cmean[(a, db, 1, c)] for c in range(5, 10)) / 5.0
            for a in arms
        ) / len(arms)
        boot = [
            sum(
                sum(cmean[(a, db, 1, c)] for c in d0) / 5.0 - sum(cmean[(a, db, 1, c)] for c in d1) / 5.0
                for a in arms
            ) / len(arms)
            for d0, d1 in zip(d0s, d1s)
        ]
        lo, hi = ci95(boot)
        curve_set_7arm_rand[str(db)] = [round(pt, 3), round(lo, 3), round(hi, 3)]

    d_dead_share = [
        round(sum(x[6] for x in cells[("D", db, 1)]) / sum(x[2] for x in cells[("D", db, 1)]), 4)
        for db in (14, 16, 18)
    ]

    d_lowers_14_16 = (rule_rel_pct_rand["D"]["14"][0] <= -5.0) and (rule_rel_pct_rand["D"]["16"][0] <= -5.0)
    d_matches_2699_all3 = (agree_2699["D"][0] == 3)
    any_matches_both_rand = any(agree_2699[a][0] == 3 and agree_2722[a][0] == 3 for a in arms)
    any_matches_2722_14_16 = any(
        abs(arm_rand_costs[a][0] / REFS_2722[(14, 1)] - 1.0) <= 0.03
        and abs(arm_rand_costs[a][1] / REFS_2722[(16, 1)] - 1.0) <= 0.03
        for a in arms
    )
    if d_lowers_14_16 and d_matches_2699_all3:
        verdict = "supports"
    elif (not d_lowers_14_16) and (not any_matches_both_rand) and (not any_matches_2722_14_16):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    result = {
        "task": "T-2201",
        "data_sha256": sha,
        "curves_certified": len(curves),
        "curve_errors": curve_errors,
        "targets_verified": len(targets),
        "target_errors": target_errors,
        "arms_tested": len(arms),
        "cells": 42,
        "rows": len(rows),
        "scalars_verified": scalars_verified,
        "row_errors": row_errors,
        "arm_rand_costs": arm_rand_costs,
        "arm_det_costs": arm_det_costs,
        "arm_rand_s2722": arm_rand_s2722,
        "arm_rand_s2699": arm_rand_s2699,
        "arm_esc_rand": arm_esc_rand,
        "arm_cap_rand": arm_cap_rand,
        "d_lag5_16_dead_share": d_dead_share,
        "agree_3pct_2699_rd": agree_2699,
        "agree_3pct_2722_rd": agree_2722,
        "rule_rel_pct_vs_A_rand": rule_rel_pct_rand,
        "curve_set_7arm_diff_rand": curve_set_7arm_rand,
        "verdict": verdict,
    }
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
