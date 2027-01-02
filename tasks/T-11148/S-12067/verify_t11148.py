#!/usr/bin/env python3
"""T-11148: R1138 Step 3 deterministic 2-point factor-base index-calculus
benchmark vs BSGS on three certified prime-order curves.

Curves:
  (1009, 1, 14, r=1013, P=(0,584)),
  (4001, 1, 27, r=4019, P=(1,921)),
  (16001, 1, 26, r=15859, P=(2,6)).
For each curve and B near r^(1/3) (factors 0.8, 1.0, 1.25), the script:
  * certifies p,r prime, discriminant nonzero, exact point count = r,
    P on curve, [r]P=O;
  * forms factor base P_i=[i]P (i=1..B) and precomputes all unordered pair
    sums P_i+P_j (pair-sum additions = B(B+1)/2);
  * draws deterministic target scalars k, tests Q=[k]P against the pair-sum
    table until B+1 distinct relations Q=P_i+P_j with k==i+j mod r are found,
    recording empirical trial count N_rel and verifying each relation;
  * sets W_la = w*B^2 (w=1), W_ic = N_rel + W_la;
  * measures exact counted BSGS additions averaged over deterministic targets
    and checks W_ic^3 >= 3*r^2 and W_ic > W_bsgs.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
import random

CURVES = [
    (1009, 1, 14, 1013, (0, 584)),
    (4001, 1, 27, 4019, (1, 921)),
    (16001, 1, 26, 15859, (2, 6)),
]
B_FACTORS = (0.8, 1.0, 1.25)


def is_prime(n):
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


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    rr = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        rr = rr * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return rr


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul_counted(k, P, p, a):
    R = None
    A = P
    cnt = 0
    while k:
        if k & 1:
            R = ec_add(R, A, p, a)
            cnt += 1
        k >>= 1
        if k:
            A = ec_add(A, A, p, a)
            cnt += 1
    return R, cnt


def ec_mul(k, P, p, a):
    Pnt, _ = ec_mul_counted(k, P, p, a)
    return Pnt


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def bsgs_counted(P, Q, p, a, r):
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    cnt = 0
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        if j + 1 < m:
            cur = ec_add(cur, P, p, a)
            cnt += 1
    mP, cm = ec_mul_counted(m, P, p, a)
    cnt += cm
    factor = ec_neg(mP, p)
    gamma = Q
    for i in range(m + 1):
        j = table.get(gamma)
        if j is not None:
            return (i * m + j) % r, cnt
        gamma = ec_add(gamma, factor, p, a)
        cnt += 1
    return None, cnt


def main():
    out = {
        "task": "T-11148",
        "curves_checked": len(CURVES),
        "all_curves_certified": True,
        "all_relations_verified": True,
        "all_bsgs_recovered": True,
        "all_Wic_cube_ge_3r2": True,
        "all_Wic_gt_Wbsgs": True,
        "total_relation_trials": 0,
        "total_bsgs_checks": 0,
    }
    for (p, a, b, r, P) in CURVES:
        cid = f"p{p}"
        cert = (is_prime(p) and is_prime(r) and p > 3
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and point_count(p, a, b) == r
                and (P[1] ** 2 - (P[0] ** 3 + a * P[0] + b)) % p == 0
                and ec_mul(r, P, p, a) is None)
        out[f"{cid}_p"] = p
        out[f"{cid}_a"] = a
        out[f"{cid}_b"] = b
        out[f"{cid}_r"] = r
        out[f"{cid}_Px"] = P[0]
        out[f"{cid}_Py"] = P[1]
        out[f"{cid}_certified"] = cert
        if not cert:
            out["all_curves_certified"] = False
        # BSGS baseline: counted additions averaged over deterministic targets.
        bsgs_total = 0
        bsgs_samples = 6
        for j in range(bsgs_samples):
            k = 7 + 13 * j
            Q = ec_mul(k, P, p, a)
            rec, cnt = bsgs_counted(P, Q, p, a, r)
            out["total_bsgs_checks"] += 1
            if rec != k % r:
                out["all_bsgs_recovered"] = False
            bsgs_total += cnt
        bsgs_mean = bsgs_total / bsgs_samples
        out[f"{cid}_bsgs_mean_adds"] = round(bsgs_mean, 4)
        r13 = round(r ** (1.0 / 3.0))
        for fac in B_FACTORS:
            B = max(2, int(round(fac * r ** (1.0 / 3.0))))
            pref = f"{cid}_B{B}"
            # Generic deterministic factor base: distinct random-ish scalars.
            ns = []
            used_n = set()
            idx = 0
            while len(ns) < B:
                h = int.from_bytes(hashlib.sha256(
                    f"T-11148|factor|{p}|{idx}".encode()).digest(), "big")
                n_i = 1 + (h % (r - 1))
                idx += 1
                if n_i not in used_n:
                    used_n.add(n_i)
                    ns.append(n_i)
            fb = [ec_mul(n_i, P, p, a) for n_i in ns]
            assert len(set(fb)) == B
            # Pair-sum table for i<=j.
            pair_table = {}
            pair_adds = 0
            for i in range(B):
                for j in range(i, B):
                    S = ec_add(fb[i], fb[j], p, a)
                    pair_adds += 1
                    if S is not None:
                        pair_table.setdefault(S, []).append((i, j))
            # Relation collection: wait for B+1 distinct successful trials.
            rng = random.Random(113800 + p * 100 + B)
            got = {}
            trials = 0
            max_trials = 1000000
            verified = 0
            while len(got) < B + 1 and trials < max_trials:
                trials += 1
                k = rng.randrange(1, r)
                Q = ec_mul(k, P, p, a)
                pairs = pair_table.get(Q)
                if not pairs:
                    continue
                for (i, j) in pairs:
                    if (i, j) in got:
                        continue
                    if k % r != (ns[i] + ns[j]) % r:
                        continue
                    if ec_add(fb[i], fb[j], p, a) != Q:
                        continue
                    got[(i, j)] = k
                    verified += 1
                    break
            out["total_relation_trials"] += trials
            w = 1
            W_la = w * B * B
            W_ic = trials + W_la
            cube_ok = W_ic ** 3 >= 3 * r * r
            gt_bsgs = W_ic > bsgs_mean
            if not cube_ok:
                out["all_Wic_cube_ge_3r2"] = False
            if not gt_bsgs:
                out["all_Wic_gt_Wbsgs"] = False
            if verified < B + 1:
                out["all_relations_verified"] = False
            out[f"{pref}_B"] = B
            out[f"{pref}_r_cuberoot_round"] = r13
            out[f"{pref}_pair_sum_adds"] = pair_adds
            out[f"{pref}_N_rel_trials"] = trials
            out[f"{pref}_relations_verified"] = verified
            out[f"{pref}_w"] = w
            out[f"{pref}_W_la"] = W_la
            out[f"{pref}_W_ic"] = W_ic
            out[f"{pref}_W_ic_cube_ge_3r2"] = cube_ok
            out[f"{pref}_W_ic_gt_W_bsgs"] = gt_bsgs
            out[f"{pref}_W_ic_cuberoot_over_r2third"] = round(
                W_ic / (r ** (2.0 / 3.0)), 4)
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_relations_verified"]
        and out["all_bsgs_recovered"]
        and out["all_Wic_cube_ge_3r2"]
        and out["all_Wic_gt_Wbsgs"])
    print("T-11148 2-point factor-base index-calculus benchmark vs BSGS")
    for (p, a, b, r, P) in CURVES:
        cid = f"p{p}"
        print(f"curve p={p} r={r} bsgs_mean={out[cid+'_bsgs_mean_adds']}")
        for fac in B_FACTORS:
            B = max(2, int(round(fac * r ** (1.0 / 3.0))))
            pref = f"{cid}_B{B}"
            print(f"  B={B}: N_rel={out[pref+'_N_rel_trials']} "
                  f"W_la={out[pref+'_W_la']} W_ic={out[pref+'_W_ic']} "
                  f"cube_ok={out[pref+'_W_ic_cube_ge_3r2']} "
                  f"gt_bsgs={out[pref+'_W_ic_gt_W_bsgs']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
