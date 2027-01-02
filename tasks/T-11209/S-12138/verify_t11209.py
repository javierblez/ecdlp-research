#!/usr/bin/env python3
"""T-11209: R1143.H3 arithmetic checks and deterministic Pollard kangaroo
vs full-range BSGS benchmark on three certified prime-order curves.

Pure-stdlib deterministic script. Curves (inline parameters):
  p=10007 : y^2=x^3+x+28,  r=9851,  P=(2,5425)
  p=40009 : y^2=x^3+x+12,  r=39901, P=(0,12023)
  p=100003: y^2=x^3+x+5,  r=99707, P=(2,13675)
All are certified by primality, nonzero discriminant, exact Legendre point
count #E(F_p)=r, and [r]P=O.

Benchmark: fixed SEED=114303, 20 distinct targets per (curve,width) for
widths W in {r//64, r//16, r//4, r}.  Pollard tame-wild kangaroo uses 16
jump sizes sampled deterministically from a mean-scale table (max jump
~2*sqrt(W)), SHA-256 point hash for the deterministic walk, tame traps
stored in a dictionary, and wild collision recovery n_rec =
(W + tame_dist - wild_dist) mod r verified by [n_rec]P=Q.  Group-operation
counts include jump-table scalar multiplications, [W]P tame start scalar
multiplication, and all tame/wild walk group additions.  Full-range BSGS
counts baby-table additions, [-mP] scalar multiplication, and giant steps.
Reports per-cell success rates (including non-collision trials when the
walk budget is exhausted), mean setup/walk/total ops,
mean_total_ops/sqrt(W), BSGS mean ops, and kangaroo/BSGS ratios.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import hashlib
import json
import math
import random

SEED = 114303
TRIALS = 20
WIDTH_DIVS = ((64, "d64"), (16, "d16"), (4, "d4"), (1, "full"))
CURVES = [
    (10007, 1, 28, 9851, (2, 5425)),
    (40009, 1, 12, 39901, (0, 12023)),
    (100003, 1, 5, 99707, (2, 13675)),
]


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add_counted(P, Q, p, a):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0 or y1 == 0:
            return None, 1
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3), 1


def ec_add(P, Q, p, a):
    return ec_add_counted(P, Q, p, a)[0]


def ec_mul_counted(k, P, p, a):
    R = None
    A = P
    ops = 0
    while k > 0:
        if k & 1:
            R, c = ec_add_counted(R, A, p, a)
            ops += c
        k >>= 1
        if k:
            A, c = ec_add_counted(A, A, p, a)
            ops += c
    return R, ops


def ec_mul(k, P, p, a):
    return ec_mul_counted(k, P, p, a)[0]


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def build_jumps(W, P, p, a, k=16):
    M = max(8, 2 * math.isqrt(W) + 1)
    jrng = random.Random(SEED + 17 * W)
    dvals = sorted(jrng.sample(range(1, M + 1), k))
    jumps = []
    ops = 0
    for d in dvals:
        J, c = ec_mul_counted(d, P, p, a)
        ops += c
        jumps.append((d, J))
    return jumps, ops


def jump_index(pt, k):
    if pt is None:
        return 0
    x, y = pt
    digest = hashlib.sha256(f"{x},{y}".encode()).digest()
    return int.from_bytes(digest[:4], "big") % k


def kangaroo_solve(P, Q, p, a, r, W, jumps):
    k = len(jumps)
    T, setup_start_ops = ec_mul_counted(W, P, p, a)
    tame = {T: 0}
    cur = T
    dist = 0
    walk_ops = 0
    tmax = max(4, 6 * math.isqrt(W) + 4)
    for _ in range(tmax):
        d, J = jumps[jump_index(cur, k)]
        cur = ec_add(cur, J, p, a)
        walk_ops += 1
        dist += d
        if cur not in tame:
            tame[cur] = dist
    cur = Q
    wdist = 0
    wmax = max(8, 12 * math.isqrt(W) + 8) + tmax
    for _ in range(wmax):
        d, J = jumps[jump_index(cur, k)]
        cur = ec_add(cur, J, p, a)
        walk_ops += 1
        wdist += d
        if cur in tame:
            tdist = tame[cur]
            n_rec = (W + tdist - wdist) % r
            if ec_mul_counted(n_rec, P, p, a)[0] == Q:
                return n_rec, walk_ops, setup_start_ops
    return None, walk_ops, setup_start_ops


class BSGSBase:
    def __init__(self, P, p, a, r):
        self.P = P
        self.p = p
        self.a = a
        self.r = r
        self.m = math.isqrt(r) + 1
        self.table = {}
        self.baby_ops = 0
        cur = None
        for j in range(self.m):
            self.table.setdefault(cur, j)
            cur, c = ec_add_counted(cur, P, p, a)
            self.baby_ops += c
        self.neg_mP, self.neg_ops = ec_mul_counted(r - self.m, P, p, a)
        self.table[cur] = self.table.get(cur, self.m)

    def dlog_counted(self, Q):
        cur = Q
        giant_ops = 0
        for i in range(self.m + 2):
            j = self.table.get(cur)
            if j is not None:
                return (i * self.m + j) % self.r, (
                    self.baby_ops + self.neg_ops + giant_ops)
            cur, c = ec_add_counted(cur, self.neg_mP, self.p, self.a)
            giant_ops += c
        return None, self.baby_ops + self.neg_ops + giant_ops


def h3_arithmetic_check():
    checked = passed = 0
    for c_int in (1, 2, 3):
        for c_gs in (0, 1, 2):
            for W in (0, 1, 2, 3, 5, 8):
                for r in range(0, c_int * W + 1):
                    for Wdp in range(0, 6):
                        if 4 * W <= c_gs * Wdp * Wdp:
                            checked += 1
                            ok = (4 * r <= c_int * c_gs * Wdp * Wdp)
                            if r <= W:
                                ok = ok and (2 * r <= Wdp * Wdp
                                             and r <= Wdp * Wdp)
                            if ok:
                                passed += 1
    return checked, passed


def main():
    out = {
        "task": "T-11209",
        "seed": SEED,
        "trials_per_cell": TRIALS,
        "curves_checked": len(CURVES),
        "widths_per_curve": len(WIDTH_DIVS),
        "all_curves_certified": True,
        "all_bsgs_recovered": True,
        "all_kangaroo_successes_verified": True,
        "all_short_interval_cells_100pct": True,
        "kangaroo_failure_count": 0,
        "total_bsgs_targets": 0,
        "total_bsgs_recoveries": 0,
        "total_kangaroo_trials": 0,
        "total_kangaroo_successes": 0,
    }
    max_ratio = 0.0
    min_ratio = None
    sum_success = 0
    for (p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        exact_order = point_count(p, a, b)
        cert = (
            is_prime(p) and is_prime(r) and p > 3 and r != p
            and (4 * a ** 3 + 27 * b * b) % p != 0
            and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
            and exact_order == r
            and ec_mul(r, P, p, a) is None
        )
        if not cert:
            out["all_curves_certified"] = False
        out[f"{pref}_r"] = r
        out[f"{pref}_exact_point_count"] = exact_order
        out[f"{pref}_certified"] = cert
        out[f"{pref}_sqrt_r"] = round(math.sqrt(r), 6)
        # Full-range BSGS baseline on deterministic full-range targets.
        bsgs = BSGSBase(P, p, a, r)
        rng_full = random.Random(SEED + p + 900)
        ns_full = rng_full.sample(range(1, r), TRIALS)
        bsgs_ops_list = []
        for n in ns_full:
            Q = ec_mul(n, P, p, a)
            n_rec, ops = bsgs.dlog_counted(Q)
            out["total_bsgs_targets"] += 1
            if n_rec == n and ec_mul(n_rec, P, p, a) == Q:
                out["total_bsgs_recoveries"] += 1
            else:
                out["all_bsgs_recovered"] = False
            bsgs_ops_list.append(ops)
        bsgs_mean = sum(bsgs_ops_list) / len(bsgs_ops_list)
        out[f"{pref}_bsgs_mean_ops"] = round(bsgs_mean, 4)
        out[f"{pref}_bsgs_max_ops"] = max(bsgs_ops_list)
        out[f"{pref}_bsgs_min_ops"] = min(bsgs_ops_list)
        for div, tag in WIDTH_DIVS:
            W = r // div if div > 1 else r
            if W < 1:
                W = 1
            cpref = f"{pref}_{tag}"
            jumps, jump_setup_ops = build_jumps(W, P, p, a)
            rng = random.Random(SEED + p * 13 + div)
            ns = rng.sample(range(1, W), TRIALS)
            successes = 0
            setup_ops_list = []
            walk_ops_list = []
            total_ops_list = []
            same_bsgs_ops = []
            for n in ns:
                Q = ec_mul(n, P, p, a)
                n_rec, walk_ops, start_ops = kangaroo_solve(
                    P, Q, p, a, r, W, jumps)
                setup_ops = jump_setup_ops + start_ops
                total_ops = setup_ops + walk_ops
                setup_ops_list.append(setup_ops)
                walk_ops_list.append(walk_ops)
                total_ops_list.append(total_ops)
                out["total_kangaroo_trials"] += 1
                if n_rec is not None:
                    if n_rec == n and ec_mul(n_rec, P, p, a) == Q:
                        successes += 1
                        out["total_kangaroo_successes"] += 1
                    else:
                        out["all_kangaroo_successes_verified"] = False
                else:
                    out["kangaroo_failure_count"] += 1
                bn_rec, bops = bsgs.dlog_counted(Q)
                out["total_bsgs_targets"] += 1
                if bn_rec == n and ec_mul(bn_rec, P, p, a) == Q:
                    out["total_bsgs_recoveries"] += 1
                else:
                    out["all_bsgs_recovered"] = False
                same_bsgs_ops.append(bops)
            mean_setup = sum(setup_ops_list) / TRIALS
            mean_walk = sum(walk_ops_list) / TRIALS
            mean_total = sum(total_ops_list) / TRIALS
            mean_same_bsgs = sum(same_bsgs_ops) / len(same_bsgs_ops)
            ratio_sqrt = mean_total / math.sqrt(W)
            ratio_bsgs = mean_total / mean_same_bsgs if mean_same_bsgs else 0.0
            sum_success += successes
            if ratio_sqrt > max_ratio:
                max_ratio = ratio_sqrt
            if min_ratio is None or ratio_sqrt < min_ratio:
                min_ratio = ratio_sqrt
            out[f"{cpref}_W"] = W
            out[f"{cpref}_successes"] = successes
            out[f"{cpref}_success_rate"] = round(successes / TRIALS, 6)
            out[f"{cpref}_mean_setup_ops"] = round(mean_setup, 4)
            out[f"{cpref}_mean_walk_ops"] = round(mean_walk, 4)
            out[f"{cpref}_mean_total_ops"] = round(mean_total, 4)
            out[f"{cpref}_kangaroo_over_sqrt_W"] = round(ratio_sqrt, 6)
            out[f"{cpref}_bsgs_same_targets_mean_ops"] = round(
                mean_same_bsgs, 4)
            out[f"{cpref}_kangaroo_over_bsgs_same_targets"] = round(
                ratio_bsgs, 6)
            out[f"{cpref}_kangaroo_over_bsgs_full_range_baseline"] = round(
                mean_total / bsgs_mean, 6)
            if div > 1 and successes != TRIALS:
                out["all_short_interval_cells_100pct"] = False
    h3_checked, h3_passed = h3_arithmetic_check()
    out["h3_grid_cases_checked"] = h3_checked
    out["h3_grid_cases_passed"] = h3_passed
    out["max_kangaroo_over_sqrt_W"] = round(max_ratio, 6)
    out["min_kangaroo_over_sqrt_W"] = round(
        min_ratio if min_ratio is not None else 0.0, 6)
    out["overall_kangaroo_success_rate"] = round(
        out["total_kangaroo_successes"] /
        out["total_kangaroo_trials"], 6)
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_bsgs_recovered"]
        and out["all_kangaroo_successes_verified"]
        and h3_checked == h3_passed
        and out["total_bsgs_targets"] ==
            len(CURVES) * (TRIALS + len(WIDTH_DIVS) * TRIALS)
        and out["total_kangaroo_trials"] ==
            len(CURVES) * len(WIDTH_DIVS) * TRIALS)
    print("T-11209 R1143.H3 Pollard kangaroo vs full-range BSGS benchmark")
    print("curve  p       r      Wtag  W     succ  mean_setup mean_walk "
          "mean_total total/sqrtW ratio_BSGS")
    for (p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        for div, tag in WIDTH_DIVS:
            cp = f"{pref}_{tag}"
            print(f"{p:>6} {p:>7} {r:>6} {tag:>5} {out[cp+'_W']:>5} "
                  f"{out[cp+'_successes']:>2}/{TRIALS} "
                  f"{out[cp+'_mean_setup_ops']:>10.2f} "
                  f"{out[cp+'_mean_walk_ops']:>9.2f} "
                  f"{out[cp+'_mean_total_ops']:>10.2f} "
                  f"{out[cp+'_kangaroo_over_sqrt_W']:>10.3f} "
                  f"{out[cp+'_kangaroo_over_bsgs_same_targets']:>10.3f}")
    print(f"h3_grid={h3_checked}/{h3_passed} "
          f"kangaroo_recoveries={out['total_kangaroo_successes']}/"
          f"{out['total_kangaroo_trials']} "
          f"bsgs_recoveries={out['total_bsgs_recoveries']}/"
          f"{out['total_bsgs_targets']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
