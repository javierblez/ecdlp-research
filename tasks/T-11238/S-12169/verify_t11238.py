#!/usr/bin/env python3
"""T-11238: ECDLP.R1145.H3 checks and deterministic pure-Python
Pedersen opening-collision extraction / BSGS-backed binding-attack
work-scaling benchmark.

Curves (all parameters inline):
  E1/F_10007 : y^2 = x^3 + x + 28,  r=9851,  P=(2, 5425)
  E2/F_40009 : y^2 = x^3 + x + 12,  r=39901, P=(0, 12023)
  E3/F_100003: y^2 = x^3 + x + 5,   r=99707, P=(2, 13675)

Each curve is certified by primality of p,r, p>3, r!=p, nonzero
discriminant, P in E, [r]P=O, and exact Legendre point count #E=r.

For 3 deterministic seeds x 10 trials per curve (90 trials total):
  * target Q=[n]P (n sampled deterministically in 1..r-1);
  * one-call BSGS (setup per curve, search per target) recovers n_bsgs;
  * Pedersen commitment collision is formed from (m1,rho1) and
    (m2,rho2) with rho1-rho2 != 0 mod r and
    m2 = m1 + (rho1-rho2)*n_bsgs mod r;
  * actual group commitments C1=[m1]P+[rho1]Q and C2=[m2]P+[rho2]Q
    are checked equal;
  * H1 extraction n_rec=(m2-m1)*(rho1-rho2)^(-1) mod r is checked
    equal to n and [n_rec]P=Q;
  * counts group operations:
      BSGS single-target work = table setup + giant-step search,
      C_ext = group ops for C1,C2 construction/equality and [n_rec]P=Q,
      binding-attack total = BSGS work + C_ext,
    and compares per-curve/pooled means to sqrt(r).

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import json
import math
import random

SEEDS = (114501, 114502, 114503)
TRIALS_PER_SEED = 10
SINGLE_CALL_K = 1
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


class BSGSBase:
    def __init__(self, P, p, a, r):
        self.P = P
        self.p = p
        self.a = a
        self.r = r
        self.m = math.isqrt(r) + 1
        self.table = {}
        self.setup_ops = 0
        cur = None
        for j in range(self.m):
            if cur not in self.table:
                self.table[cur] = j
            cur, c = ec_add_counted(cur, P, p, a)
            self.setup_ops += c
        self.neg_mP, neg_ops = ec_mul_counted(r - self.m, P, p, a)
        self.setup_ops += neg_ops

    def search_counted(self, Q):
        cur = Q
        ops = 0
        for i in range(self.m + 2):
            j = self.table.get(cur)
            if j is not None:
                return (i * self.m + j) % self.r, ops
            cur, c = ec_add_counted(cur, self.neg_mP, self.p, self.a)
            ops += c
        return None, ops


def h3_grid_check():
    checked = passed = 0
    for r in range(0, 61):
        for c in range(0, 4):
            for k0 in range(0, 5):
                for K in range(0, k0 + 1):
                    for Wbind in range(0, 8):
                        if 4 * c * K * K * Wbind * Wbind >= r:
                            checked += 1
                            ok = 4 * c * k0 * k0 * Wbind * Wbind >= r
                            if k0 == 1:
                                ok = ok and (4 * c * Wbind * Wbind >= r)
                            if ok:
                                passed += 1
    return checked, passed


def main():
    out = {
        "task": "T-11238",
        "seeds_tested": len(SEEDS),
        "trials_per_seed": TRIALS_PER_SEED,
        "single_call_k": SINGLE_CALL_K,
        "curves_tested": len(CURVES),
        "all_curves_certified": True,
        "all_bsgs_recoveries_ok": True,
        "all_pedersen_collisions_ok": True,
        "all_extractions_exact": True,
        "all_witness_group_checks_ok": True,
        "total_trials": 0,
        "total_bsgs_recoveries": 0,
        "total_pedersen_collisions_ok": 0,
        "total_extraction_successes": 0,
        "total_witness_group_checks_ok": 0,
        "total_bsgs_setup_ops": 0,
        "total_bsgs_search_ops": 0,
        "total_bsgs_work_ops": 0,
        "total_c_ext_ops": 0,
        "total_attack_work_ops": 0,
        "measurement_scope": "bsgs_backed_synthetic_pedersen_collision_work",
    }
    curve_weighted_attack_sum = 0.0
    curve_weighted_sqrt_sum = 0.0
    curve_weighted_bsgs_ratio_sum = 0.0
    for (p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        sqrt_r = math.sqrt(r)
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
        out[f"{pref}_certified"] = bool(cert)
        out[f"{pref}_r"] = r
        out[f"{pref}_exact_point_count"] = exact_order
        out[f"{pref}_sqrt_r"] = round(sqrt_r, 6)
        bsgs = BSGSBase(P, p, a, r)
        out[f"{pref}_bsgs_setup_ops"] = bsgs.setup_ops
        out[f"{pref}_bsgs_m"] = bsgs.m
        out["total_bsgs_setup_ops"] += bsgs.setup_ops
        trials_curve = 0
        bsgs_rec_curve = 0
        collisions_curve = 0
        extract_curve = 0
        witness_curve = 0
        search_sum = bsgs_work_sum = c_ext_sum = attack_sum = 0
        for seed in SEEDS:
            rng = random.Random(seed + p * 1013)
            for _ in range(TRIALS_PER_SEED):
                n = rng.randrange(1, r)
                Q, _ = ec_mul_counted(n, P, p, a)
                n_bsgs, search_ops = bsgs.search_counted(Q)
                bsgs_ok = (n_bsgs == n and ec_mul(n_bsgs, P, p, a) == Q)
                if bsgs_ok:
                    bsgs_rec_curve += 1
                    out["total_bsgs_recoveries"] += 1
                else:
                    out["all_bsgs_recoveries_ok"] = False
                # Pedersen collision using recovered witness n_bsgs.
                m1 = rng.randrange(0, r)
                rho1 = rng.randrange(0, r)
                rho2 = rng.randrange(0, r)
                delta = (rho1 - rho2) % r
                while delta == 0:
                    rho2 = (rho2 + 1) % r
                    delta = (rho1 - rho2) % r
                dinv = pow(delta, r - 2, r)
                m2 = (m1 + delta * (n_bsgs if n_bsgs is not None else 0)) % r
                # Counted construction/equality of group commitments.
                m1P, o1 = ec_mul_counted(m1, P, p, a)
                rho1Q, o2 = ec_mul_counted(rho1, Q, p, a)
                C1, o3 = ec_add_counted(m1P, rho1Q, p, a)
                m2P, o4 = ec_mul_counted(m2, P, p, a)
                rho2Q, o5 = ec_mul_counted(rho2, Q, p, a)
                C2, o6 = ec_add_counted(m2P, rho2Q, p, a)
                collision_ok = (C1 == C2 and C1 is not None)
                if collision_ok:
                    collisions_curve += 1
                    out["total_pedersen_collisions_ok"] += 1
                else:
                    out["all_pedersen_collisions_ok"] = False
                n_rec = ((m2 - m1) % r) * dinv % r
                witnessP, o7 = ec_mul_counted(n_rec, P, p, a)
                witness_ok = (witnessP == Q)
                if witness_ok:
                    witness_curve += 1
                    out["total_witness_group_checks_ok"] += 1
                else:
                    out["all_witness_group_checks_ok"] = False
                extraction_ok = (
                    bsgs_ok and collision_ok and witness_ok
                    and n_bsgs == n and n_rec == n
                )
                if extraction_ok:
                    extract_curve += 1
                    out["total_extraction_successes"] += 1
                else:
                    out["all_extractions_exact"] = False
                c_ext_ops = o1 + o2 + o3 + o4 + o5 + o6 + o7
                bsgs_work = bsgs.setup_ops + search_ops
                attack_work = bsgs_work + c_ext_ops
                trials_curve += 1
                search_sum += search_ops
                bsgs_work_sum += bsgs_work
                c_ext_sum += c_ext_ops
                attack_sum += attack_work
                out["total_bsgs_search_ops"] += search_ops
                out["total_bsgs_work_ops"] += bsgs_work
                out["total_c_ext_ops"] += c_ext_ops
                out["total_attack_work_ops"] += attack_work
        out["total_trials"] += trials_curve
        out[f"{pref}_trials"] = trials_curve
        out[f"{pref}_bsgs_recoveries"] = bsgs_rec_curve
        out[f"{pref}_pedersen_collisions_ok"] = collisions_curve
        out[f"{pref}_extraction_successes"] = extract_curve
        out[f"{pref}_witness_checks_ok"] = witness_curve
        mean_search = search_sum / trials_curve
        mean_bsgs_work = bsgs_work_sum / trials_curve
        mean_c_ext = c_ext_sum / trials_curve
        mean_attack = attack_sum / trials_curve
        out[f"{pref}_mean_bsgs_search_ops"] = round(mean_search, 6)
        out[f"{pref}_mean_bsgs_work_ops"] = round(mean_bsgs_work, 6)
        out[f"{pref}_mean_c_ext_ops"] = round(mean_c_ext, 6)
        out[f"{pref}_mean_binding_attack_work_ops"] = round(mean_attack, 6)
        out[f"{pref}_bsgs_work_over_sqrt_r"] = round(
            mean_bsgs_work / sqrt_r, 6)
        out[f"{pref}_binding_attack_over_sqrt_r"] = round(
            mean_attack / sqrt_r, 6)
        curve_weighted_attack_sum += mean_attack * trials_curve
        curve_weighted_sqrt_sum += sqrt_r * trials_curve
        curve_weighted_bsgs_ratio_sum += (
            mean_bsgs_work / sqrt_r) * trials_curve
    h3_checked, h3_passed = h3_grid_check()
    out["h3_grid_checked"] = h3_checked
    out["h3_grid_passed"] = h3_passed
    out["mean_bsgs_search_ops_all"] = round(
        out["total_bsgs_search_ops"] / out["total_trials"], 6)
    out["mean_bsgs_work_ops_all"] = round(
        out["total_bsgs_work_ops"] / out["total_trials"], 6)
    out["mean_c_ext_ops_all"] = round(
        out["total_c_ext_ops"] / out["total_trials"], 6)
    out["mean_binding_attack_work_ops_all"] = round(
        out["total_attack_work_ops"] / out["total_trials"], 6)
    out["mean_sqrt_r_all"] = round(
        curve_weighted_sqrt_sum / out["total_trials"], 6)
    out["mean_bsgs_work_over_sqrt_r_all"] = round(
        curve_weighted_bsgs_ratio_sum / out["total_trials"], 6)
    out["mean_binding_attack_over_sqrt_r_all"] = round(
        curve_weighted_attack_sum /
        curve_weighted_sqrt_sum, 6)
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_bsgs_recoveries_ok"]
        and out["all_pedersen_collisions_ok"]
        and out["all_extractions_exact"]
        and out["all_witness_group_checks_ok"]
        and out["total_trials"] ==
            len(CURVES) * len(SEEDS) * TRIALS_PER_SEED
        and out["total_bsgs_recoveries"] == out["total_trials"]
        and out["total_pedersen_collisions_ok"] == out["total_trials"]
        and out["total_extraction_successes"] == out["total_trials"]
        and out["total_witness_group_checks_ok"] == out["total_trials"]
        and out["h3_grid_checked"] == out["h3_grid_passed"])
    print("T-11238 R1145.H3 Pedersen collision extraction / BSGS attack "
          "work benchmark")
    print("curve p      r      sqrt_r trials succ mean_bsgs_work "
          "mean_c_ext mean_attack attack/sqrt_r bsgs/sqrt_r")
    for (p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        print(f"{p:>6} {p:>7} {r:>6} "
              f"{out[pref+'_sqrt_r']:>7.2f} "
              f"{out[pref+'_trials']:>6} "
              f"{out[pref+'_extraction_successes']:>4} "
              f"{out[pref+'_mean_bsgs_work_ops']:>14.3f} "
              f"{out[pref+'_mean_c_ext_ops']:>10.3f} "
              f"{out[pref+'_mean_binding_attack_work_ops']:>11.3f} "
              f"{out[pref+'_binding_attack_over_sqrt_r']:>12.4f} "
              f"{out[pref+'_bsgs_work_over_sqrt_r']:>10.4f}")
    print(f"h3_grid={h3_checked}/{h3_passed} "
          f"trials={out['total_extraction_successes']}/"
          f"{out['total_trials']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
