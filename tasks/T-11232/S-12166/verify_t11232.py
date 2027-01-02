#!/usr/bin/env python3
"""T-11232: ECDLP.R1144.H3 arithmetic checks and deterministic pure-Python
Schnorr forking extraction vs. BSGS group-operation benchmark.

Curves (all parameters inline):
  E1/F_10007 : y^2 = x^3 + x + 28,  r=9851,  P=(2, 5425)
  E2/F_40009 : y^2 = x^3 + x + 12,  r=39901, P=(0, 12023)
  E3/F_100003: y^2 = x^3 + x + 5,   r=99707, P=(2, 13675)

Each curve is certified by:
  p prime, r prime, p > 3, r != p, nonzero discriminant,
  P on curve, [r]P = O, and exact Legendre point count #E(F_p) = r.

Schnorr special-soundness extraction verification:
  For 3 deterministic seeds x 10 trials per curve (90 trials total):
  sample n,k,c1,c2 in Z_r with c2-c1 != 0 mod r; form
  Q=[n]P, R=[k]P, s1=k+c1*n mod r, s2=k+c2*n mod r;
  verify group transcript equations [s_i]P = R + [c_i]Q for both i;
  extract n_rec = (s2-s1)*(c2-c1)^(-1) mod r;
  verify n_rec=n and [n_rec]P=Q.

Group-operation benchmark:
  W_adv = counted group additions/doublings in commitment R=[k]P;
  C_ext = counted group ops to verify both transcript equations and
          check [n_rec]P=Q (two scalar muls + one add per transcript
          verification, plus one scalar mul for witness check);
  rewind_total_ops = K_REWIND * W_adv + C_ext with K_REWIND=2
  for the two forked transcripts sharing a commitment.
  Standard BSGS baseline: baby-step table and [-mP] setup per curve,
  m=floor(sqrt(r))+1, counted giant additions per trial target, and exact
  recovery check.  Reports both single-target full-baseline cost
  (setup+search) and batched per-target cost (setup/trials+search).

Deterministic, pure stdlib, no timing keys, flat scalar JSON on the final
stdout line.  Process exits 0 after completing checks.
"""
import json
import math
import random

SEEDS = (114401, 114402, 114403)
TRIALS_PER_SEED = 10
K_REWIND = 2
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
                    for Wadv in range(0, 8):
                        if 4 * c * K * K * Wadv * Wadv >= r:
                            checked += 1
                            ok = 4 * c * k0 * k0 * Wadv * Wadv >= r
                            if k0 == 1:
                                ok = ok and (4 * c * Wadv * Wadv >= r)
                            if ok:
                                passed += 1
    return checked, passed


def main():
    out = {
        "task": "T-11232",
        "seeds_tested": len(SEEDS),
        "trials_per_seed": TRIALS_PER_SEED,
        "rewind_k": K_REWIND,
        "curves_tested": len(CURVES),
        "all_curves_certified": True,
        "all_transcript_equations_ok": True,
        "all_extractions_exact": True,
        "all_witness_group_checks_ok": True,
        "all_bsgs_recoveries_ok": True,
        "total_trials": 0,
        "total_extraction_successes": 0,
        "total_transcript_equation_checks": 0,
        "total_transcript_equations_ok": 0,
        "total_witness_checks": 0,
        "total_witness_checks_ok": 0,
        "total_bsgs_trials": 0,
        "total_bsgs_recoveries": 0,
        "total_w_adv_ops": 0,
        "total_c_ext_ops": 0,
        "total_rewind_total_ops": 0,
        "total_bsgs_setup_ops": 0,
        "total_bsgs_search_ops": 0,
        "measurement_scope": "synthetic_honest_transcript_extraction_overhead",
    }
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
        out[f"{pref}_certified"] = bool(cert)
        out[f"{pref}_r"] = r
        out[f"{pref}_exact_point_count"] = exact_order
        out[f"{pref}_sqrt_r"] = round(math.sqrt(r), 6)
        bsgs = BSGSBase(P, p, a, r)
        out[f"{pref}_bsgs_setup_ops"] = bsgs.setup_ops
        out[f"{pref}_bsgs_m"] = bsgs.m
        out["total_bsgs_setup_ops"] += bsgs.setup_ops
        trials_curve = 0
        recoveries_curve = 0
        transcript_ok_curve = 0
        witness_ok_curve = 0
        w_adv_sum = c_ext_sum = rewind_sum = 0
        bsgs_search_sum = 0
        bsgs_rec_curve = 0
        for seed in SEEDS:
            rng = random.Random(seed + p * 1009)
            for _ in range(TRIALS_PER_SEED):
                n = rng.randrange(1, r)
                k = rng.randrange(1, r)
                c1 = rng.randrange(0, r)
                c2 = rng.randrange(0, r)
                while (c2 - c1) % r == 0:
                    c2 = (c2 + 1) % r
                delta = (c2 - c1) % r
                dinv = pow(delta, r - 2, r)
                Q, _ = ec_mul_counted(n, P, p, a)
                R, w_adv_ops = ec_mul_counted(k, P, p, a)
                s1 = (k + c1 * n) % r
                s2 = (k + c2 * n) % r
                lhs1, o1 = ec_mul_counted(s1, P, p, a)
                c1Q, o2 = ec_mul_counted(c1, Q, p, a)
                rhs1, o3 = ec_add_counted(R, c1Q, p, a)
                lhs2, o4 = ec_mul_counted(s2, P, p, a)
                c2Q, o5 = ec_mul_counted(c2, Q, p, a)
                rhs2, o6 = ec_add_counted(R, c2Q, p, a)
                eq_ok = (lhs1 == rhs1 and lhs2 == rhs2)
                out["total_transcript_equation_checks"] += 2
                if eq_ok:
                    out["total_transcript_equations_ok"] += 2
                    transcript_ok_curve += 2
                else:
                    out["all_transcript_equations_ok"] = False
                n_rec = ((s2 - s1) % r) * dinv % r
                nrecP, o7 = ec_mul_counted(n_rec, P, p, a)
                witness_ok = (nrecP == Q)
                out["total_witness_checks"] += 1
                if witness_ok:
                    out["total_witness_checks_ok"] += 1
                    witness_ok_curve += 1
                else:
                    out["all_witness_group_checks_ok"] = False
                extraction_ok = (n_rec == n and witness_ok and eq_ok)
                if not extraction_ok:
                    out["all_extractions_exact"] = False
                c_ext_ops = o1 + o2 + o3 + o4 + o5 + o6 + o7
                rewind_ops = K_REWIND * w_adv_ops + c_ext_ops
                trials_curve += 1
                recoveries_curve += 1 if extraction_ok else 0
                w_adv_sum += w_adv_ops
                c_ext_sum += c_ext_ops
                rewind_sum += rewind_ops
                out["total_w_adv_ops"] += w_adv_ops
                out["total_c_ext_ops"] += c_ext_ops
                out["total_rewind_total_ops"] += rewind_ops
                # BSGS baseline on the same target Q.
                bn_rec, search_ops = bsgs.search_counted(Q)
                out["total_bsgs_trials"] += 1
                bsgs_search_sum += search_ops
                out["total_bsgs_search_ops"] += search_ops
                if bn_rec == n and ec_mul(bn_rec, P, p, a) == Q:
                    out["total_bsgs_recoveries"] += 1
                    bsgs_rec_curve += 1
                else:
                    out["all_bsgs_recoveries_ok"] = False
        out["total_trials"] += trials_curve
        out["total_extraction_successes"] += recoveries_curve
        out[f"{pref}_trials"] = trials_curve
        out[f"{pref}_extraction_successes"] = recoveries_curve
        out[f"{pref}_transcript_equations_ok"] = transcript_ok_curve
        out[f"{pref}_witness_checks_ok"] = witness_ok_curve
        out[f"{pref}_bsgs_recoveries"] = bsgs_rec_curve
        mean_w_adv = w_adv_sum / trials_curve
        mean_c_ext = c_ext_sum / trials_curve
        mean_rewind = rewind_sum / trials_curve
        mean_search = bsgs_search_sum / trials_curve
        single_bsgs = bsgs.setup_ops + mean_search
        batched_bsgs = bsgs.setup_ops / trials_curve + mean_search
        out[f"{pref}_mean_w_adv_ops"] = round(mean_w_adv, 6)
        out[f"{pref}_mean_c_ext_ops"] = round(mean_c_ext, 6)
        out[f"{pref}_mean_rewind_total_ops"] = round(mean_rewind, 6)
        out[f"{pref}_bsgs_mean_search_ops"] = round(mean_search, 6)
        out[f"{pref}_bsgs_single_target_mean_ops"] = round(
            single_bsgs, 6)
        out[f"{pref}_bsgs_batched_mean_ops"] = round(batched_bsgs, 6)
        out[f"{pref}_rewind_over_sqrt_r"] = round(
            mean_rewind / math.sqrt(r), 6)
        out[f"{pref}_rewind_over_bsgs_single"] = round(
            mean_rewind / single_bsgs, 6)
        out[f"{pref}_rewind_over_bsgs_batched"] = round(
            mean_rewind / batched_bsgs, 6)
    h3_checked, h3_passed = h3_grid_check()
    out["h3_grid_checked"] = h3_checked
    out["h3_grid_passed"] = h3_passed
    out["mean_w_adv_ops_all"] = round(
        out["total_w_adv_ops"] / out["total_trials"], 6)
    out["mean_c_ext_ops_all"] = round(
        out["total_c_ext_ops"] / out["total_trials"], 6)
    out["mean_rewind_total_ops_all"] = round(
        out["total_rewind_total_ops"] / out["total_trials"], 6)
    out["mean_bsgs_search_ops_all"] = round(
        out["total_bsgs_search_ops"] / out["total_bsgs_trials"], 6)
    out["mean_bsgs_single_target_ops_all"] = round(
        sum(out[f"p{p}_bsgs_single_target_mean_ops"] *
            out[f"p{p}_trials"] for (p, _a, _b, _r, _P) in CURVES) /
        out["total_trials"], 6)
    out["mean_bsgs_batched_ops_all"] = round(
        sum(out[f"p{p}_bsgs_batched_mean_ops"] *
            out[f"p{p}_trials"] for (p, _a, _b, _r, _P) in CURVES) /
        out["total_trials"], 6)
    out["mean_rewind_over_bsgs_single_all"] = round(
        out["mean_rewind_total_ops_all"] /
        out["mean_bsgs_single_target_ops_all"], 6)
    out["mean_rewind_over_bsgs_batched_all"] = round(
        out["mean_rewind_total_ops_all"] /
        out["mean_bsgs_batched_ops_all"], 6)
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_transcript_equations_ok"]
        and out["all_extractions_exact"]
        and out["all_witness_group_checks_ok"]
        and out["all_bsgs_recoveries_ok"]
        and out["total_trials"] ==
            len(CURVES) * len(SEEDS) * TRIALS_PER_SEED
        and out["total_extraction_successes"] == out["total_trials"]
        and out["total_transcript_equations_ok"] ==
            out["total_transcript_equation_checks"]
        and out["total_witness_checks_ok"] ==
            out["total_witness_checks"]
        and out["total_bsgs_recoveries"] == out["total_bsgs_trials"]
        and out["total_bsgs_trials"] == out["total_trials"]
        and out["h3_grid_checked"] == out["h3_grid_passed"])
    print("T-11232 R1144.H3 Schnorr forking extraction vs BSGS benchmark")
    print("curve p      r      trials succ mean_Wadv mean_Cext "
          "mean_rewind mean_bsgs_single ratio")
    for (p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        print(f"{p:>6} {p:>7} {r:>6} {out[pref+'_trials']:>6} "
              f"{out[pref+'_extraction_successes']:>4} "
              f"{out[pref+'_mean_w_adv_ops']:>9.3f} "
              f"{out[pref+'_mean_c_ext_ops']:>10.3f} "
              f"{out[pref+'_mean_rewind_total_ops']:>11.3f} "
              f"{out[pref+'_bsgs_single_target_mean_ops']:>16.3f} "
              f"{out[pref+'_rewind_over_bsgs_single']:>6.3f}")
    print(f"h3_grid={h3_checked}/{h3_passed} "
          f"trials={out['total_extraction_successes']}/"
          f"{out['total_trials']} bsgs={out['total_bsgs_recoveries']}/"
          f"{out['total_bsgs_trials']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
