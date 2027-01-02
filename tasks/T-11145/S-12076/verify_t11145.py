#!/usr/bin/env python3
"""T-11145: Distinguished-point tail-overhead and linear-parallelism scaling
of van Oorschot-Wiener parallel Pollard's rho on prime-order E(F_p).

Pure stdlib deterministic verifier. On three certified curves:
  E1/F_10007 : y^2=x^3+x+28, r=9851,  P=(2,5425)
  E2/F_20011 : y^2=x^3+x+36, r=19927, P=(1,5325)
  E3/F_40039 : y^2=x^3+x+49, r=39847, P=(2,9502)
for M in {1,4,16}, d in {3,5,7}, N=100 SHA-256 deterministic trials:
target n in {2..r-2}, Q=[n]P; 16-entry Teske step table
S_j=[u_j]P+[v_j]Q with SHA-256-seeded (u_j,v_j); partition j=x(R) mod 16;
DP predicate x(R)==0 mod 2^d. Standard VOW shared-DP walkers run trails in
lockstep; a trail ending at a DP stores its endpoint (with linear coefficients)
and restarts fresh; repeated states within a trail are cycle-aborted and
restarted; first non-trivial DP endpoint collision recovers n mod r.
Reports mean T_wall, SE, theoretical mu_wall=sqrt(pi*r/2)/M+2^d, rel error,
z=(mean-mu)/SE, and M=16 total-work DP penalty (d=7 minus d=3) vs 1920.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math

CURVES = [
    ("E1", 10007, 1, 28, 9851, (2, 5425)),
    ("E2", 20011, 1, 36, 19927, (1, 5325)),
    ("E3", 40039, 1, 49, 39847, (2, 9502)),
]
M_VALUES = (1, 4, 16)
D_VALUES = (3, 5, 7)
N_TRIALS = 100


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


def sha_int(tag):
    return int.from_bytes(hashlib.sha256(tag.encode("ascii")).digest(), "big")


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return p + 1 + sum(chi[(x * x % p * x + a * x + b) % p]
                       for x in range(p))


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, p, a)
        A = ec_add(A, A, p, a)
        k >>= 1
    return R


def make_pow2(P, p, a, nbits):
    out = [P]
    cur = P
    for _ in range(1, nbits):
        cur = ec_add(cur, cur, p, a)
        out.append(cur)
    return out


def mul_pow2(k, pow2, p, a):
    R = None
    i = 0
    while k:
        if k & 1:
            R = ec_add(R, pow2[i], p, a)
        k >>= 1
        i += 1
    return R


def run_trial(cname, p, ca, r, P, powP, M, d, trial):
    n = 2 + (sha_int(f"T-11145|n|{cname}|{trial}") % (r - 3))
    Q = ec_mul(n, P, p, ca)
    powQ = make_pow2(Q, p, ca, r.bit_length() + 1)
    steps = []
    for j in range(16):
        u = sha_int(f"T-11145|step|u|{cname}|{M}|{d}|{trial}|{j}") % r
        v = sha_int(f"T-11145|step|v|{cname}|{M}|{d}|{trial}|{j}") % r
        S = ec_add(mul_pow2(u, powP, p, ca),
                   mul_pow2(v, powQ, p, ca), p, ca)
        steps.append((u, v, S))
    mask = (1 << d) - 1
    dp_table = {}
    starts = 0
    inv_checks = 0
    inv_viol = 0

    def check_inv(a, b, R):
        nonlocal inv_checks, inv_viol
        inv_checks += 1
        lhs = ec_add(mul_pow2(a, powP, p, ca),
                     mul_pow2(b, powQ, p, ca), p, ca)
        if lhs != R:
            inv_viol += 1

    def fresh_walker():
        nonlocal starts
        while True:
            a0 = sha_int(f"T-11145|start|a|{cname}|{M}|{d}|{trial}|{starts}") % r
            b0 = sha_int(f"T-11145|start|b|{cname}|{M}|{d}|{trial}|{starts}") % r
            starts += 1
            R0 = ec_add(mul_pow2(a0, powP, p, ca),
                        mul_pow2(b0, powQ, p, ca), p, ca)
            if R0 is not None:
                check_inv(a0, b0, R0)
                return [R0, a0, b0, {R0}]

    walkers = [fresh_walker() for _ in range(M)]
    recovered = None
    t_wall = None
    max_rounds = 200000
    for t in range(1, max_rounds + 1):
        for w in range(M):
            R, a, b, seen = walkers[w]
            u, v, S = steps[R[0] & 15]
            R2 = ec_add(R, S, p, ca)
            a2 = (a + u) % r
            b2 = (b + v) % r
            if R2 is None:
                walkers[w] = fresh_walker()
                continue
            if (R2[0] & mask) == 0:
                check_inv(a2, b2, R2)
                prev = dp_table.get(R2)
                if prev is not None:
                    pa, pb = prev
                    den = (b2 - pb) % r
                    if den != 0:
                        cand = (pa - a2) * pow(den, r - 2, r) % r
                        if ec_mul(cand, P, p, ca) == Q:
                            recovered = cand
                            t_wall = t
                            break
                    walkers[w] = fresh_walker()
                    continue
                dp_table[R2] = (a2, b2)
                walkers[w] = fresh_walker()
                continue
            if R2 in seen:
                walkers[w] = fresh_walker()
                continue
            seen.add(R2)
            walkers[w] = [R2, a2, b2, seen]
        if recovered is not None:
            break
    return recovered, n, t_wall, inv_checks, inv_viol


def mean_sd(vals):
    n = len(vals)
    m = sum(vals) / n
    var = sum((x - m) ** 2 for x in vals) / (n - 1)
    return m, math.sqrt(var)


def main():
    out = {
        "task": "T-11145",
        "curves_checked": len(CURVES),
        "M_values": ",".join(str(m) for m in M_VALUES),
        "d_values": ",".join(str(d) for d in D_VALUES),
        "N_trials": N_TRIALS,
        "cells": 0,
        "trials_total": 0,
        "recoveries_total": 0,
        "recoveries_ok": True,
        "invariant_checks": 0,
        "invariant_violations": 0,
        "cells_meeting_rel_le_15pct": 0,
        "cells_meeting_abs_z_lt_3": 0,
        "cells_meeting_both": 0,
        "cells_meeting_both_ge_24": False,
        "all_penalties_within_25pct": False,
    }
    all_certified = True
    all_recovered = True
    penalties = {}
    for (cname, p, ca, cb, r, P) in CURVES:
        cert = (is_prime(p) and is_prime(r) and p > 3 and r != p
                and (4 * ca ** 3 + 27 * cb * cb) % p != 0
                and (P[1] * P[1] - (P[0] ** 3 + ca * P[0] + cb)) % p == 0
                and point_count(p, ca, cb) == r
                and ec_mul(r, P, p, ca) is None)
        out[f"{cname}_p"] = p
        out[f"{cname}_a"] = ca
        out[f"{cname}_b"] = cb
        out[f"{cname}_r"] = r
        out[f"{cname}_Px"] = P[0]
        out[f"{cname}_Py"] = P[1]
        out[f"{cname}_certified"] = bool(cert)
        if not cert:
            all_certified = False
        powP = make_pow2(P, p, ca, r.bit_length() + 1)
        cell_means = {}
        for M in M_VALUES:
            for d in D_VALUES:
                pref = f"{cname}_M{M}_d{d}"
                twalls = []
                cell_recovered = 0
                for trial in range(N_TRIALS):
                    rec, n_expected, tw, ic, iv = run_trial(
                        cname, p, ca, r, P, powP, M, d, trial)
                    out["invariant_checks"] += ic
                    out["invariant_violations"] += iv
                    out["trials_total"] += 1
                    if rec is not None and rec == n_expected:
                        cell_recovered += 1
                        out["recoveries_total"] += 1
                    if tw is not None and rec == n_expected:
                        twalls.append(tw)
                if cell_recovered != N_TRIALS or len(twalls) != N_TRIALS:
                    all_recovered = False
                mean_tw, sd_tw = mean_sd(twalls)
                se = sd_tw / math.sqrt(N_TRIALS)
                mu_wall = ((1.0 / M) * math.sqrt(math.pi * r / 2.0)
                           + (2 ** d))
                rel = (mean_tw - mu_wall) / mu_wall
                z = (mean_tw - mu_wall) / se if se > 0 else 0.0
                cell_means[(M, d)] = (mean_tw, se, mu_wall, rel, z)
                out[f"{pref}_mean_Twall"] = round(mean_tw, 6)
                out[f"{pref}_se_Twall"] = round(se, 6)
                out[f"{pref}_mu_wall"] = round(mu_wall, 6)
                out[f"{pref}_rel_error"] = round(rel, 6)
                out[f"{pref}_z_score"] = round(z, 6)
                ok_rel = abs(rel) <= 0.15
                ok_z = abs(z) < 3.0
                out[f"{pref}_rel_le_15pct"] = ok_rel
                out[f"{pref}_abs_z_lt_3"] = ok_z
                out[f"{pref}_pass_both"] = bool(ok_rel and ok_z)
                out[f"{pref}_recoveries"] = cell_recovered
                out["cells"] += 1
                if ok_rel:
                    out["cells_meeting_rel_le_15pct"] += 1
                if ok_z:
                    out["cells_meeting_abs_z_lt_3"] += 1
                if ok_rel and ok_z:
                    out["cells_meeting_both"] += 1
        mean_total_7 = 16.0 * cell_means[(16, 7)][0]
        mean_total_3 = 16.0 * cell_means[(16, 3)][0]
        penalty = mean_total_7 - mean_total_3
        rel_pen = (penalty - 1920.0) / 1920.0
        within = abs(rel_pen) <= 0.25
        penalties[cname] = (penalty, rel_pen, within)
        out[f"{cname}_mean_Ttotal_M16_d7"] = round(mean_total_7, 6)
        out[f"{cname}_mean_Ttotal_M16_d3"] = round(mean_total_3, 6)
        out[f"{cname}_dp_penalty"] = round(penalty, 6)
        out[f"{cname}_dp_penalty_rel_error"] = round(rel_pen, 6)
        out[f"{cname}_dp_penalty_within_25pct"] = within
    out["all_curves_certified"] = all_certified
    out["recoveries_ok"] = bool(
        all_recovered and out["recoveries_total"] == 3 * 3 * 3 * N_TRIALS)
    out["cells_meeting_both_ge_24"] = out["cells_meeting_both"] >= 24
    out["all_penalties_within_25pct"] = all(v[2] for v in penalties.values())
    out["hypothesis_supported"] = bool(
        out["all_curves_certified"]
        and out["recoveries_ok"]
        and out["invariant_violations"] == 0
        and out["cells_meeting_both_ge_24"]
        and out["all_penalties_within_25pct"])
    out["verdict"] = "supports" if out["hypothesis_supported"] else "refutes"
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["trials_total"] == 2700
        and out["cells"] == 27
        and out["recoveries_ok"]
        and out["invariant_violations"] == 0)
    print("T-11145 van Oorschot-Wiener parallel Pollard rho DP scaling census")
    print(f"certified={out['all_curves_certified']} "
          f"recoveries={out['recoveries_total']}/{out['trials_total']} "
          f"inv_checks={out['invariant_checks']} "
          f"inv_viol={out['invariant_violations']} "
          f"cells_both={out['cells_meeting_both']}/27 "
          f"penalties_ok={out['all_penalties_within_25pct']} "
          f"verdict={out['verdict']}")
    for (cname, *_rest) in CURVES:
        print(f"  {cname}: dp_penalty={out[cname+'_dp_penalty']:.2f} "
              f"rel={out[cname+'_dp_penalty_rel_error']:+.4f} "
              f"ok={out[cname+'_dp_penalty_within_25pct']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
