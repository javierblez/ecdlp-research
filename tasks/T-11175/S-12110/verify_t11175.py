#!/usr/bin/env python3
"""T-11175: R1140.H3 preprocessing vs BSGS benchmark (empirical, deterministic).

Pure-stdlib deterministic script on three certified prime-order short-Weierstrass
curves over F_p:
  p=10007  y^2=x^3+x+28, r=9851,  P=(2,5425)
  p=40009  y^2=x^3+x+12, r=39901, P=(0,12023)
  p=100003 y^2=x^3+x+5,  r=99707, P=(2,13675)
For each curve, certifies p,r prime, nonsingular discriminant, exact Legendre
point count #E=r, P on curve, [r]P=O.

For N in {1,4,16}, builds a deterministic distinguished-point (DP) preprocessing
table (DP predicate x mod 4 == 0) of size S approx sqrt(N*r/4), with offline
group work W_pre counted (including step-table scalar multiplications and
sequential point additions).  Online per target runs the same deterministic
16-step walk from Q until hitting the DP table, recovers n mod r, verifies
[n]P=Q, and reports memory S, online-only group work, and total W_pre + online.
Also runs single-instance BSGS on each target with exact group-operation counts
for N=1,4,16 baselines.

The Lean GGM barrier is separate/proved; this script is only an empirical
finite benchmark.  Multi-target DP amortizes W_pre across N targets but N=1
total work remains Omega(sqrt(r)); no o(sqrt(r)) single-instance speedup.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random

SEED = 114003
TARGETS_ALL = 16
NS = (1, 4, 16)
DP_MASK = 3  # x mod 4 == 0, DP density theta ~= 1/4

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


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0 or y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_counted(k, P, p, a):
    R = None
    A = P
    adds = 0
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p, a)
            adds += 1
        k >>= 1
        if k:
            A = ec_add(A, A, p, a)
            adds += 1
    return R, adds


def ec_mul(k, P, p, a):
    return ec_mul_counted(k, P, p, a)[0]


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return p + 1 + sum(chi[(x * x % p * x + a * x + b) % p]
                       for x in range(p))


def certify(p, a, b, r, P):
    return (
        is_prime(p) and is_prime(r) and p > 3 and r != p
        and (4 * a ** 3 + 27 * b * b) % p != 0
        and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        and point_count(p, a, b) == r
        and ec_mul(r, P, p, a) is None
    )


def make_step_table(P, p, a, r, salt):
    rng = random.Random(SEED + salt + p)
    scalars = []
    pts = []
    adds = 0
    seen = set()
    while len(scalars) < 16:
        u = rng.randrange(1, r)
        if u in seen:
            continue
        seen.add(u)
        pt, c = ec_mul_counted(u, P, p, a)
        scalars.append(u)
        pts.append(pt)
        adds += c
    return scalars, pts, adds


def build_dp_table(P, p, a, r, S):
    table = {}
    cur = None
    scalar = 0
    adds = 0
    while len(table) < S:
        cur = ec_add(cur, P, p, a)
        adds += 1
        scalar = (scalar + 1) % r
        if cur is not None and (cur[0] & DP_MASK) == 0:
            if cur not in table:
                table[cur] = scalar
    return table, adds


def dp_online(Q, p, a, r, table, scalars, pts, S):
    total_adds = 0
    max_steps = max(64, 20 * r // S + 64)
    for salt in range(16):
        R = Q
        b = 0
        seen = set()
        for _ in range(max_steps):
            if R in table:
                n_rec = (table[R] - b) % r
                return n_rec, total_adds
            if R is None or R in seen:
                break
            seen.add(R)
            j = (R[0] * 3 + R[1] * 5 + salt * 7) % 16
            R = ec_add(R, pts[j], p, a)
            total_adds += 1
            b = (b + scalars[j]) % r
    return None, total_adds


def bsgs_counted(P, Q, p, a, r):
    m = math.isqrt(r) + 1
    ops = 0
    baby = {}
    cur = None
    for j in range(m):
        baby.setdefault(cur, j)
        cur = ec_add(cur, P, p, a)
        ops += 1
    neg_mP, c = ec_mul_counted(r - m, P, p, a)
    ops += c
    cur = Q
    for i in range(m + 1):
        if cur in baby:
            return (i * m + baby[cur]) % r, ops
        cur = ec_add(cur, neg_mP, p, a)
        ops += 1
    return None, ops


def main():
    out = {
        "task": "T-11175",
        "curves_checked": len(CURVES),
        "seed": SEED,
        "N_values": "1,4,16",
        "dp_predicate": "x mod 4 == 0",
        "proved_GGM_barrier_separate_from_empirical_benchmark": True,
        "all_curves_certified": True,
        "all_dp_recovered": True,
        "all_bsgs_recovered": True,
        "all_total_sq_ge_2Nr": True,
        "total_dp_recoveries": 0,
        "total_bsgs_recoveries": 0,
        "total_targets_evaluated": 0,
        "empirical_only_note": "finite DP/BSGS benchmark; Omega(sqrt r) single-instance barrier is the proved GGM theorem, not inferred asymptotically from these finite curves",
    }
    for (p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        cert = certify(p, a, b, r, P)
        if not cert:
            out["all_curves_certified"] = False
        out[f"{pref}_p"] = p
        out[f"{pref}_a"] = a
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_Px"] = P[0]
        out[f"{pref}_Py"] = P[1]
        out[f"{pref}_certified"] = cert
        out[f"{pref}_ceil_sqrt_r"] = math.isqrt(r) + (
            0 if math.isqrt(r) ** 2 == r else 1)
        rng = random.Random(SEED + p + 777)
        ns = []
        while len(ns) < TARGETS_ALL:
            n = rng.randrange(1, r)
            if n not in ns:
                ns.append(n)
        Qs = [ec_mul(n, P, p, a) for n in ns]
        # Independent BSGS single-instance operation counts for each target.
        bsgs_ops = []
        for n, Q in zip(ns, Qs):
            n_rec, ops = bsgs_counted(P, Q, p, a, r)
            bsgs_ops.append(ops)
            out["total_targets_evaluated"] += 1
            if n_rec == n and ec_mul(n_rec, P, p, a) == Q:
                out["total_bsgs_recoveries"] += 1
            else:
                out["all_bsgs_recovered"] = False
        out[f"{pref}_bsgs_single_ops"] = bsgs_ops[0]
        for N in NS:
            npref = f"{pref}_N{N}"
            S = max(8, math.isqrt((N * r) // 4))
            table, table_adds = build_dp_table(P, p, a, r, S)
            step_scalars, step_pts, step_adds = make_step_table(
                P, p, a, r, salt=100 * N)
            W_pre = table_adds + step_adds
            online_total = 0
            N_rec = 0
            for idx in range(N):
                n_rec, ops = dp_online(
                    Qs[idx], p, a, r, table,
                    step_scalars, step_pts, S)
                online_total += ops
                if n_rec == ns[idx] and ec_mul(n_rec, P, p, a) == Qs[idx]:
                    N_rec += 1
                    out["total_dp_recoveries"] += 1
                else:
                    out["all_dp_recovered"] = False
            total_work = W_pre + online_total
            bsgs_total = sum(bsgs_ops[:N])
            out[f"{npref}_S"] = len(table)
            out[f"{npref}_W_pre"] = W_pre
            out[f"{npref}_online_total"] = online_total
            out[f"{npref}_online_per_target"] = round(online_total / N, 4)
            out[f"{npref}_total_work"] = total_work
            out[f"{npref}_total_work_over_N"] = round(total_work / N, 4)
            out[f"{npref}_bsgs_total_ops_N"] = bsgs_total
            out[f"{npref}_bsgs_per_target"] = round(bsgs_total / N, 4)
            out[f"{npref}_total_work_over_bsgs_N"] = round(
                total_work / bsgs_total, 6)
            out[f"{npref}_total_sq_ge_2Nr"] = (
                total_work * total_work >= 2 * N * r)
            if total_work * total_work < 2 * N * r:
                out["all_total_sq_ge_2Nr"] = False
            out[f"{npref}_recoveries"] = N_rec
    h3_checks = h3_ok = 0
    for c in (1, 2):
        for r in range(0, 61):
            for W in range(0, 61):
                if c * W * W >= 4 * r:
                    h3_checks += 1
                    if W * W >= 2 * r and W * W >= r:
                        h3_ok += 1
    out["h3_arithmetic_cases_checked"] = h3_checks
    out["h3_arithmetic_cases_passed"] = h3_ok
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_dp_recovered"]
        and out["all_bsgs_recovered"]
        and out["all_total_sq_ge_2Nr"]
        and out["total_dp_recoveries"] ==
            3 * sum(NS)
        and out["total_bsgs_recoveries"] ==
            3 * TARGETS_ALL
        and h3_checks == h3_ok)
    out["empirical_status"] = "ok" if out["ok"] else "failed"
    print("T-11175 R1140.H3 DP preprocessing vs BSGS benchmark (empirical)")
    print("curve        N   S   W_pre  online_tot  total_work  BSGS_tot  ratio")
    for (p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        for N in NS:
            npref = f"{pref}_N{N}"
            print(f"{p:<12} {N:>2} {out[npref+'_S']:>4} "
                  f"{out[npref+'_W_pre']:>6} {out[npref+'_online_total']:>10} "
                  f"{out[npref+'_total_work']:>11} "
                  f"{out[npref+'_bsgs_total_ops_N']:>9} "
                  f"{out[npref+'_total_work_over_bsgs_N']:>6}")
    print(f"dp_recoveries={out['total_dp_recoveries']}/{3*sum(NS)} "
          f"bsgs_recoveries={out['total_bsgs_recoveries']}/{3*TARGETS_ALL} "
          f"ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
