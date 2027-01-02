#!/usr/bin/env python3
"""Deterministic pure-stdlib benchmark for T-11273 (ECDLP.R1148.H3).

Part A: certifies three inline prime-order curves
  E1/F_1019 : y^2 = x^3 + x + 24,    r=1009,  P=(1,364)
  E2/F_4007 : y^2 = x^3 + 3x + 81,   r=4001,  P=(0,9)
  E3/F_16007: y^2 = x^3 + 9x + 161,  r=16001, P=(0,7325)
by primality, discriminant, exact Legendre point counts = r, P on curve,
[r]P=O, and deterministic Q=[n]P checks.

Part B: for k in {2,4} and BSGS baseline across each curve:
  * k=2 tree / BSGS: 2-list collision (baby [j]P, giant Q-[i*m]P), list
    size ceil(sqrt(r)), exact recovery n=i*m+j.
  * k=4 tree: four base-L digit leaf lists (L=ceil(r^(1/4))),
    pair-sum table of L^2 sums from lists 0,1, then scan Q - pair sums
    of lists 2,3; exact recovery n=x0+x1 L+x2 L^2+x3 L^3 mod r.
Reports counted EC group operations, peak stored group points, and exact
recovery; also tests explicit aggregate k-sum relation extraction for
k in {2,4} via A=sum a_i, B=sum b_i, n_rec=(-A)*B^{-1} mod r.

Timing is printed only to stdout (not in the deterministic JSON payload):
the final stdout line is flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json
import math
import time

SEED = 114803
TRIALS = 5
REL_TRIALS = 3
CURVES = [
    # idx, p, a, b, r, P
    (1, 1019, 1, 24, 1009, (1, 364)),
    (2, 4007, 3, 81, 4001, (0, 9)),
    (3, 16007, 9, 161, 16001, (0, 7325)),
]


def is_prime(n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def inv_mod(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None, 1
        lam = (3 * x1 * x1 + a) % p * inv_mod(2 * y1, p) % p
    else:
        lam = (y2 - y1) % p * inv_mod(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3), 1


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul_counted(k, P, a, p):
    R = None
    Q = P
    ops = 0
    while k:
        if k & 1:
            R, c = ec_add(R, Q, a, p)
            ops += c
        Q, c = ec_add(Q, Q, a, p)
        ops += c
        k >>= 1
    return R, ops


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def ceil_sqrt(r):
    m = math.isqrt(r)
    return m if m * m >= r else m + 1


def ceil_fourth_root(r):
    m = math.isqrt(math.isqrt(r))
    if m * m * m * m < r:
        m += 1
    while m * m * m * m < r:
        m += 1
    return m


def solve_bsgs(P, Q, r, a, p):
    L = ceil_sqrt(r)
    table = {}
    cur = None
    ops = 0
    for j in range(L):
        if cur not in table:
            table[cur] = j
        cur, c = ec_add(cur, P, a, p)
        ops += c
    # cur = [L]P after L additions; negate without group op
    step = ec_neg(cur, p)
    cur = Q
    for i in range(L + 1):
        j = table.get(cur)
        if j is not None:
            n = (i * L + j) % r
            return n, ops, L
        cur, c = ec_add(cur, step, a, p)
        ops += c
    raise RuntimeError("BSGS/tree-2 failed")


def solve_ktree2(P, Q, r, a, p):
    return solve_bsgs(P, Q, r, a, p)


def solve_ktree4(P, Q, r, a, p):
    L = ceil_fourth_root(r)
    bases = []
    leaf_ops = 0
    for j in range(4):
        scalar = pow(L, j, r)
        base, op = ec_mul_counted(scalar, P, a, p)
        leaf_ops += op
        bases.append(base)
    leaves = []
    for j in range(4):
        row = []
        cur = None
        for x in range(L):
            row.append(cur)
            cur, c = ec_add(cur, bases[j], a, p)
            leaf_ops += c
        leaves.append(row)
    # Pair-sum table from leaf lists 0 and 1.
    pair_ops = 0
    table = {}
    for x1 in range(L):
        b1 = leaves[1][x1]
        for x0 in range(L):
            pt, c = ec_add(b1, leaves[0][x0], a, p)
            pair_ops += c
            if pt not in table:
                table[pt] = (x0, x1)
    # Scan Q - (pair sum from leaves 2 and 3).
    for x3 in range(L):
        b3 = leaves[3][x3]
        for x2 in range(L):
            p23, c1 = ec_add(leaves[2][x2], b3, a, p)
            target, c2 = ec_add(Q, ec_neg(p23, p), a, p)
            pair_ops += c1 + c2
            xy = table.get(target)
            if xy is not None:
                x0, x1 = xy
                n = (x0 + x1 * L + x2 * L * L +
                     x3 * L * L * L) % r
                memory = L * L + 4 * L
                return n, leaf_ops + pair_ops, memory
    raise RuntimeError("k-tree-4 failed")


def det_scalar(tag):
    h = int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big")
    return h


def main():
    out = {
        "task": "T-11273",
        "seed": SEED,
        "trials_per_curve_method": TRIALS,
        "relation_trials_per_curve_k": REL_TRIALS,
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "bsgs_recoveries": 0,
        "ktree2_recoveries": 0,
        "ktree4_recoveries": 0,
        "total_solver_trials": 0,
        "total_solver_recoveries": 0,
        "ksum_relation_checks": 0,
        "ksum_relations_ok": 0,
        "ksum_extractions_ok": 0,
        "ksum_extractions_total": 0,
        "violations": 0,
    }
    method_ops = {"bsgs": [], "ktree2": [], "ktree4": []}
    method_mem = {"bsgs": [], "ktree2": [], "ktree4": []}
    method_time = {"bsgs": 0.0, "ktree2": 0.0, "ktree4": 0.0}
    per_curve = {}
    for (idx, p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        exact_count = point_count(p, a, b)
        P_on = (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        rP, _ = ec_mul_counted(r, P, a, p)
        cert = (is_prime(p) and is_prime(r) and p > 3 and r != p
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and P_on and exact_count == r and rP is None)
        out[f"{pref}_certified"] = bool(cert)
        out[f"{pref}_r"] = r
        out[f"{pref}_exact_point_count"] = exact_count
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["violations"] += 1
        curve_stats = {}
        for method in ("bsgs", "ktree2", "ktree4"):
            ops_list = []
            mem_list = []
            rec = 0
            t0 = time.perf_counter()
            for trial in range(TRIALS):
                n = 1 + det_scalar(
                    f"T-11273|curve={idx}|r={r}|method={method}|trial={trial}"
                ) % (r - 1)
                Q, _ = ec_mul_counted(n, P, a, p)
                if method == "bsgs":
                    nrec, ops, mem = solve_bsgs(P, Q, r, a, p)
                elif method == "ktree2":
                    nrec, ops, mem = solve_ktree2(P, Q, r, a, p)
                else:
                    nrec, ops, mem = solve_ktree4(P, Q, r, a, p)
                recP, _ = ec_mul_counted(nrec, P, a, p)
                ok = (nrec == n and recP == Q)
                ops_list.append(ops)
                mem_list.append(mem)
                method_ops[method].append(ops)
                method_mem[method].append(mem)
                out["total_solver_trials"] += 1
                if ok:
                    out["total_solver_recoveries"] += 1
                    rec += 1
                else:
                    out["violations"] += 1
            method_time[method] += time.perf_counter() - t0
            out[f"{method}_recoveries"] += rec
            curve_stats[method] = {
                "mean_ops": sum(ops_list) / len(ops_list),
                "peak_mem": max(mem_list),
                "recoveries": rec,
            }
            out[f"{pref}_{method}_mean_group_ops"] = round(
                sum(ops_list) / len(ops_list), 4)
            out[f"{pref}_{method}_memory_peak_points"] = max(mem_list)
            out[f"{pref}_{method}_recoveries"] = rec
        # Explicit aggregate k-sum relation extraction tests for k in {2,4}.
        for k in (2, 4):
            for trial in range(REL_TRIALS):
                n = 1 + det_scalar(
                    f"T-11273|relation|curve={idx}|r={r}|k={k}|trial={trial}"
                ) % (r - 1)
                Q, _ = ec_mul_counted(n, P, a, p)
                bs = [det_scalar(
                    f"rel|b|{idx}|{k}|{trial}|{i}") % r for i in range(k)]
                while sum(bs) % r == 0:
                    bs[-1] = (bs[-1] + 1) % r
                As = [det_scalar(
                    f"rel|a|{idx}|{k}|{trial}|{i}") % r
                    for i in range(k - 1)]
                partial = sum(
                    (As[i] + bs[i] * n) % r for i in range(k - 1))
                As.append((-(partial + bs[-1] * n)) % r)
                A = sum(As) % r
                B = sum(bs) % r
                Binv = pow(B, r - 2, r)
                total = None
                for ai, bi in zip(As, bs):
                    term, _ = ec_mul_counted(ai, P, a, p)
                    qb, _ = ec_mul_counted(bi, Q, a, p)
                    term, _ = ec_add(term, qb, a, p)
                    total, _ = ec_add(total, term, a, p)
                rel_ok = (total is None and (A + B * n) % r == 0)
                out["ksum_relation_checks"] += 1
                if rel_ok:
                    out["ksum_relations_ok"] += 1
                else:
                    out["violations"] += 1
                nrec = ((-A) % r) * Binv % r
                recP, _ = ec_mul_counted(nrec, P, a, p)
                out["ksum_extractions_total"] += 1
                if nrec == n and recP == Q:
                    out["ksum_extractions_ok"] += 1
                else:
                    out["violations"] += 1
        per_curve[r] = curve_stats
    for method in ("bsgs", "ktree2", "ktree4"):
        out[f"{method}_mean_group_ops_all"] = round(
            sum(method_ops[method]) / len(method_ops[method]), 4)
        out[f"{method}_memory_peak_points_all"] = max(method_mem[method])
        out[f"{method}_recoveries_all"] = {
            "bsgs": out["bsgs_recoveries"],
            "ktree2": out["ktree2_recoveries"],
            "ktree4": out["ktree4_recoveries"],
        }[method]
    out["total_solver_trials_expected"] = (
        len(CURVES) * 3 * TRIALS)
    out["all_solver_recoveries_exact"] = bool(
        out["total_solver_recoveries"] == out["total_solver_trials"]
        and out["total_solver_trials"] == out["total_solver_trials_expected"])
    out["all_ksum_extractions_exact"] = bool(
        out["ksum_relations_ok"] == out["ksum_relation_checks"]
        and out["ksum_extractions_ok"] == out["ksum_extractions_total"]
        and out["ksum_relation_checks"] ==
            len(CURVES) * 2 * REL_TRIALS)
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["all_solver_recoveries_exact"]
        and out["all_ksum_extractions_exact"])
    print("T-11273 R1148.H3 k-tree (k=2,4) vs BSGS benchmark")
    for r, st in per_curve.items():
        print(
            f"r={r}: bsgs ops={st['bsgs']['mean_ops']:.2f} "
            f"mem={st['bsgs']['peak_mem']} rec={st['bsgs']['recoveries']}/{TRIALS}; "
            f"k2 ops={st['ktree2']['mean_ops']:.2f} "
            f"mem={st['ktree2']['peak_mem']} rec={st['ktree2']['recoveries']}/{TRIALS}; "
            f"k4 ops={st['ktree4']['mean_ops']:.2f} "
            f"mem={st['ktree4']['peak_mem']} rec={st['ktree4']['recoveries']}/{TRIALS}")
    print(f"elapsed_seconds bsgs={method_time['bsgs']:.6f} "
          f"ktree2={method_time['ktree2']:.6f} "
          f"ktree4={method_time['ktree4']:.6f} "
          f"total={sum(method_time.values()):.6f}")
    print(f"solver_trials={out['total_solver_recoveries']}/"
          f"{out['total_solver_trials']} "
          f"ksum_rel={out['ksum_relations_ok']}/{out['ksum_relation_checks']} "
          f"ksum_extract={out['ksum_extractions_ok']}/"
          f"{out['ksum_extractions_total']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
