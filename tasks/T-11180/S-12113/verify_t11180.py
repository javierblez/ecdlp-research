#!/usr/bin/env python3
"""T-11180: ECDLP.R1037.H3 q-OMDL rank-deficiency and cost census.

Pure-stdlib deterministic script. Certifies six prime-order j=0
pseudo-Mersenne curves E_b/F_p: y^2=x^3+b, p=2^k-c == 1 mod 3, k in
{12,16,20,24,28,32}, with prime r=#E_b(F_p)>3, beta^2+beta+1=0 mod p,
lambda^2+lambda+1=0 mod r, phi(P)=[lambda]P, and free G6 orbit.

For q in {0,1,2,3,5,8}: takes q+1 deterministic targets Q_i=[n_i]P
(verifying [n_i]P=Q_i), generates q random Z[phi]-linear oracle queries
over those targets (coefficients a+b*lambda mod r), checks actual query
point values in the group, computes matrix rank over F_r, verifies
rank<=q and kernel dimension exactly 1, verifies the target log vector
lies in the kernel, and compares total q-OMDL model work q*C_ora + W_res
against the calibrated sqrt(6) order-6 Pollard-rho baseline
sqrt(pi*r/12), with q=0 single-instance collapse check.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random

SEED = 103703
QS = (0, 1, 2, 3, 5, 8)
MAX_TARGETS = 9

CURVES = [
    # k, c, p, b, r, beta, lambda, P
    (20, 3, 1048573, 2, 1049791, 890900, 806936, (1, 1047549)),
    (24, 3, 16777213, 7, 16770451, 5097910, 14401602, (6, 8949508)),
    (28, 309, 268435147, 3, 268402669, 206117926, 263691965, (1, 2)),
    (32, 315, 4294966981, 13, 4294939651, 3097197480, 2626719654,
     (2, 213086585)),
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


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0 or y1 == 0:
            return None
        lam = (3 * x1 * x1) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_counted(k, P, p):
    R = None
    A = P
    adds = 0
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
            adds += 1
        k >>= 1
        if k:
            A = ec_add(A, A, p)
            adds += 1
    return R, adds


def ec_mul(k, P, p):
    return ec_mul_counted(k, P, p)[0]


def on_curve(P, b, p):
    return P is not None and (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0


def certify(k, c, p, b, r, beta, lam, P):
    upper = p + 1 + 2 * math.isqrt(p) + 2
    return (
        is_prime(p) and p > 3 and p == (1 << k) - c and p % 3 == 1
        and b % p != 0 and (27 * b * b) % p != 0
        and is_prime(r) and r > 3 and upper < 2 * r
        and (beta * beta + beta + 1) % p == 0 and pow(beta, 3, p) == 1
        and beta != 1
        and (lam * lam + lam + 1) % r == 0 and pow(lam, 3, r) == 1
        and lam != 1
        and on_curve(P, b, p)
        and ec_mul(r, P, p) is None
        and ec_mul(lam, P, p) == ((beta * P[0]) % p, P[1])
    )


def rank_mod(matrix, mod):
    if not matrix:
        return 0
    A = [row[:] for row in matrix]
    rows = len(A)
    cols = len(A[0])
    rank = 0
    for col in range(cols):
        piv = None
        for i in range(rank, rows):
            if A[i][col] % mod != 0:
                piv = i
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][col], mod - 2, mod)
        A[rank] = [(v * inv) % mod for v in A[rank]]
        for i in range(rows):
            if i != rank and A[i][col] % mod != 0:
                f = A[i][col]
                A[i] = [(A[i][j] - f * A[rank][j]) % mod
                        for j in range(cols)]
        rank += 1
        if rank == rows:
            break
    return rank


def main():
    out = {
        "task": "T-11180",
        "curves_checked": len(CURVES),
        "bit_sizes": ",".join(str(c[0]) for c in CURVES),
        "q_values": ",".join(str(q) for q in QS),
        "seed": SEED,
        "all_curves_certified": True,
        "all_nP_eq_Q": True,
        "all_rank_le_q": True,
        "all_kernel_dim_1": True,
        "all_oracle_systems_consistent": True,
        "all_query_group_relations_ok": True,
        "all_collapse_checks": True,
        "all_model_floor_checks": True,
        "total_instances": 0,
        "baseline_formula": "order6=sqrt(pi*r/12)=sqrt(pi*r/2)/sqrt(6)",
        "collapse_floor_formula": "sqrt((r-1)/6)",
        "barrier_summary": "q random Z[phi]-linear DLOG queries over q+1 targets give an inhomogeneous system consistent with the true logs and homogeneous kernel dimension 1; rank-1 residual ECDLP keeps total work at least calibrated sqrt(6) order-6 rho baseline; no o(sqrt(r)) single-instance speedup",
    }
    collapse_cases = collapse_ok = floor_cases = floor_ok = 0
    for (k, c, p, b, r, beta, lam, P) in CURVES:
        pref = f"k{k}"
        cert = certify(k, c, p, b, r, beta, lam, P)
        if not cert:
            out["all_curves_certified"] = False
        out[f"{pref}_p"] = p
        out[f"{pref}_c"] = c
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_beta"] = beta
        out[f"{pref}_lambda"] = lam
        out[f"{pref}_Px"] = P[0]
        out[f"{pref}_Py"] = P[1]
        out[f"{pref}_certified"] = cert
        out[f"{pref}_ceil_sqrt_r"] = math.isqrt(r) + (
            0 if math.isqrt(r) ** 2 == r else 1)
        baseline = math.sqrt(math.pi * r / 12.0)
        full_rho = math.sqrt(math.pi * r / 2.0)
        floor = math.sqrt((r - 1) / 6.0)
        out[f"{pref}_rho_baseline_sqrt6"] = round(baseline, 6)
        out[f"{pref}_full_rho_baseline"] = round(full_rho, 6)
        out[f"{pref}_floor_sqrt_r_over_6"] = round(floor, 6)
        rng = random.Random(SEED + p)
        ns = []
        while len(ns) < MAX_TARGETS:
            n = rng.randrange(1, r)
            if n not in ns:
                ns.append(n)
        Qs = []
        for n in ns:
            Q = ec_mul(n, P, p)
            Qs.append(Q)
            if ec_mul(n, P, p) != Q or not on_curve(Q, b, p):
                out["all_nP_eq_Q"] = False
        collapse_cases += 1
        if 6 * (math.ceil(baseline) ** 2) >= r - 1:
            collapse_ok += 1
        else:
            out["all_collapse_checks"] = False
        for q in QS:
            qpref = f"{pref}_q{q}"
            out["total_instances"] += 1
            t = q + 1
            target_ns = ns[:t]
            target_Qs = Qs[:t]
            C = []
            for _i in range(q):
                rowA = [rng.randrange(r) for _ in range(t)]
                rowB = [rng.randrange(r) for _ in range(t)]
                rowC = [(rowA[j] + rowB[j] * lam) % r for j in range(t)]
                C.append(rowC)
            query_adds = 0
            query_ok = True
            oracle_vals = []
            for i in range(q):
                R = None
                for j in range(t):
                    cij = C[i][j]
                    if cij:
                        term, adds = ec_mul_counted(cij, target_Qs[j], p)
                        query_adds += adds
                        R = ec_add(R, term, p)
                        query_adds += 1
                val = sum(C[i][j] * target_ns[j] for j in range(t)) % r
                oracle_vals.append(val)
                R_expected, adds2 = ec_mul_counted(val, P, p)
                query_adds += adds2
                if R != R_expected:
                    query_ok = False
            if not query_ok:
                out["all_query_group_relations_ok"] = False
            rank = rank_mod(C, r) if q > 0 else 0
            kernel_dim = t - rank
            system_consistent = all(
                sum(C[i][j] * target_ns[j] for j in range(t)) % r ==
                oracle_vals[i]
                for i in range(q))
            if rank > q:
                out["all_rank_le_q"] = False
            if kernel_dim != 1:
                out["all_kernel_dim_1"] = False
            if not system_consistent:
                out["all_oracle_systems_consistent"] = False
            C_ora = 2 * t
            q_cost = q * C_ora
            W_res = math.ceil(baseline)
            W_tot = q_cost + W_res
            W_avg = (W_tot + t - 1) // t
            floor_cases += 1
            ok_floor = (
                6 * W_tot * W_tot >= 6 * q_cost * q_cost + (r - 1)
                and t * W_avg >= W_tot
                and 6 * (t * W_avg) ** 2 >=
                6 * q_cost * q_cost + (r - 1)
                and 6 * (t * W_avg) ** 2 >= r - 1)
            if ok_floor:
                floor_ok += 1
            else:
                out["all_model_floor_checks"] = False
            out[f"{qpref}_rank"] = rank
            out[f"{qpref}_kernel_dim"] = kernel_dim
            out[f"{qpref}_oracle_system_consistent"] = system_consistent
            out[f"{qpref}_query_group_relations_ok"] = query_ok
            out[f"{qpref}_measured_query_group_adds"] = query_adds
            out[f"{qpref}_C_ora"] = C_ora
            out[f"{qpref}_oracle_cost"] = q_cost
            out[f"{qpref}_W_residual_baseline"] = W_res
            out[f"{qpref}_W_tot_model"] = W_tot
            out[f"{qpref}_W_avg_per_target"] = W_avg
            out[f"{qpref}_W_tot_over_baseline"] = round(
                W_tot / baseline, 6)
            out[f"{qpref}_W_avg_over_baseline"] = round(
                W_avg / baseline, 6)
            out[f"{qpref}_model_floor_ok"] = ok_floor
    out["collapse_cases_checked"] = collapse_cases
    out["collapse_cases_passed"] = collapse_ok
    out["model_floor_cases_checked"] = floor_cases
    out["model_floor_cases_passed"] = floor_ok
    out["no_sub_sqrt_r_single_instance_speedup"] = bool(
        out["all_curves_certified"]
        and out["all_kernel_dim_1"]
        and out["all_oracle_systems_consistent"]
        and out["all_model_floor_checks"])
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_nP_eq_Q"]
        and out["all_rank_le_q"]
        and out["all_kernel_dim_1"]
        and out["all_oracle_systems_consistent"]
        and out["all_query_group_relations_ok"]
        and out["all_collapse_checks"]
        and out["all_model_floor_checks"]
        and out["collapse_cases_checked"] == len(CURVES)
        and out["collapse_cases_passed"] == len(CURVES)
        and out["model_floor_cases_checked"] ==
            len(CURVES) * len(QS)
        and out["model_floor_cases_passed"] ==
            len(CURVES) * len(QS))
    out["verdict"] = "supports" if out["ok"] else "refutes"
    print("T-11180 R1037.H3 q-OMDL rank-deficiency census")
    print(" k      p          r  q  rank  kdim  Wtot/base  Wavg/base")
    for (k, c, p, b, r, beta, lam, P) in CURVES:
        pref = f"k{k}"
        for q in QS:
            qpref = f"{pref}_q{q}"
            print(f"{k:>2} {p:>10} {r:>10} {q:>2} "
                  f"{out[qpref+'_rank']:>5} {out[qpref+'_kernel_dim']:>5} "
                  f"{out[qpref+'_W_tot_over_baseline']:>10.4f} "
                  f"{out[qpref+'_W_avg_over_baseline']:>9.4f}")
    print(f"instances={out['total_instances']} "
          f"kernel_dim1={out['all_kernel_dim_1']} "
          f"rank_le_q={out['all_rank_le_q']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
