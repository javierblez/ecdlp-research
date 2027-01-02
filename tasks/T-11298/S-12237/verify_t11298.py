#!/usr/bin/env python3
"""Deterministic pure-stdlib q-OMDL vs BSGS benchmark for T-11298.

Three certified prime-order curves over F_p (p=10007, 65537, 262147):
  E1: y^2 = x^3 + 2x + 30, r=10091,  P=(1,283)
  E2: y^2 = x^3 + 5x + 12, r=65647,  P=(1,12240)
  E3: y^2 = x^3 + 3x + 16, r=262027, P=(0,4)

For q in {0,1,4,8} and deterministic SHA-256 challenge scalars n_0..n_q:
  * For the first q challenges, blind Q_j=[n_j]P to Q'_j=[alpha_j]Q_j+
    [beta_j]P=[n'_j]P, simulate an oracle returning n'_j, and recover n_j
    exactly by n_j = (n'_j-beta_j)*alpha_j^{-1} mod r; verify [n_j]P=Q_j.
  * For the remaining unqueried (q+1)-th challenge, solve Q_q=[n_q]P by
    baby-step giant-step in the full prime-order subgroup; verify
    [n_rec]P=Q_q and count raw elliptic-curve group operations.
Report per-(curve,q) mean BSGS ops and ops/sqrt(r); confirm 100% exact
oracle and BSGS recovery and O(sqrt(r)) scaling independent of q.

Final stdout line: flat timing-free scalar ECDLP_RESULT_JSON with ok:true.
No ECDLP security, attack, or asymptotic claim beyond finite benchmark.
"""
import hashlib
import json
import math

TRIALS = 3
Q_VALUES = (0, 1, 4, 8)
CURVES = [
    # idx, p, a, b, r, P
    (1, 10007, 2, 30, 10091, (1, 283)),
    (2, 65537, 5, 12, 65647, (1, 12240)),
    (3, 262147, 3, 16, 262027, (0, 4)),
]


def is_prime(n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def inv(a, p):
    return pow(a % p, p - 2, p)


def ec_add_counted(P, Q, a, p):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None, 1
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3), 1


def ec_mul(k, P, a, p):
    R = None
    A = P
    while k:
        if k & 1:
            R, _ = ec_add_counted(R, A, a, p)
        A, _ = ec_add_counted(A, A, a, p)
        k >>= 1
    return R


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def bsgs(P, Q, r, a, p):
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    ops = 0
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur, c = ec_add_counted(cur, P, a, p)
        ops += c
    step = ec_neg(cur, p)  # cur = [m]P
    cur = Q
    for i in range(m + 1):
        j = table.get(cur)
        if j is not None:
            x = i * m + j
            if x < r:
                return x, ops, m
        cur, c = ec_add_counted(cur, step, a, p)
        ops += c
    raise RuntimeError("BSGS failed")


def det_mod(tag, mod):
    h = int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big")
    return h % mod


def main():
    out = {
        "task": "T-11298",
        "deterministic": True,
        "trials_per_cell": TRIALS,
        "q_values_csv": ",".join(str(q) for q in Q_VALUES),
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "point_count_checks": 0,
        "point_count_violations": 0,
        "total_instances": 0,
        "total_bsgs_recoveries": 0,
        "total_bsgs_recovery_ok": 0,
        "total_oracle_queries": 0,
        "total_oracle_recoveries_ok": 0,
        "oracle_recovery_violations": 0,
        "bsgs_recovery_violations": 0,
        "min_bsgs_ops_over_sqrt_r": None,
        "max_bsgs_ops_over_sqrt_r": 0.0,
        "max_within_curve_q_range_ratio": 0.0,
        "scaling_consistent": True,
        "total_bsgs_group_ops": 0,
        "violations": 0,
    }
    for (idx, p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        exact_N = point_count(p, a, b)
        disc_ok = (4 * a ** 3 + 27 * b * b) % p != 0
        P_on = (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        rP = ec_mul(r, P, a, p)
        cert = bool(is_prime(p) and is_prime(r) and r > 3 and
                    disc_ok and P_on and exact_N == r and rP is None)
        out["point_count_checks"] += 1
        if exact_N != r:
            out["point_count_violations"] += 1
            out["violations"] += 1
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["violations"] += 1
        out[f"{pref}_certified"] = cert
        out[f"{pref}_r"] = r
        out[f"{pref}_exact_point_count"] = exact_N
        out[f"{pref}_sqrt_r"] = round(math.sqrt(r), 4)
        curve_ratios = []
        for q in Q_VALUES:
            ops_list = []
            bsgs_ok = 0
            oracle_queries = 0
            oracle_ok = 0
            for t in range(TRIALS):
                scalars = [1 + det_mod(
                    f"T-11298|curve={idx}|q={q}|trial={t}|idx={j}", r - 1)
                    for j in range(q + 1)]
                # Blinded query phase for first q challenges.
                for j in range(q):
                    n_j = scalars[j]
                    Q_j = ec_mul(n_j, P, a, p)
                    alpha = 1 + det_mod(
                        f"T-11298|curve={idx}|q={q}|trial={t}|alpha={j}", r - 1)
                    beta = det_mod(
                        f"T-11298|curve={idx}|q={q}|trial={t}|beta={j}", r)
                    n_blind = (alpha * n_j + beta) % r
                    # Simulated oracle returns n_blind; recover n_j via H1.
                    ainv = pow(alpha, r - 2, r)
                    n_rec = ((n_blind - beta) % r) * ainv % r
                    Q_blind = ec_mul(n_blind, P, a, p)
                    oracle_queries += 1
                    out["total_oracle_queries"] += 1
                    blinded_pt, _ = ec_add_counted(
                        ec_mul(alpha, Q_j, a, p),
                        ec_mul(beta, P, a, p), a, p)
                    ok = (n_rec == n_j and
                          ec_mul(n_rec, P, a, p) == Q_j and
                          Q_blind is not None and
                          Q_blind == blinded_pt)
                    # Verify blinded scalar relation mod r.
                    ok = ok and ((n_blind - (alpha * n_j + beta)) % r == 0)
                    if ok:
                        oracle_ok += 1
                        out["total_oracle_recoveries_ok"] += 1
                    else:
                        out["oracle_recovery_violations"] += 1
                        out["violations"] += 1
                # Remaining unqueried challenge at index q solved by BSGS.
                n_u = scalars[q]
                Q_u = ec_mul(n_u, P, a, p)
                n_bsgs, ops, _ = bsgs(P, Q_u, r, a, p)
                out["total_instances"] += 1
                out["total_bsgs_group_ops"] += ops
                recP = ec_mul(n_bsgs, P, a, p)
                if n_bsgs == n_u and recP == Q_u:
                    bsgs_ok += 1
                    out["total_bsgs_recoveries"] += 1
                    out["total_bsgs_recovery_ok"] += 1
                else:
                    out["bsgs_recovery_violations"] += 1
                    out["violations"] += 1
                ops_list.append(ops)
            mean_ops = sum(ops_list) / len(ops_list)
            ratio = mean_ops / math.sqrt(r)
            curve_ratios.append(ratio)
            cell = f"{pref}_q{q}"
            out[f"{cell}_mean_bsgs_ops"] = round(mean_ops, 4)
            out[f"{cell}_ops_over_sqrt_r"] = round(ratio, 6)
            out[f"{cell}_bsgs_recoveries"] = bsgs_ok
            out[f"{cell}_trials"] = TRIALS
            out[f"{cell}_oracle_queries"] = oracle_queries
            out[f"{cell}_oracle_recoveries_ok"] = oracle_ok
            if ratio > out["max_bsgs_ops_over_sqrt_r"]:
                out["max_bsgs_ops_over_sqrt_r"] = round(ratio, 6)
            if out["min_bsgs_ops_over_sqrt_r"] is None or ratio < out["min_bsgs_ops_over_sqrt_r"]:
                out["min_bsgs_ops_over_sqrt_r"] = round(ratio, 6)
            if not (1.0 <= ratio <= 3.0):
                out["scaling_consistent"] = False
                out["violations"] += 1
        q_range_ratio = max(curve_ratios) / min(curve_ratios)
        out[f"{pref}_max_over_min_q_ratio"] = round(q_range_ratio, 6)
        if q_range_ratio > out["max_within_curve_q_range_ratio"]:
            out["max_within_curve_q_range_ratio"] = round(q_range_ratio, 6)
        if q_range_ratio > 2.0:
            out["scaling_consistent"] = False
            out["violations"] += 1
    out["min_bsgs_ops_over_sqrt_r"] = round(out["min_bsgs_ops_over_sqrt_r"], 6)
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["curves_certified"] == len(CURVES)
        and out["point_count_violations"] == 0
        and out["total_instances"] == len(CURVES) * len(Q_VALUES) * TRIALS
        and out["total_bsgs_recovery_ok"] == out["total_instances"]
        and out["total_oracle_recoveries_ok"] == out["total_oracle_queries"]
        and out["bsgs_recovery_violations"] == 0
        and out["oracle_recovery_violations"] == 0
        and out["scaling_consistent"])
    print("T-11298 q-OMDL vs BSGS benchmark")
    for (idx, p, a, b, r, P) in CURVES:
        for q in Q_VALUES:
            cell = f"p{p}_q{q}"
            print(f"p={p} r={r} q={q}: bsgs_ops="
                  f"{out[cell+'_mean_bsgs_ops']:.2f} "
                  f"ratio={out[cell+'_ops_over_sqrt_r']:.4f} "
                  f"bsgs_rec={out[cell+'_bsgs_recoveries']}/{TRIALS} "
                  f"oracle={out[cell+'_oracle_recoveries_ok']}/"
                  f"{out[cell+'_oracle_queries']}")
    print(f"curves={out['curves_certified']}/{len(CURVES)} "
          f"instances={out['total_instances']} "
          f"bsgs_rec={out['total_bsgs_recovery_ok']} "
          f"oracle_rec={out['total_oracle_recoveries_ok']}/"
          f"{out['total_oracle_queries']} "
          f"ratio_range=[{out['min_bsgs_ops_over_sqrt_r']},"
          f"{out['max_bsgs_ops_over_sqrt_r']}] "
          f"max_q_range_ratio={out['max_within_curve_q_range_ratio']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
