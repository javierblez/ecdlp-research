#!/usr/bin/env python3
"""T-0001: Multi-target shared-table BSGS benchmark and arithmetic audit.

Pure-stdlib deterministic script on three certified prime-order curves:
  p=10007 : y^2=x^3+x+28, r=9851,  P=(2,5425)
  p=40009 : y^2=x^3+x+12, r=39901, P=(0,12023)
  p=100003: y^2=x^3+x+5,  r=99707, P=(2,13675)

Certifies prime p,r, nonzero discriminant, P on curve, [r]P=O, and exact
Legendre point count #E(F_p)=r.  For N in {1,4,16} on each curve:
  * chooses N deterministic evenly-spaced target scalars
    n_i=floor((2i+1)r/(2N)) and Q_i=[n_i]P;
  * runs shared-baby-table batch BSGS with m=ceil(sqrt(N*r)));
  * counts all group operations (baby table, -mP scalar multiplication,
    giant steps), verifies exact n_i recovery and [n_i]P=Q_i;
  * reports total group ops, amortized ops per target, comparisons to
    sqrt(N*r), sqrt(r/N), sqrt(r), and N=16/N=1 scaling ratios.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math

GENERA_N = (1, 4, 16)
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


def batch_bsgs(N, P, p, a, r, ns):
    m = math.isqrt(N * r) + 1
    baby = {}
    cur = None
    baby_ops = 0
    for j in range(m):
        baby.setdefault(cur, j)
        cur, c = ec_add_counted(cur, P, p, a)
        baby_ops += c
    neg_mP, neg_ops = ec_mul_counted(r - m, P, p, a)
    giant_ops = 0
    rec = []
    max_giant = (r - 1) // m + 2
    for n_i in ns:
        Q = ec_mul(n_i, P, p, a)
        cur = Q
        found = None
        for idx in range(max_giant + 1):
            if cur in baby:
                found = (idx * m + baby[cur]) % r
                break
            cur, c = ec_add_counted(cur, neg_mP, p, a)
            giant_ops += c
        rec.append((n_i, Q, found))
    total_ops = baby_ops + neg_ops + giant_ops
    return m, total_ops, baby_ops, neg_ops, giant_ops, rec


def main():
    out = {
        "task": "T-0001",
        "curves_checked": len(CURVES),
        "N_values": ",".join(str(N) for N in GENERA_N),
        "all_curves_prime_order_certified": True,
        "all_targets_verified": True,
        "all_single_target_ge_sqrt_r": True,
        "all_total_scaling_near_sqrt_Nr": True,
        "all_amortized_scaling_near_sqrt_r_over_N": True,
        "total_targets_tested": 0,
        "total_recoveries": 0,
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
            out["all_curves_prime_order_certified"] = False
        out[f"{pref}_p"] = p
        out[f"{pref}_a"] = a
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_Px"] = P[0]
        out[f"{pref}_Py"] = P[1]
        out[f"{pref}_certified"] = cert
        out[f"{pref}_exact_point_count"] = exact_order
        out[f"{pref}_sqrt_r"] = round(math.sqrt(r), 6)
        totals = {}
        amorts = {}
        for N in GENERA_N:
            npref = f"{pref}_N{N}"
            ns = [((2 * i + 1) * r) // (2 * N) for i in range(N)]
            # Centered deterministic samples must satisfy 1 <= n_i < r.
            if any(n <= 0 or n >= r for n in ns):
                out["all_targets_verified"] = False
            m, total_ops, baby_ops, neg_ops, giant_ops, rec = batch_bsgs(
                N, P, p, a, r, ns)
            verified = 0
            for n_i, Q, found in rec:
                out["total_targets_tested"] += 1
                if found == n_i and ec_mul(found, P, p, a) == Q:
                    verified += 1
                    out["total_recoveries"] += 1
                else:
                    out["all_targets_verified"] = False
            amort = total_ops / N
            totals[N] = total_ops
            amorts[N] = amort
            sqrt_Nr = math.sqrt(N * r)
            sqrt_r_over_N = math.sqrt(r / N)
            out[f"{npref}_m"] = m
            out[f"{npref}_baby_ops"] = baby_ops
            out[f"{npref}_neg_mP_ops"] = neg_ops
            out[f"{npref}_giant_ops"] = giant_ops
            out[f"{npref}_total_group_ops"] = total_ops
            out[f"{npref}_amortized_ops_per_target"] = round(amort, 4)
            out[f"{npref}_sqrt_Nr"] = round(sqrt_Nr, 6)
            out[f"{npref}_sqrt_r_over_N"] = round(sqrt_r_over_N, 6)
            out[f"{npref}_total_over_sqrt_Nr"] = round(
                total_ops / sqrt_Nr, 6)
            out[f"{npref}_amort_over_sqrt_r_over_N"] = round(
                amort / sqrt_r_over_N, 6)
            out[f"{npref}_verified_targets"] = verified
            if N == 1:
                out[f"{npref}_ge_sqrt_r"] = total_ops >= math.sqrt(r)
                if total_ops < math.sqrt(r):
                    out["all_single_target_ge_sqrt_r"] = False
        ratio_total = totals[16] / totals[1]
        ratio_amort = amorts[16] / amorts[1]
        out[f"{pref}_total_ratio_N16_over_N1"] = round(ratio_total, 6)
        out[f"{pref}_amort_ratio_N16_over_N1"] = round(ratio_amort, 6)
        if not (3.0 <= ratio_total <= 5.0):
            out["all_total_scaling_near_sqrt_Nr"] = False
        if not (0.20 <= ratio_amort <= 0.30):
            out["all_amortized_scaling_near_sqrt_r_over_N"] = False
    floor_grid = floor_grid_ok = 0
    for r in range(0, 41):
        for N in (1, 2, 4, 8):
            for m in range(1, 9):
                for q in range(0, 13):
                    if m * q < r:
                        continue
                    floor_grid += 1
                    if (m + N * q) ** 2 >= 4 * N * r and (m + q) ** 2 >= 4 * r:
                        floor_grid_ok += 1
    out["bsgs_floor_grid_checked"] = floor_grid
    out["bsgs_floor_grid_passed"] = floor_grid_ok
    out["ok"] = bool(
        out["all_curves_prime_order_certified"]
        and out["all_targets_verified"]
        and out["all_single_target_ge_sqrt_r"]
        and out["all_total_scaling_near_sqrt_Nr"]
        and out["all_amortized_scaling_near_sqrt_r_over_N"]
        and floor_grid == floor_grid_ok
        and out["total_recoveries"] ==
            len(CURVES) * sum(GENERA_N))
    out["verdict"] = "supports" if out["ok"] else "refutes"
    print("T-0001 multi-target shared-table BSGS benchmark")
    print("curve p    r      N   m   total_ops  amort_ops  total/sqrt(Nr)  amort/sqrt(r/N)")
    for (p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        for N in GENERA_N:
            npref = f"{pref}_N{N}"
            print(f"{p:>7} {r:>6} {N:>3} {out[npref+'_m']:>4} "
                  f"{out[npref+'_total_group_ops']:>10} "
                  f"{out[npref+'_amortized_ops_per_target']:>10.2f} "
                  f"{out[npref+'_total_over_sqrt_Nr']:>14.4f} "
                  f"{out[npref+'_amort_over_sqrt_r_over_N']:>16.4f}")
    print(f"verified={out['all_targets_verified']} "
          f"recoveries={out['total_recoveries']}/{out['total_targets_tested']} "
          f"ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
