#!/usr/bin/env python3
"""T-11167: ECDLP.R1036.H3 phi-AGM census on certified prime-order j=0
pseudo-Mersenne curves.

Pure stdlib deterministic script. Certifies five prime-order j=0 curves
E_b/F_p : y^2 = x^3 + b with p = 2^k - c == 1 mod 3, prime r=#E_b(F_p),
cofactor h=1 via Hasse + subgroup certificate, beta^2+beta+1=0 mod p,
lambda^2+lambda+1=0 mod r, phi(P)=[lambda]P, and full G6 orbit size 6.
For each curve it runs deterministic Z[phi]-AGM queries
R = [a0+a1*lambda]P + [b0+b1*lambda]Q, detects G6-orbit collisions via
the invariant key x(R)^3 mod p, extracts the orbit eigenvalue epsilon from
{+/-1,+/-lambda,+/-lambda^2}, derives the H1 relation A+B*n=0 mod r,
recovers n=-A*B^{-1} mod r, and verifies [n]P=Q.  Reports query/work
counts and compares against the calibrated sqrt(6) order-6 Pollard-rho
baseline sqrt(pi*r/12) and H3 floor sqrt((r-1)/6).

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random

TARGETS_PER_CURVE = 6
SEED = 103603

CURVES = [
    # k, c, p, b, r, beta, lambda, P
    (8, 15, 241, 13, 211, 15, 14, (3, 194)),
    (12, 3, 4093, 2, 3967, 902, 3078, (1, 4029)),
    (16, 15, 65521, 17, 65353, 16673, 64181, (1, 1086)),
    (20, 3, 1048573, 2, 1049791, 890900, 806936, (1, 1047549)),
    (22, 3, 4194301, 2, 4193929, 1146976, 520011, (1, 2048)),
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
    # Deterministic Miller-Rabin bases for n < 2^64.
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


def ec_mul(k, P, p):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def precompute_powers(P, p, nbits):
    out = [P]
    cur = P
    for _ in range(1, nbits):
        cur = ec_add(cur, cur, p)
        out.append(cur)
    return out


def mul_powers_counted(k, powers, p):
    R = None
    adds = 0
    i = 0
    while k:
        if k & 1:
            R = ec_add(R, powers[i], p)
            adds += 1
        k >>= 1
        i += 1
    return R, adds


def on_curve(P, b, p):
    return (P is not None and
            (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0)


def orbit_key(P, p):
    return (P[0] ** 3) % p


def find_eps(old, new, beta, lam, p, r):
    """Find epsilon in {+/-1,+/-lam,+/-lam^2} with new = [eps] old."""
    xo, yo = old
    xn, yn = new
    beta2 = beta * beta % p
    for k, mul in ((0, 1), (1, beta), (2, beta2)):
        if xn == (mul * xo) % p:
            lk = pow(lam, k, r)
            if yn == yo:
                return lk
            if yn == (-yo) % p:
                return (-lk) % r
    return None


def certify_curve(k, c, p, b, r, beta, lam, P):
    h = (r - 1) // 2
    upper = p + 1 + 2 * math.isqrt(p) + 2
    return (
        is_prime(p) and p > 3 and p == (1 << k) - c and p % 3 == 1
        and b % p != 0 and is_prime(r) and r > 3
        and (beta * beta + beta + 1) % p == 0
        and pow(beta, 3, p) == 1 and beta != 1
        and (lam * lam + lam + 1) % r == 0
        and pow(lam, 3, r) == 1 and lam != 1
        and on_curve(P, b, p)
        and ec_mul(r, P, p) is None
        and upper < 2 * r
        and (r - 1) % 6 == 0
        and ec_mul(lam, P, p) == ((beta * P[0]) % p, P[1])
        and len({1, lam, lam * lam % r, r - 1, r - lam,
                 r - lam * lam % r}) == 6
    )


def agm_extract(P, Q, p, r, beta, lam, rng, powP, powQ):
    nbits = r.bit_length() + 1
    seen = {}
    queries = 0
    adds = 0
    trivial_collisions = 0
    while True:
        a0 = rng.randrange(r)
        a1 = rng.randrange(r)
        b0 = rng.randrange(r)
        b1 = rng.randrange(r)
        queries += 1
        A = (a0 + a1 * lam) % r
        B = (b0 + b1 * lam) % r
        RA, ca = mul_powers_counted(A, powP, p)
        RB, cb = mul_powers_counted(B, powQ, p)
        adds += ca + cb
        R = ec_add(RA, RB, p)
        adds += 1
        if R is None or R[0] % p == 0:
            # Identity/zero-x query is not a free G6 orbit; skip.
            continue
        key = orbit_key(R, p)
        old = seen.get(key)
        if old is None:
            seen[key] = (a0, a1, b0, b1, R)
            continue
        oa0, oa1, ob0, ob1, Rold = old
        eps = find_eps(Rold, R, beta, lam, p, r)
        if eps is None:
            continue
        pcoef = ((a0 + a1 * lam) - eps * (oa0 + oa1 * lam)) % r
        qcoef = ((b0 + b1 * lam) - eps * (ob0 + ob1 * lam)) % r
        # Verify the representation collision is exact and gives A+B*n=0.
        coll = ec_add(
            ec_mul(pcoef, P, p), ec_mul(qcoef, Q, p), p)
        if coll is not None:
            continue
        if qcoef == 0:
            trivial_collisions += 1
            continue
        n_rec = (-pcoef * pow(qcoef, r - 2, r)) % r
        if ec_mul(n_rec, P, p) == Q:
            return n_rec, queries, adds, trivial_collisions


def main():
    out = {
        "task": "T-11167",
        "curves_checked": len(CURVES),
        "bit_sizes": ",".join(str(c[0]) for c in CURVES),
        "targets_per_curve": TARGETS_PER_CURVE,
        "seed": SEED,
        "all_curves_certified": True,
        "all_phi_lambda_ok": True,
        "all_orbit_size_6": True,
        "all_representations_recovered": True,
        "all_nP_eq_Q": True,
        "total_targets": 0,
        "total_recoveries": 0,
        "total_agm_queries": 0,
        "total_group_adds": 0,
        "total_trivial_collisions": 0,
        "all_work_floor_aggregate_ok": True,
        "all_mean_queries_within_factor_2_of_baseline": True,
        "no_sub_sqrt_r_speedup_observed": True,
        "baseline_formula": "order6=sqrt(pi*r/12)=sqrt(pi*r/2)/sqrt(6)",
        "work_floor_formula": "sqrt((r-1)/6)",
    }
    for (k, c, p, b, r, beta, lam, P) in CURVES:
        pref = f"k{k}"
        cert = certify_curve(k, c, p, b, r, beta, lam, P)
        phiP = ((beta * P[0]) % p, P[1])
        phi_ok = (ec_mul(lam, P, p) == phiP and on_curve(phiP, b, p))
        orbit_scalars = {1, lam, lam * lam % r, r - 1,
                         r - lam, r - lam * lam % r}
        orbit_pts = {ec_mul(s, P, p) for s in orbit_scalars}
        orbit_ok = (len(orbit_pts) == 6 and P in orbit_pts)
        if not cert:
            out["all_curves_certified"] = False
        if not phi_ok:
            out["all_phi_lambda_ok"] = False
        if not orbit_ok:
            out["all_orbit_size_6"] = False
        out[f"{pref}_p"] = p
        out[f"{pref}_c"] = c
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_beta"] = beta
        out[f"{pref}_lambda"] = lam
        out[f"{pref}_Px"] = P[0]
        out[f"{pref}_Py"] = P[1]
        out[f"{pref}_certified"] = cert
        out[f"{pref}_phi_eq_lambda"] = phi_ok
        out[f"{pref}_orbit_size"] = len(orbit_pts)
        out[f"{pref}_N6"] = (r - 1) // 6
        out[f"{pref}_rho_baseline_sqrt6"] = round(
            math.sqrt(math.pi * r / 12.0), 6)
        out[f"{pref}_full_rho_baseline"] = round(
            math.sqrt(math.pi * r / 2.0), 6)
        out[f"{pref}_floor_sqrt_r_over_6"] = round(
            math.sqrt((r - 1) / 6.0), 6)

        rng = random.Random(SEED + p)
        powP = precompute_powers(P, p, r.bit_length() + 1)
        queries_list = []
        adds_list = []
        rec = 0
        nP_ok = 0
        for _t in range(TARGETS_PER_CURVE):
            n = rng.randrange(1, r)
            Q = ec_mul(n, P, p)
            powQ = precompute_powers(Q, p, r.bit_length() + 1)
            n_rec, queries, adds, trivial = agm_extract(
                P, Q, p, r, beta, lam, rng, powP, powQ)
            if n_rec == n:
                rec += 1
            if ec_mul(n_rec, P, p) == Q:
                nP_ok += 1
            queries_list.append(queries)
            adds_list.append(adds)
            out["total_agm_queries"] += queries
            out["total_group_adds"] += adds
            out["total_trivial_collisions"] += trivial
        mean_q = sum(queries_list) / len(queries_list)
        mean_a = sum(adds_list) / len(adds_list)
        baseline = math.sqrt(math.pi * r / 12.0)
        floor = math.sqrt((r - 1) / 6.0)
        ratio = mean_q / baseline
        out[f"{pref}_recoveries"] = rec
        out[f"{pref}_nP_eq_Q"] = nP_ok
        out[f"{pref}_mean_agm_queries"] = round(mean_q, 4)
        out[f"{pref}_max_agm_queries"] = max(queries_list)
        out[f"{pref}_mean_group_adds"] = round(mean_a, 4)
        out[f"{pref}_mean_queries_over_baseline"] = round(ratio, 6)
        out[f"{pref}_mean_queries_over_floor"] = round(mean_q / floor, 6)
        out[f"{pref}_aggregate_6W2_ge_r_minus_1"] = (
            6.0 * mean_q * mean_q >= (r - 1))
        out[f"{pref}_representation_work_Crep4"] = round(4.0 * mean_q, 4)
        out[f"{pref}_representation_work_Crep4_over_order6_baseline"] = round(
            4.0 * mean_q / baseline, 6)
        out[f"{pref}_mean_queries_over_full_rho"] = round(
            mean_q / (math.sqrt(6.0) * baseline), 6)
        if not (6.0 * mean_q * mean_q >= (r - 1)):
            out["all_work_floor_aggregate_ok"] = False
        if not (0.5 <= ratio <= 2.0):
            out["all_mean_queries_within_factor_2_of_baseline"] = False
        if ratio < 0.5:
            out["no_sub_sqrt_r_speedup_observed"] = False
        if rec != TARGETS_PER_CURVE or nP_ok != TARGETS_PER_CURVE:
            out["all_representations_recovered"] = False
            out["all_nP_eq_Q"] = False
        out["total_targets"] += TARGETS_PER_CURVE
        out["total_recoveries"] += rec
    # Empirical log-log slope of mean queries vs r across the five curves.
    ks = [c[0] for c in CURVES]
    xs = [math.log(c[4]) for c in CURVES]
    ys = [math.log(out[f"k{k}_mean_agm_queries"]) for k in ks]
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    slope = (sum((x - mx) * (y - my) for x, y in zip(xs, ys)) /
             sum((x - mx) ** 2 for x in xs))
    out["empirical_loglog_slope_queries_vs_r"] = round(slope, 6)
    out["slope_consistent_with_half"] = abs(slope - 0.5) <= 0.15
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_phi_lambda_ok"]
        and out["all_orbit_size_6"]
        and out["all_representations_recovered"]
        and out["all_nP_eq_Q"]
        and out["all_work_floor_aggregate_ok"]
        and out["all_mean_queries_within_factor_2_of_baseline"]
        and out["slope_consistent_with_half"])
    out["verdict"] = "supports" if out["ok"] else "refutes"

    print("T-11167 R1036.H3 phi-AGM representation collision census")
    print(" k      p        r   rec  mean_q  baseline  q/base  mean_adds  slope")
    for (k, c, p, b, r, beta, lam, P) in CURVES:
        pref = f"k{k}"
        print(f"{k:>2} {p:>7} {r:>8} "
              f"{out[pref+'_recoveries']}/{TARGETS_PER_CURVE} "
              f"{out[pref+'_mean_agm_queries']:>7.2f} "
              f"{out[pref+'_rho_baseline_sqrt6']:>9.3f} "
              f"{out[pref+'_mean_queries_over_baseline']:>6.3f} "
              f"{out[pref+'_mean_group_adds']:>9.2f} "
              f"{out['empirical_loglog_slope_queries_vs_r']:>6.3f}")
    print(f"total_recoveries={out['total_recoveries']}/{out['total_targets']} "
          f"total_agm_queries={out['total_agm_queries']} "
          f"total_group_adds={out['total_group_adds']} "
          f"trivial_collisions={out['total_trivial_collisions']} "
          f"ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
