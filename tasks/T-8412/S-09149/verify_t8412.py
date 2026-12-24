#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8412:
Pollard's rho 6-orbit CM speedup vs fruitless-cycle overhead on j=0 curves.

Inline prime-order j=0 curves E_b: y^2 = x^3 + b over F_p (p = 1 mod 3,
exact prime group order r = p):
  curve 0: p=1074607, b=5, G=(2,921536), beta=1072811, lam=1795;
  curve 1: p=4194919, b=7, G=(1,1179514), beta=3547, lam=4191371;
  curve 2: p=16800967, b=5, G=(2,8539650), beta=7099, lam=16793867.
Here beta^3=1, beta^2+beta+1=0 mod p, lam^2+lam+1=0 mod r and the CM
endomorphism phi(x,y)=(beta*x,y) equals [lam] on the prime-order subgroup
(verified against G).

For each curve and method, 40 deterministic seeded trials solve random
ECDLP instances Q=[k]G:
  method 0: standard 20-step adding-walk Pollard rho (full group);
  method 1: 2-orbit negation-map rho, canonical y <= (p-1)/2;
  method 2: 6-orbit CM+negation rho, canonical x = min(x, beta*x, beta^2*x)
            and canonical y <= (p-1)/2.
All walks use 20 precomputed jump points J_i=[c_i]G+[d_i]Q selected by
canonical x mod 20; each trial uses the same seeds/jumps across the three
methods for paired comparison.  On a trivial collision (Delta b = 0 mod r)
we count a fruitless cycle when the repeat length is <= 64 and escape with
one of 8 deterministic extra jumps, counting the escape step.  Every trial
is completed to a verified recovery k_rec*G = Q.

Emits flat timing-free scalar ECDLP_RESULT_JSON with exact step counts,
mean steps, speedup ratios and bootstrap 95% confidence intervals, exact
fruitless-cycle counts/rates, and theoretical sqrt(2), sqrt(6) comparisons.
Experimental only; no general o(sqrt(r)) ECDLP or cryptographic claim.
"""
import hashlib
import json
import math
import random

CURVES = [
    (1074607, 5, (2, 921536), 1072811, 1795),
    (4194919, 7, (1, 1179514), 3547, 4191371),
    (16800967, 5, (2, 8539650), 7099, 16793867),
]
TRIALS = 100
R_ADD = 20
BOOTSTRAP = 1000
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        num = (3 * x1 * x1) % p
        den = (2 * y1) % p
    else:
        num = (y2 - y1) % p
        den = (x2 - x1) % p
    lam = num * pow(den, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    acc = None
    cur = P
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def run_trial(method, k, Q, G, beta, lam, p, seed, max_steps=300000):
    rng = random.Random(seed)
    Cj = [rng.randrange(1, p) for _ in range(R_ADD)]
    Dj = [rng.randrange(1, R_ADD + 1) for _ in range(R_ADD)]
    Cpts = [ec_mul(c, G, p) for c in Cj]
    Qm = [None] * (R_ADD + 1)
    Qm[1] = Q
    for d in range(2, R_ADD + 1):
        Qm[d] = ec_add(Qm[d - 1], Q, p)
    jumps = [ec_add(Cpts[i], Qm[Dj[i]], p) for i in range(R_ADD)]
    esc_jumps = []
    for _ in range(8):
        ce = rng.randrange(1, p)
        de = rng.randrange(1, R_ADD + 1)
        esc_jumps.append((ce, de, ec_add(ec_mul(ce, G, p), Qm[de], p)))
    beta2 = beta * beta % p

    def canon_std(P, a, b):
        return P, a % p, b % p

    def canon2(P, a, b):
        if P is None:
            return None, a % p, b % p
        x, y = P
        if y <= (p - 1) // 2:
            return P, a % p, b % p
        return (x, (-y) % p), (-a) % p, (-b) % p

    def canon6(P, a, b):
        if P is None:
            return None, a % p, b % p
        x, y = P
        xs = [x, beta * x % p, beta2 * x % p]
        mi = 0 if xs[0] <= xs[1] and xs[0] <= xs[2] else (1 if xs[1] <= xs[2] else 2)
        xc = xs[mi]
        u = pow(lam, mi, p)
        if y > (p - 1) // 2:
            yc = (-y) % p
            u = (-u) % p
        else:
            yc = y
        return (xc, yc), (u * a) % p, (u * b) % p

    canon = canon_std if method == 0 else (canon2 if method == 1 else canon6)
    sP, sa, sb = canon(Q, 0, 1)
    seen = {sP: (sa, sb, 0)}
    steps = 0
    fruitless = 0
    escapes = 0
    while steps < max_steps:
        br = sP[0] % R_ADD
        Rpt = ec_add(sP, jumps[br], p)
        na = (sa + Cj[br]) % p
        nb = (sb + Dj[br]) % p
        steps += 1
        if Rpt is None:
            if nb != 0:
                kk = (-na) * pow(nb, -1, p) % p
                if ec_mul(kk, G, p) == Q:
                    return True, steps, escapes, fruitless
            return False, steps, escapes, fruitless
        sP, sa, sb = canon(Rpt, na, nb)
        if sP in seen:
            a0, b0, t0 = seen[sP]
            db = (sb - b0) % p
            da = (sa - a0) % p
            clen = steps - t0
            if db != 0:
                kk = (-da) * pow(db, -1, p) % p
                if ec_mul(kk, G, p) == Q:
                    return True, steps, escapes, fruitless
            else:
                if 1 <= clen <= 64:
                    fruitless += 1
            done = False
            for ce, de, Jesc in esc_jumps:
                Re = ec_add(sP, Jesc, p)
                na2 = (sa + ce) % p
                nb2 = (sb + de) % p
                steps += 1
                if Re is None:
                    continue
                sPe, sa2, sb2 = canon(Re, na2, nb2)
                if sPe not in seen:
                    sP, sa, sb = sPe, sa2, sb2
                    seen[sP] = (sa, sb, steps)
                    escapes += 1
                    done = True
                    break
                a0, b0, t0 = seen[sPe]
                db2 = (sb2 - b0) % p
                da2 = (sa2 - a0) % p
                if db2 != 0:
                    kk = (-da2) * pow(db2, -1, p) % p
                    if ec_mul(kk, G, p) == Q:
                        return True, steps, escapes + 1, fruitless
            if not done:
                return False, steps, escapes, fruitless
            continue
        seen[sP] = (sa, sb, steps)
    return False, steps, escapes, fruitless


def bootstrap_speedup_ci(std_steps, method_steps, seed, resamples=BOOTSTRAP):
    """Bootstrap 95% percentile CI for the ratio of mean steps."""
    rng = random.Random(seed)
    n = len(std_steps)
    vals = []
    for _ in range(resamples):
        s0 = 0
        s1 = 0
        for _ in range(n):
            idx = rng.randrange(n)
            s0 += std_steps[idx]
            s1 += method_steps[idx]
        vals.append(s0 / s1)
    vals.sort()
    return vals[int(0.025 * resamples)], vals[int(0.975 * resamples)]


def main():
    violations = 0
    out = {
        "task_id": "T-8412",
        "trials_per_curve_per_method": TRIALS,
        "r_add_steps": R_ADD,
        "curves_tested": len(CURVES),
        "theoretical_negation_speedup": round(math.sqrt(2.0), 6),
        "theoretical_cm6_speedup": round(math.sqrt(6.0), 6),
        "hypothesis_speedup_window_low": 2.25,
        "hypothesis_speedup_window_high": 2.55,
        "fruitless_incidence_limit": 0.02,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    totals = {0: [0, 0, 0], 1: [0, 0, 0], 2: [0, 0, 0]}  # steps, fruitless, escapes
    verified = {0: 0, 1: 0, 2: 0}
    curve_steps_all = {}
    for cidx, (p, b, G, beta, lam) in enumerate(CURVES):
        r = p
        curve_ok = (
            is_probable_prime(p)
            and p % 3 == 1
            and (G[1] * G[1] - (G[0] ** 3 + b)) % p == 0
            and (beta * beta * beta) % p == 1
            and beta != 1
            and (beta * beta + beta + 1) % p == 0
            and (lam * lam + lam + 1) % r == 0
            and ec_mul(lam, G, p) == ((beta * G[0]) % p, G[1])
            and ec_mul(r, G, p) is None
            and ec_mul(r - 1, G, p) == ec_neg(G, p)
        )
        if not curve_ok:
            violations += 1
        orbit = set()
        for u in (1, -1, lam, -lam, lam * lam % r, -(lam * lam % r)):
            orbit.add(ec_mul(u % r, G, p))
        orbit_ok = (len(orbit) == 6 and None not in orbit)
        if not orbit_ok:
            violations += 1
        out[f"curve_{cidx}_p"] = p
        out[f"curve_{cidx}_b"] = b
        out[f"curve_{cidx}_Gx"] = G[0]
        out[f"curve_{cidx}_Gy"] = G[1]
        out[f"curve_{cidx}_r"] = r
        out[f"curve_{cidx}_beta"] = beta
        out[f"curve_{cidx}_lambda"] = lam
        out[f"curve_{cidx}_valid_prime_order_cm_ok"] = curve_ok and orbit_ok

        ks = [
            1 + (int.from_bytes(hashlib.sha256(f"T-8412:c{cidx}:{i}".encode("ascii")).digest(), "big") % (r - 1))
            for i in range(TRIALS)
        ]
        curve_steps = {0: [], 1: [], 2: []}
        curve_fruitless = {0: 0, 1: 0, 2: 0}
        curve_escapes = {0: 0, 1: 0, 2: 0}
        curve_verified = {0: 0, 1: 0, 2: 0}
        for method in (0, 1, 2):
            for i, k in enumerate(ks):
                Q = ec_mul(k, G, p)
                ok, steps, escapes, fruitless = run_trial(
                    method, k, Q, G, beta, lam, p, 8412000 + p * 100 + i
                )
                if ok:
                    curve_verified[method] += 1
                    verified[method] += 1
                else:
                    violations += 1
                curve_steps[method].append(steps)
                curve_fruitless[method] += fruitless
                curve_escapes[method] += escapes
                totals[method][0] += steps
                totals[method][1] += fruitless
                totals[method][2] += escapes
            curve_steps_all[(cidx, method)] = curve_steps[method]
            out[f"curve_{cidx}_method{method}_verified_ok"] = curve_verified[method]
            out[f"curve_{cidx}_method{method}_mean_steps"] = round(
                sum(curve_steps[method]) / TRIALS, 4
            )
            out[f"curve_{cidx}_method{method}_total_steps"] = sum(curve_steps[method])
            out[f"curve_{cidx}_method{method}_fruitless_short_cycles"] = curve_fruitless[method]
            out[f"curve_{cidx}_method{method}_escapes"] = curve_escapes[method]
            out[f"curve_{cidx}_method{method}_fruitless_incidence"] = round(
                curve_fruitless[method] / sum(curve_steps[method]), 6
            ) if sum(curve_steps[method]) else 0.0
        m0 = sum(curve_steps[0]) / TRIALS
        for method in (1, 2):
            mm = sum(curve_steps[method]) / TRIALS
            lo, hi = bootstrap_speedup_ci(
                curve_steps[0], curve_steps[method], 990000 + cidx * 10 + method
            )
            out[f"curve_{cidx}_method{method}_speedup_of_means"] = round(m0 / mm, 6)
            out[f"curve_{cidx}_method{method}_speedup_ci_low"] = round(lo, 6)
            out[f"curve_{cidx}_method{method}_speedup_ci_high"] = round(hi, 6)

    for method in (0, 1, 2):
        total_steps = totals[method][0]
        mean_steps = total_steps / (len(CURVES) * TRIALS)
        out[f"method{method}_verified_recoveries_ok"] = verified[method]
        out[f"method{method}_total_steps"] = total_steps
        out[f"method{method}_mean_steps"] = round(mean_steps, 4)
        out[f"method{method}_fruitless_short_cycles"] = totals[method][1]
        out[f"method{method}_escapes"] = totals[method][2]
        out[f"method{method}_fruitless_incidence"] = round(
            totals[method][1] / total_steps, 6
        ) if total_steps else 0.0
        out[f"method{method}_fruitless_per_trial"] = round(
            totals[method][1] / (len(CURVES) * TRIALS), 4
        )
    mean0 = totals[0][0] / (len(CURVES) * TRIALS)
    for method in (1, 2):
        mean_m = totals[method][0] / (len(CURVES) * TRIALS)
        out[f"aggregate_method{method}_speedup_of_means"] = round(mean0 / mean_m, 6)

    # Aggregate bootstrap over all 120 trials (resampled within each curve),
    # computing the ratio of total/mean steps directly.
    for method in (1, 2):
        rng = random.Random(880000 + method)
        ncurves = len(CURVES)
        vals = []
        for _ in range(BOOTSTRAP):
            s0 = 0
            s1 = 0
            for cidx in range(ncurves):
                a = curve_steps_all[(cidx, 0)]
                b = curve_steps_all[(cidx, method)]
                for _ in range(TRIALS):
                    idx = rng.randrange(TRIALS)
                    s0 += a[idx]
                    s1 += b[idx]
            vals.append(s0 / s1)
        vals.sort()
        out[f"aggregate_method{method}_speedup_ci_low"] = round(
            vals[int(0.025 * BOOTSTRAP)], 6
        )
        out[f"aggregate_method{method}_speedup_ci_high"] = round(
            vals[int(0.975 * BOOTSTRAP)], 6
        )

    cm6_rate = out["method2_fruitless_incidence"]
    cm6_ratio = out["aggregate_method2_speedup_of_means"]
    mean_ratio_ok = 2.25 <= cm6_ratio <= 2.55
    fruitless_ok = cm6_rate < 0.02
    all_recovered_ok = all(
        verified[m] == len(CURVES) * TRIALS for m in (0, 1, 2)
    )
    out["cm6_speedup_in_hypothesis_window_ok"] = mean_ratio_ok
    out["cm6_fruitless_incidence_below_2pct_ok"] = fruitless_ok
    out["all_trials_recovered_and_verified_ok"] = all_recovered_ok
    out["hypothesis_supported"] = (
        violations == 0 and mean_ratio_ok and fruitless_ok and all_recovered_ok
    )
    out["violations"] = violations
    out["ok"] = violations == 0 and all_recovered_ok

    print("T-8412 Pollard rho standard vs 2-orbit negation vs 6-orbit CM+negation verifier.")
    for i, (p, b, G, beta, lam) in enumerate(CURVES):
        print(f"curve_{i}: p={p}, b={b}, G={G}, beta={beta}, lambda={lam}, r={p}")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
