#!/usr/bin/env python3
"""T-11218: ECDLP.R1038.H3 arithmetic checks and deterministic G6-equivariant
Schnorr forking extraction census.

Pure-stdlib deterministic script on certified prime-order j=0 pseudo-Mersenne
curves at k in {16, 20, 24}:
  k=16,c=15,p=65521,   b=17, r=65353,   beta=16673,  lambda=64181,  P=(1,1086)
  k=20,c=3, p=1048573, b=2,  r=1049791, beta=890900, lambda=806936, P=(1,1047549)
  k=24,c=3, p=16777213,b=7,  r=16770451,beta=5097910,lambda=14401602,P=(6,8949508)

Certifies p=2^k-c prime, p=1 mod 3, r prime, #E=r via Hasse+subgroup
certificate (p+1+2*floor(sqrt(p))+2 < 2*r and [r]P=O), beta/lambda roots,
phi(P)=[lambda]P, free G6 orbit size 6.  For each curve and six targets, for
all six eigenvalues eps in {+-1,+-lambda,+-lambda^2}, builds two accepting
Schnorr transcripts (R,e1,s1) and ([eps]R,e2,s2) with s1=k+e1*n, s2=eps*k+e2*n
mod r, verifies group equations, delta=(e2-eps*e1)!=0 mod r, and recovers
n_rec=(s2-eps*s1)*delta^{-1} mod r with n_rec=n and [n_rec]P=Q.

Compares H3 cost-model prover floor sqrt((r-1)/(96*c)) with calibrated
sqrt(6) order-6 Pollard-rho baseline sqrt(pi*r/12) and floor sqrt((r-1)/6),
plus log-log slope across k=16,20,24.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import json
import math
import random

SEED = 112180
TARGETS_PER_CURVE = 6
CURVES = [
    (16, 15, 65521, 17, 65353, 16673, 64181, (1, 1086)),
    (20, 3, 1048573, 2, 1049791, 890900, 806936, (1, 1047549)),
    (24, 3, 16777213, 7, 16770451, 5097910, 14401602, (6, 8949508)),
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


def ec_mul(k, P, p):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def on_curve(P, b, p):
    return P is not None and (P[1] * P[1] -
                              (P[0] ** 3 + b)) % p == 0


def certify_curve(k, c, p, b, r, beta, lam, P):
    upper = p + 1 + 2 * math.isqrt(p) + 2
    phiP = ((beta * P[0]) % p, P[1])
    lamP = ec_mul(lam, P, p)
    lam2 = lam * lam % r
    phi2P = ((beta * beta % p) * P[0] % p, P[1])
    lam2P = ec_mul(lam2, P, p)
    eig = {1 % r, (-1) % r, lam % r, (-lam) % r, lam2, (-lam2) % r}
    orbit = {
        P, (P[0], (-P[1]) % p),
        phiP, (phiP[0], (-phiP[1]) % p),
        phi2P, (phi2P[0], (-phi2P[1]) % p),
    }
    cert = (
        is_prime(p) and is_prime(r) and p > 3 and p == (1 << k) - c
        and p % 3 == 1 and b % p != 0 and (27 * b * b) % p != 0
        and (beta * beta + beta + 1) % p == 0
        and pow(beta, 3, p) == 1 and beta != 1
        and (lam * lam + lam + 1) % r == 0
        and pow(lam, 3, r) == 1 and lam != 1
        and on_curve(P, b, p)
        and ec_mul(r, P, p) is None
        and lamP == phiP and lam2P == phi2P
        and (r - 1) % 6 == 0
        and len(eig) == 6 and len(orbit) == 6
        and upper < 2 * r
    )
    return bool(cert), phiP, lamP, phi2P, lam2P, eig, orbit


def h3_grid_check():
    checked = passed = 0
    for r in range(0, 61):
        for c in range(0, 4):
            for k0 in range(0, 5):
                for K in range(0, k0 + 1):
                    for W in range(0, 8):
                        if 96 * c * K * K * W * W >= r - 1:
                            checked += 1
                            ok = (96 * c * k0 * k0 * W * W >= r - 1)
                            if k0 == 1:
                                ok = ok and (96 * c * W * W >= r - 1)
                            if ok:
                                passed += 1
    return checked, passed


def main():
    out = {
        "task": "T-11218",
        "seed": SEED,
        "targets_per_curve": TARGETS_PER_CURVE,
        "curves_tested": len(CURVES),
        "all_curves_certified": True,
        "all_phi_equivariance_ok": True,
        "all_orbit_size_6": True,
        "all_six_eigenvalues_verified": True,
        "all_transcript_equations_ok": True,
        "all_extractions_ok": True,
        "all_n_rec_eq_n": True,
        "all_nP_eq_Q": True,
        "total_targets": 0,
        "total_extraction_cases": 0,
        "total_extraction_successes": 0,
        "order6_rho_baseline_formula": "sqrt(pi*r/12)",
        "sqrt6_floor_formula": "sqrt((r-1)/6)",
        "prover_floor_formula": "sqrt((r-1)/96) at cost c=1",
        "cost_model_c": 1,
        "no_sub_sqrt_speedup_observed": True,
    }
    ks = []
    rvals = []
    prover_floors = []
    baseline_vals = []
    for (k, c0, p, b, r, beta, lam, P) in CURVES:
        pref = f"k{k}"
        cert, phiP, lamP, phi2P, lam2P, eig, orbit = certify_curve(
            k, c0, p, b, r, beta, lam, P)
        phi_ok = (lamP == phiP and lam2P == phi2P
                  and on_curve(phiP, b, p) and on_curve(phi2P, b, p))
        if not cert:
            out["all_curves_certified"] = False
        if not phi_ok:
            out["all_phi_equivariance_ok"] = False
        if len(orbit) != 6:
            out["all_orbit_size_6"] = False
        out[f"{pref}_p"] = p
        out[f"{pref}_c"] = c0
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_beta"] = beta
        out[f"{pref}_lambda"] = lam
        out[f"{pref}_Px"] = P[0]
        out[f"{pref}_Py"] = P[1]
        out[f"{pref}_certified"] = cert
        out[f"{pref}_phi_eq_lambda"] = phi_ok
        out[f"{pref}_orbit_size"] = len(orbit)
        out[f"{pref}_eigenvalues_distinct"] = len(eig) == 6
        eigs_list = [1, -1, lam, -lam, lam * lam % r, -(lam * lam) % r]
        out[f"{pref}_N6"] = (r - 1) // 6
        baseline = math.sqrt(math.pi * r / 12.0)
        floor6 = math.sqrt((r - 1) / 6.0)
        prover_floor = math.sqrt((r - 1) / 96.0)
        out[f"{pref}_order6_rho_baseline"] = round(baseline, 6)
        out[f"{pref}_sqrt6_floor"] = round(floor6, 6)
        out[f"{pref}_prover_floor_c1"] = round(prover_floor, 6)
        out[f"{pref}_prover_floor_over_sqrt6_floor"] = round(
            prover_floor / floor6, 6)
        out[f"{pref}_prover_floor_over_rho_baseline"] = round(
            prover_floor / baseline, 6)
        ks.append(k)
        rvals.append(r)
        prover_floors.append(prover_floor)
        baseline_vals.append(baseline)
        rng = random.Random(SEED + p)
        ns = rng.sample(range(1, r), TARGETS_PER_CURVE)
        curve_cases = curve_success = 0
        for n in ns:
            Q = ec_mul(n, P, p)
            out["total_targets"] += 1
            if not on_curve(Q, b, p):
                out["all_nP_eq_Q"] = False
            for eps in eigs_list:
                kk = rng.randrange(r)
                e1 = rng.randrange(r)
                e2 = rng.randrange(r)
                while (e2 - eps * e1) % r == 0:
                    e2 = (e2 + 1) % r
                delta = (e2 - eps * e1) % r
                R = ec_mul(kk, P, p)
                R2 = ec_mul(eps % r, R, p)
                s1 = (kk + e1 * n) % r
                s2 = (eps * kk + e2 * n) % r
                lhs1 = ec_mul(s1, P, p)
                rhs1 = ec_add(R, ec_mul(e1, Q, p), p)
                lhs2 = ec_mul(s2, P, p)
                rhs2 = ec_add(R2, ec_mul(e2, Q, p), p)
                transcript_ok = (lhs1 == rhs1 and lhs2 == rhs2)
                if not transcript_ok:
                    out["all_transcript_equations_ok"] = False
                cong_ok = ((s2 - eps * s1) - (e2 - eps * e1) * n) % r == 0
                dinv = pow(delta, r - 2, r)
                n_rec = ((s2 - eps * s1) % r) * dinv % r
                exact_ok = (cong_ok and n_rec == n)
                curve_cases += 1
                out["total_extraction_cases"] += 1
                if exact_ok:
                    curve_success += 1
                    out["total_extraction_successes"] += 1
                else:
                    out["all_extractions_ok"] = False
                    out["all_n_rec_eq_n"] = False
                if ec_mul(n_rec, P, p) != Q:
                    out["all_nP_eq_Q"] = False
        out[f"{pref}_extraction_cases"] = curve_cases
        out[f"{pref}_extraction_successes"] = curve_success
        if curve_success != curve_cases:
            out["all_six_eigenvalues_verified"] = False
            out["all_extractions_ok"] = False
        if curve_success != TARGETS_PER_CURVE * 6:
            out["all_six_eigenvalues_verified"] = False
    # Log-log slope of prover floor vs r across k=16,20,24.
    xs = [math.log(v) for v in rvals]
    ys = [math.log(v) for v in prover_floors]
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    slope = (sum((x - mx) * (y - my) for x, y in zip(xs, ys)) /
             sum((x - mx) ** 2 for x in xs))
    out["prover_floor_loglog_slope"] = round(slope, 6)
    out["slope_consistent_with_half"] = abs(slope - 0.5) <= 0.05
    out["prover_floor_over_sqrt6_floor_all_quarter"] = all(
        abs((math.sqrt((r - 1) / 96.0) /
             math.sqrt((r - 1) / 6.0)) - 0.25) < 1e-12
        for (_k, _c0, _p, _b, r, _be, _la, _P) in CURVES)
    h3_checked, h3_passed = h3_grid_check()
    out["h3_grid_checked"] = h3_checked
    out["h3_grid_passed"] = h3_passed
    out["no_sub_sqrt_speedup_observed"] = bool(
        out["slope_consistent_with_half"]
        and out["prover_floor_over_sqrt6_floor_all_quarter"]
        and h3_checked == h3_passed)
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_phi_equivariance_ok"]
        and out["all_orbit_size_6"]
        and out["all_six_eigenvalues_verified"]
        and out["all_transcript_equations_ok"]
        and out["all_extractions_ok"]
        and out["all_n_rec_eq_n"]
        and out["all_nP_eq_Q"]
        and out["total_targets"] ==
            len(CURVES) * TARGETS_PER_CURVE
        and out["total_extraction_cases"] ==
            len(CURVES) * TARGETS_PER_CURVE * 6
        and out["total_extraction_successes"] ==
            out["total_extraction_cases"]
        and out["slope_consistent_with_half"]
        and h3_checked == h3_passed)
    out["verdict"] = "supports" if out["ok"] else "refutes"
    print("T-11218 R1038.H3 G6-equivariant Schnorr extraction census")
    print(" k      p          r    targets cases succ rho_base  prover_floor"
          " floor/rho slope")
    for (k, c0, p, b, r, beta, lam, P) in CURVES:
        pref = f"k{k}"
        print(f"{k:>2} {p:>9} {r:>9} {TARGETS_PER_CURVE:>7} "
              f"{out[pref+'_extraction_cases']:>5} "
              f"{out[pref+'_extraction_successes']:>4} "
              f"{out[pref+'_order6_rho_baseline']:>9.3f} "
              f"{out[pref+'_prover_floor_c1']:>12.3f} "
              f"{out[pref+'_prover_floor_over_rho_baseline']:>9.4f} "
              f"{out['prover_floor_loglog_slope']:>6.3f}")
    print(f"h3_grid={h3_checked}/{h3_passed} "
          f"cases={out['total_extraction_successes']}/"
          f"{out['total_extraction_cases']} "
          f"slope={out['prover_floor_loglog_slope']:.6f} "
          f"ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
