#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11257 (ECDLP.R1040.H3).

Part A: Lean arithmetic grid for H3:
  from K <= k0 and r-1 <= 24 c K^2 W_col^2 conclude
  r-1 <= 24 c k0^2 W_col^2 and k0=1 -> r-1 <= 24 c W_col^2.

Part B: deterministic census on certified prime-order pseudo-Mersenne j=0
curves E_b/F_p : y^2 = x^3 + b across bit sizes k in {7,10,13,16,20}:
  * certify p=2^k-c prime, p=1 mod 3, b !=0, exact Legendre point count = r
    with r prime >3, nonzero discriminant, and [r]G=O;
  * check cube roots beta mod p and lambda mod r (beta^2+beta+1=0 mod p,
    lambda^2+lambda+1=0 mod r), and that the actual endomorphism
    phi(x,y)=(beta*x,y) maps G to [lambda]G or [lambda^2]G with phi^3(G)=G;
  * run ECDSA nonce-collision extraction for all six G6 multipliers
    eps in {+1,-1,+lambda,-lambda,+lambda^2,-lambda^2}, checking
    scalar equations, actual nonce point orbit R2=[eps]R1, ECDSA group
    equations [s_i]R_i=[z_i]G+[t_i]Q, and [n_rec]G=Q;
  * report resource counts and compare against the calibrated sqrt(6)
    order-6 Pollard-rho baseline sqrt((r-1)/6) (with H3 collapse floor
    sqrt((r-1)/24) at c=K=1, same Theta(sqrt(r)/sqrt(6)) scale).

The synthetic extraction/verification operation count is clearly separated
from collision-search work: the census knows the secret and colliding nonce
and measures verification/accounting overhead only; it does not construct an
ECDLP attack.  Final line is flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import math
import random

SEED = 104003
TRIALS_PER_EPS = 3
CURVES = [
    (7, 1, 127, 29, 109),
    (10, 3, 1021, 10, 1069),
    (13, 1, 8191, 7, 8011),
    (16, 15, 65521, 17, 65353),
    (20, 3, 1048573, 2, 1049791),
]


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


def ec_add_counted(P, Q, p):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None, 1
        lam = (3 * x1 * x1) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3), 1


def ec_mul_counted(k, P, p):
    if k < 0:
        k %= p
    R = None
    A = P
    ops = 0
    while k > 0:
        if k & 1:
            R, c = ec_add_counted(R, A, p)
            ops += c
        k >>= 1
        if k:
            A, c = ec_add_counted(A, A, p)
            ops += c
    return R, ops


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        t = t * b * b % p
        c = b * b % p
        m = i
    return r


def cube_root_of_unity(p):
    for a in range(2, p):
        b = pow(a, (p - 1) // 3, p)
        if b != 1:
            if (b * b + b + 1) % p == 0:
                return b
    return None


def find_generator(p, b):
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            y = min(y, p - y)
            return (x, y)
    return None


def exact_point_count(p, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + b) % p]
    return p + 1 + s


def h3_check(rn, c, k0, K, W):
    if not (K <= k0 and rn <= 24 * c * K * K * W * W):
        return True, False
    ok1 = rn <= 24 * c * k0 * k0 * W * W
    ok2 = True
    if k0 == 1:
        ok2 = rn <= 24 * c * W * W
    return bool(ok1 and ok2), True


def main():
    out = {
        "task": "T-11257",
        "seed": SEED,
        "trials_per_eps": TRIALS_PER_EPS,
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "all_cm_endomorphism_ok": True,
        "all_orbit_relations_ok": True,
        "all_ecdsa_group_equations_ok": True,
        "all_extractions_exact": True,
        "all_witness_group_checks_ok": True,
        "total_extraction_trials": 0,
        "total_extraction_successes": 0,
        "total_orbit_checks": 0,
        "total_orbit_checks_ok": 0,
        "total_ecdsa_group_checks": 0,
        "total_ecdsa_group_checks_ok": 0,
        "total_witness_checks": 0,
        "total_witness_checks_ok": 0,
        "total_synthetic_verification_ops": 0,
        "total_order6_rho_baseline_ops": 0.0,
        "total_h3_floor_ops_c1_k1": 0.0,
        "max_synthetic_over_rho_baseline": 0.0,
        "h3_grid_checked": 0,
        "h3_grid_passed": 0,
        "h3_random_checked": 0,
        "h3_random_passed": 0,
        "baseline_scale_checks": 0,
        "baseline_scale_violations": 0,
        "census_violations": 0,
        "h3_violations": 0,
    }
    # Part A: H3 arithmetic grid.
    for c in range(0, 4):
        for K in range(0, 4):
            for k0 in range(K, 6):
                for W in range(0, 6):
                    for rn in range(0, 101):
                        ok, act = h3_check(rn, c, k0, K, W)
                        if act:
                            out["h3_grid_checked"] += 1
                            if ok:
                                out["h3_grid_passed"] += 1
                            else:
                                out["h3_violations"] += 1
    rng_h3 = random.Random(SEED + 900001)
    for _ in range(5000):
        c = rng_h3.randint(0, 200)
        K = rng_h3.randint(0, 20)
        k0 = rng_h3.randint(K, K + 20)
        W = rng_h3.randint(0, 50)
        floor = 24 * c * K * K * W * W
        rn = rng_h3.randint(0, floor + 5)
        ok, act = h3_check(rn, c, k0, K, W)
        if act:
            out["h3_random_checked"] += 1
            if ok:
                out["h3_random_passed"] += 1
            else:
                out["h3_violations"] += 1
    # Part B: curve census.
    for (k, c_pm, p, b, r) in CURVES:
        pref = f"p{p}"
        curve_rng = random.Random(SEED + k)
        out[f"{pref}_seed"] = SEED + k
        exact_count = exact_point_count(p, b)
        pseudo_ok = (p + c_pm == 1 << k)
        p_ok = is_prime(p) and p % 3 == 1
        r_ok = is_prime(r) and r > 3 and r != p
        disc_ok = (27 * b * b) % p != 0
        beta = cube_root_of_unity(p)
        lam = cube_root_of_unity(r)
        beta_ok = beta is not None and (beta * beta + beta + 1) % p == 0
        lam_ok = (lam is not None and lam != 0 and lam != 1 and
                  (lam * lam + lam + 1) % r == 0)
        G = find_generator(p, b)
        if G is None:
            out["all_curves_certified"] = False
            out["census_violations"] += 1
            continue
        gx, gy = G
        g_on_curve = ((gy * gy - (gx * gx % p * gx + b)) % p == 0)
        rG, _ = ec_mul_counted(r, G, p)
        order_ok = rG is None
        cert = (pseudo_ok and p_ok and r_ok and disc_ok and b % p != 0
                and exact_count == r and g_on_curve and order_ok
                and beta_ok and lam_ok)
        out[f"{pref}_certified"] = bool(cert)
        out[f"{pref}_exact_point_count"] = exact_count
        out[f"{pref}_r"] = r
        out[f"{pref}_beta"] = beta if beta is not None else -1
        out[f"{pref}_lambda"] = lam if lam is not None else -1
        out[f"{pref}_Gx"] = gx
        out[f"{pref}_Gy"] = gy
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["census_violations"] += 1
        # Actual CM endomorphism check phi(x,y)=(beta*x,y) on G.
        phiG = (beta * gx % p, gy)
        lamG, _ = ec_mul_counted(lam % r, G, p)
        lam2G, _ = ec_mul_counted((lam * lam) % r, G, p)
        phiG2 = (beta * phiG[0] % p, phiG[1])
        phiG3 = (beta * phiG2[0] % p, phiG2[1])
        cm_ok = ((phiG == lamG or phiG == lam2G) and phiG3 == G)
        out[f"{pref}_cm_endomorphism_ok"] = bool(cm_ok)
        if not cm_ok:
            out["all_cm_endomorphism_ok"] = False
            out["census_violations"] += 1
        orbit = [1 % r, (-1) % r, lam % r, (-lam) % r,
                 (lam * lam) % r, (-(lam * lam)) % r]
        six_distinct = (len(set(orbit)) == 6)
        if not six_distinct:
            out["census_violations"] += 1
        trials_curve = successes_curve = 0
        orbit_ok_curve = ecdsa_ok_curve = witness_ok_curve = 0
        ecdsa_checks_curve = ops_sum = 0
        for eps in orbit:
            got_for_eps = 0
            attempts = 0
            while got_for_eps < TRIALS_PER_EPS and attempts < 100:
                attempts += 1
                n = curve_rng.randrange(1, r)
                k1 = curve_rng.randrange(1, r)
                s1 = curve_rng.randrange(1, r)
                s2 = curve_rng.randrange(1, r)
                t1 = curve_rng.randrange(1, r)
                t2 = curve_rng.randrange(1, r)
                D = (eps * s2 * t1 - s1 * t2) % r
                if D == 0:
                    continue
                dinv = pow(D, r - 2, r)
                k2 = (eps * k1) % r
                if k2 == 0:
                    continue
                z1 = (s1 * k1 - t1 * n) % r
                z2 = (s2 * k2 - t2 * n) % r
                B = (s1 * z2 - eps * s2 * z1) % r
                n_rec = B * dinv % r
                h1_ok = (s1 * k1 - (z1 + t1 * n)) % r == 0
                h2_ok = (s2 * k2 - (z2 + t2 * n)) % r == 0
                h3_ok = (k2 - eps * k1) % r == 0
                h4_ok = (D * dinv - 1) % r == 0
                got_for_eps += 1
                # Counted group-side transcript and extraction verification.
                Q, oQ = ec_mul_counted(n, G, p)
                R1, oR1 = ec_mul_counted(k1, G, p)
                R2, oR2 = ec_mul_counted(k2, G, p)
                Rorb, oRo = ec_mul_counted(eps % r, R1, p)
                orbit_ok = (R2 == Rorb)
                s1R1, o1 = ec_mul_counted(s1, R1, p)
                z1G, o2 = ec_mul_counted(z1, G, p)
                t1Q, o3 = ec_mul_counted(t1, Q, p)
                rhs1, o4 = ec_add_counted(z1G, t1Q, p)
                s2R2, o5 = ec_mul_counted(s2, R2, p)
                z2G, o6 = ec_mul_counted(z2, G, p)
                t2Q, o7 = ec_mul_counted(t2, Q, p)
                rhs2, o8 = ec_add_counted(z2G, t2Q, p)
                eq1_ok = (s1R1 == rhs1)
                eq2_ok = (s2R2 == rhs2)
                nrecG, o9 = ec_mul_counted(n_rec, G, p)
                witness_ok = (nrecG == Q)
                extraction_ok = bool(
                    h1_ok and h2_ok and h3_ok and h4_ok and n_rec == n
                    and orbit_ok and eq1_ok and eq2_ok and witness_ok)
                ops_trial = (oQ + oR1 + oR2 + oRo + o1 + o2 + o3 + o4 +
                             o5 + o6 + o7 + o8 + o9)
                ops_sum += ops_trial
                trials_curve += 1
                out["total_orbit_checks"] += 1
                out["total_ecdsa_group_checks"] += 2
                out["total_witness_checks"] += 1
                if orbit_ok:
                    orbit_ok_curve += 1
                    out["total_orbit_checks_ok"] += 1
                else:
                    out["all_orbit_relations_ok"] = False
                if eq1_ok and eq2_ok:
                    ecdsa_ok_curve += 2
                    out["total_ecdsa_group_checks_ok"] += 2
                else:
                    out["all_ecdsa_group_equations_ok"] = False
                if witness_ok:
                    witness_ok_curve += 1
                    out["total_witness_checks_ok"] += 1
                else:
                    out["all_witness_group_checks_ok"] = False
                if extraction_ok:
                    successes_curve += 1
                    out["total_extraction_successes"] += 1
                else:
                    out["all_extractions_exact"] = False
                if not (h1_ok and h2_ok and h3_ok and h4_ok):
                    out["census_violations"] += 1
                if not extraction_ok:
                    out["census_violations"] += 1
                out["total_synthetic_verification_ops"] += ops_trial
        out["total_extraction_trials"] += trials_curve
        out[f"{pref}_trials"] = trials_curve
        out[f"{pref}_extraction_successes"] = successes_curve
        out[f"{pref}_orbit_checks_ok"] = orbit_ok_curve
        out[f"{pref}_ecdsa_group_checks_ok"] = ecdsa_ok_curve
        out[f"{pref}_witness_checks_ok"] = witness_ok_curve
        sqrt_r = math.sqrt(r)
        rho_baseline = math.sqrt((r - 1) / 6.0)
        floor_c1k1 = math.sqrt((r - 1) / 24.0)
        mean_ops = ops_sum / trials_curve if trials_curve else 0.0
        out[f"{pref}_sqrt_r"] = round(sqrt_r, 6)
        out[f"{pref}_order6_rho_baseline_ops"] = round(rho_baseline, 6)
        out[f"{pref}_h3_floor_ops_c1_k1"] = round(floor_c1k1, 6)
        out[f"{pref}_synthetic_verification_ops_mean"] = round(mean_ops, 6)
        ratio = mean_ops / rho_baseline if rho_baseline > 0 else 0.0
        out[f"{pref}_synthetic_over_rho_baseline"] = round(ratio, 6)
        out["total_order6_rho_baseline_ops"] += rho_baseline
        out["total_h3_floor_ops_c1_k1"] += floor_c1k1
        if ratio > out["max_synthetic_over_rho_baseline"]:
            out["max_synthetic_over_rho_baseline"] = round(ratio, 6)
        # Baseline scaling check: floor at c=K=1 is exactly half the
        # calibrated order-6 rho baseline, both same Theta(sqrt(r)/sqrt6).
        out["baseline_scale_checks"] += 2
        if abs(2.0 * floor_c1k1 - rho_baseline) > 1e-9:
            out["baseline_scale_violations"] += 1
        if not (floor_c1k1 <= rho_baseline):
            out["baseline_scale_violations"] += 1
    out["mean_synthetic_over_rho_baseline"] = round(
        out["total_synthetic_verification_ops"] /
        (out["total_extraction_trials"] *
         (out["total_order6_rho_baseline_ops"] / len(CURVES))), 6)
    out["h3_floor_to_rho_baseline_ratio"] = round(
        out["total_h3_floor_ops_c1_k1"] /
        out["total_order6_rho_baseline_ops"], 6)
    out["k_values_csv"] = ",".join(str(c[0]) for c in CURVES)
    out["total_violations"] = (
        out["census_violations"] + out["h3_violations"] +
        out["baseline_scale_violations"])
    out["ok"] = bool(
        out["total_violations"] == 0
        and out["all_curves_certified"]
        and out["all_cm_endomorphism_ok"]
        and out["all_orbit_relations_ok"]
        and out["all_ecdsa_group_equations_ok"]
        and out["all_extractions_exact"]
        and out["all_witness_group_checks_ok"]
        and out["curves_certified"] == len(CURVES)
        and out["total_extraction_trials"] ==
            len(CURVES) * 6 * TRIALS_PER_EPS
        and out["total_extraction_successes"] ==
            out["total_extraction_trials"]
        and out["total_orbit_checks_ok"] ==
            out["total_orbit_checks"]
        and out["total_ecdsa_group_checks_ok"] ==
            out["total_ecdsa_group_checks"]
        and out["total_witness_checks_ok"] ==
            out["total_witness_checks"]
        and out["h3_grid_checked"] > 0
        and out["h3_grid_passed"] == out["h3_grid_checked"]
        and out["h3_random_checked"] > 0
        and out["h3_random_passed"] == out["h3_random_checked"]
        and out["baseline_scale_checks"] > 0)
    print("T-11257 R1040.H3 collapse and pseudo-Mersenne j=0 census")
    print(f"curves={out['curves_certified']}/{len(CURVES)} "
          f"k={out['k_values_csv']} "
          f"extractions={out['total_extraction_successes']}/"
          f"{out['total_extraction_trials']} "
          f"orbit={out['total_orbit_checks_ok']}/"
          f"{out['total_orbit_checks']} "
          f"ecdsa_eq={out['total_ecdsa_group_checks_ok']}/"
          f"{out['total_ecdsa_group_checks']} "
          f"witness={out['total_witness_checks_ok']}/"
          f"{out['total_witness_checks']} "
          f"h3_grid={out['h3_grid_passed']}/{out['h3_grid_checked']} "
          f"h3_random={out['h3_random_passed']}/{out['h3_random_checked']} "
          f"h3_floor/rho={out['h3_floor_to_rho_baseline_ratio']} "
          f"violations={out['total_violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
