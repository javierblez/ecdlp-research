#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8413:
Semaev f3(x1,x2,x3) factor-base relation density vs. B/p birthday heuristic
on prime-order j=0 curves E_7: y^2 = x^3 + 7 over F_p.

Inline curves (p, exact prime group order r, beta with beta^2+beta+1=0):
  p=10477, r=10639, beta=716;
  p=20143, r=20359, beta=19767;
  p=40801, r=40543, beta=21425;
  p=80701, r=80779, beta=18871.

For each curve and B in {floor(sqrt(p)), floor(1.5*sqrt(p))}:
  - builds the exact factor base F_B = {P=(x,y) in E_7(F_p): 0 <= x < B}
    (both y signs for every square x^3+7);
  - samples 20,000 random pairs (P1,P2) in F_B x F_B with a deterministic
    seeded RNG, resampling inverse pairs P1=-P2 (whose sum is O and has no
    affine x3) and reporting the number excluded;
  - for every sampled affine sum P3 = -(P1+P2) (same x-coordinate as
    P1+P2), verifies the Semaev summation polynomial
      f3(x1,x2,x3) = (x1-x2)^2 x3^2
                     - 2*((x1+x2)*(x1*x2) + 2*7)*x3
                     + (x1*x2)^2 - 4*7*(x1+x2) = 0 (mod p);
  - counts sums with x3 < B as relations, compares empirical relation rate
    to B/p, and computes exact-binomial z-score using n=20,000 valid pairs;
  - repeats the same 20,000-pair test for the restricted subset of F_B
    consisting of beta-orbit representatives x = min(x, beta*x, beta^2*x);
  - reports any >3-sigma deviation from B/p and also exact full-pair
    enumeration counts as a cross-check.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental finite test
only; does not prove any general o(sqrt(r)) ECDLP or security claim.
"""
import json
import math
import random

B_COEFF = 7
CURVES = [
    (10477, 10639, 716),
    (20143, 20359, 19767),
    (40801, 40543, 21425),
    (80701, 80779, 18871),
]
SAMPLE_PAIRS = 20000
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
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (bb * bb) % p, (t * bb * bb) % p, (r * bb) % p
    return r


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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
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


def semaev_f3(x1, x2, x3, p, b=B_COEFF):
    return (
        (x1 - x2) ** 2 * x3 ** 2
        - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3
        + (x1 * x2) ** 2
        - 4 * b * (x1 + x2)
    ) % p


def build_factor_base(p, b, B):
    fb = []
    for x in range(B):
        y = sqrt_mod(x * x * x + b, p)
        if y is None:
            continue
        if y == 0:
            fb.append((x, 0))
        else:
            fb.append((x, y))
            fb.append((x, (-y) % p))
    return fb


def beta_orbit_reps(fb, beta, p):
    beta2 = beta * beta % p
    return [
        P for P in fb
        if P[0] == min(P[0], beta * P[0] % p, beta2 * P[0] % p)
    ]


def sample_pairs(fb, p, B, seed, n=SAMPLE_PAIRS):
    rng = random.Random(seed)
    sz = len(fb)
    attempts = 0
    inverse_excluded = 0
    valid = 0
    relations = 0
    f3_checks = 0
    f3_violations = 0
    while valid < n:
        attempts += 1
        P = fb[rng.randrange(sz)]
        Q = fb[rng.randrange(sz)]
        S = ec_add(P, Q, p)
        if S is None:
            inverse_excluded += 1
            continue
        valid += 1
        x1, x2, x3 = P[0], Q[0], S[0]
        f3_checks += 1
        if semaev_f3(x1, x2, x3, p) != 0:
            f3_violations += 1
        if x3 < B:
            relations += 1
    rate = relations / valid
    p0 = B / p
    se = math.sqrt(p0 * (1.0 - p0) / valid) if 0 < p0 < 1 else 0.0
    z = (rate - p0) / se if se > 0 else 0.0
    return {
        "fb_size": sz,
        "sample_valid_pairs": valid,
        "sample_attempts": attempts,
        "sample_inverse_pairs_excluded": inverse_excluded,
        "sample_relations": relations,
        "sample_rate": round(rate, 8),
        "expected_B_over_p": round(p0, 8),
        "sample_rate_ratio_to_B_over_p": round(rate / p0, 6) if p0 else 0.0,
        "sample_binomial_z": round(z, 4),
        "sample_f3_checks": f3_checks,
        "sample_f3_violations": f3_violations,
    }


def full_enumeration(fb, p, B):
    valid = 0
    inverse = 0
    relations = 0
    f3_violations = 0
    for P in fb:
        x1 = P[0]
        for Q in fb:
            S = ec_add(P, Q, p)
            if S is None:
                inverse += 1
                continue
            valid += 1
            x2, x3 = Q[0], S[0]
            if semaev_f3(x1, x2, x3, p) != 0:
                f3_violations += 1
            if x3 < B:
                relations += 1
    rate = relations / valid if valid else 0.0
    p0 = B / p
    se = math.sqrt(p0 * (1.0 - p0) / valid) if valid and 0 < p0 < 1 else 0.0
    z = (rate - p0) / se if se > 0 else 0.0
    return {
        "full_valid_pairs": valid,
        "full_inverse_pairs": inverse,
        "full_relations": relations,
        "full_rate": round(rate, 8),
        "full_rate_ratio_to_B_over_p": round(rate / p0, 6) if p0 else 0.0,
        "full_binomial_z": round(z, 4),
        "full_f3_violations": f3_violations,
    }


def main():
    violations = 0
    out = {
        "task_id": "T-8413",
        "curves_tested": len(CURVES),
        "sample_pairs_per_case": SAMPLE_PAIRS,
        "b": B_COEFF,
        "hypothesis_ratio_low": 0.85,
        "hypothesis_ratio_high": 1.15,
        "sigma_anomaly_threshold": 3.0,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    all_full_window_ok = True
    all_reps_window_ok = True
    all_full_exact_window_ok = True
    all_reps_exact_window_ok = True
    any_excess_gt3 = False
    any_abs_dev_gt3 = False
    max_abs_full_z = 0.0
    max_abs_reps_z = 0.0
    cases_full_in_window = 0
    cases_reps_in_window = 0
    cases_full_exact_in_window = 0
    cases_reps_exact_in_window = 0
    total_cases = len(CURVES) * 2

    for cidx, (p, r, beta) in enumerate(CURVES):
        curve_checks_ok = (
            is_probable_prime(p)
            and is_probable_prime(r)
            and p % 3 == 1
            and pow(beta, 3, p) == 1
            and beta != 1
            and (beta * beta + beta + 1) % p == 0
        )
        # Verify exact group order r on three deterministic nonzero points.
        pts = []
        for x in range(1, p):
            y = sqrt_mod(x * x * x + B_COEFF, p)
            if y is not None and y != 0:
                if (x, y) not in pts:
                    pts.append((x, y))
                if len(pts) >= 3:
                    break
        order_ok = all(
            ec_mul(r, P, p) is None and ec_mul(r - 1, P, p) == ec_neg(P, p)
            for P in pts
        )
        if not (curve_checks_ok and order_ok and len(pts) == 3):
            violations += 1
        out[f"curve_{cidx}_p"] = p
        out[f"curve_{cidx}_r"] = r
        out[f"curve_{cidx}_beta"] = beta
        out[f"curve_{cidx}_prime_order_ok"] = curve_checks_ok and order_ok

        sqrtp = math.isqrt(p)
        B_values = [
            ("1.0sqrt", sqrtp),
            ("1.5sqrt", math.isqrt((9 * p) // 4)),
        ]
        for bidx, (btag, B) in enumerate(B_values):
            fb = build_factor_base(p, B_COEFF, B)
            reps = beta_orbit_reps(fb, beta, p)
            fb_on_curve_ok = all(
                (y * y - (x * x * x + B_COEFF)) % p == 0 for x, y in fb
            )
            full_sample = sample_pairs(fb, p, B, 8413000 + cidx * 1000 + bidx * 100)
            reps_sample = sample_pairs(reps, p, B, 8413500 + cidx * 1000 + bidx * 100)
            full_exact = full_enumeration(fb, p, B)
            reps_exact = full_enumeration(reps, p, B)
            if (
                not fb_on_curve_ok
                or full_sample["sample_f3_violations"] != 0
                or reps_sample["sample_f3_violations"] != 0
                or full_exact["full_f3_violations"] != 0
                or reps_exact["full_f3_violations"] != 0
                or full_sample["sample_valid_pairs"] != SAMPLE_PAIRS
                or reps_sample["sample_valid_pairs"] != SAMPLE_PAIRS
            ):
                violations += 1

            prefix = f"curve_{cidx}_B{btag}"
            out[f"{prefix}_B"] = B
            out[f"{prefix}_fb_points_on_curve_ok"] = fb_on_curve_ok
            for k, v in full_sample.items():
                out[f"{prefix}_{k}"] = v
            for k, v in reps_sample.items():
                out[f"{prefix}_reps_{k}"] = v
            for k, v in full_exact.items():
                out[f"{prefix}_{k}"] = v
            for k, v in reps_exact.items():
                out[f"{prefix}_reps_{k}"] = v

            full_ratio = full_sample["sample_rate_ratio_to_B_over_p"]
            reps_ratio = reps_sample["sample_rate_ratio_to_B_over_p"]
            full_z = full_sample["sample_binomial_z"]
            reps_z = reps_sample["sample_binomial_z"]
            full_window = 0.85 <= full_ratio <= 1.15
            reps_window = 0.85 <= reps_ratio <= 1.15
            full_exact_ratio = full_exact["full_rate_ratio_to_B_over_p"]
            reps_exact_ratio = reps_exact["full_rate_ratio_to_B_over_p"]
            full_exact_window = 0.85 <= full_exact_ratio <= 1.15
            reps_exact_window = 0.85 <= reps_exact_ratio <= 1.15
            if full_window:
                cases_full_in_window += 1
            else:
                all_full_window_ok = False
            if reps_window:
                cases_reps_in_window += 1
            else:
                all_reps_window_ok = False
            if full_exact_window:
                cases_full_exact_in_window += 1
            else:
                all_full_exact_window_ok = False
            if reps_exact_window:
                cases_reps_exact_in_window += 1
            else:
                all_reps_exact_window_ok = False
            if full_z > 3.0 or reps_z > 3.0:
                any_excess_gt3 = True
            if abs(full_z) > 3.0 or abs(reps_z) > 3.0:
                any_abs_dev_gt3 = True
            max_abs_full_z = max(max_abs_full_z, abs(full_z))
            max_abs_reps_z = max(max_abs_reps_z, abs(reps_z))
            out[f"{prefix}_full_ratio_in_window"] = full_window
            out[f"{prefix}_reps_ratio_in_window"] = reps_window
            out[f"{prefix}_full_exact_ratio_in_window"] = full_exact_window
            out[f"{prefix}_reps_exact_ratio_in_window"] = reps_exact_window
            out[f"{prefix}_full_abs_z_gt_3sigma"] = abs(full_z) > 3.0
            out[f"{prefix}_reps_abs_z_gt_3sigma"] = abs(reps_z) > 3.0
            out[f"{prefix}_reps_excess_gt_3sigma"] = reps_z > 3.0

    hypothesis_supported = (
        all_full_window_ok
        and all_reps_window_ok
        and not any_excess_gt3
        and violations == 0
    )
    hypothesis_refuted = (
        not all_full_window_ok
        or not all_reps_window_ok
        or not all_full_exact_window_ok
        or not all_reps_exact_window_ok
    )

    # Compact flat timing-free JSON (keeps expected JSON compact and readable).
    compact = {
        "task_id": "T-8413",
        "curves": len(CURVES),
        "sample_pairs_per_case": SAMPLE_PAIRS,
        "b": B_COEFF,
        "ok": violations == 0,
        "violations": violations,
        "hypothesis_supported": hypothesis_supported,
        "hypothesis_refuted": hypothesis_refuted,
        "any_excess_gt3sigma": any_excess_gt3,
        "any_abs_dev_gt3sigma": any_abs_dev_gt3,
        "cases_sample_win_full": cases_full_in_window,
        "cases_sample_win_reps": cases_reps_in_window,
        "cases_exact_win_full": cases_full_exact_in_window,
        "cases_exact_win_reps": cases_reps_exact_in_window,
        "all_sample_win_full": all_full_window_ok,
        "all_sample_win_reps": all_reps_window_ok,
        "all_exact_win_full": all_full_exact_window_ok,
        "all_exact_win_reps": all_reps_exact_window_ok,
        "max_abs_sample_z_full": round(max_abs_full_z, 4),
        "max_abs_sample_z_reps": round(max_abs_reps_z, 4),
        "total_cases": total_cases,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    for cidx, (p, r, beta) in enumerate(CURVES):
        compact[f"p{cidx}"] = p
        compact[f"r{cidx}"] = r
        compact[f"beta{cidx}"] = beta
        compact[f"curve{cidx}_ok"] = out[f"curve_{cidx}_prime_order_ok"]
    for cidx, (p, r, beta) in enumerate(CURVES):
        sqrtp = math.isqrt(p)
        B_values = [("1.0sqrt", sqrtp), ("1.5sqrt", math.isqrt((9 * p) // 4))]
        for bidx, (btag, B) in enumerate(B_values):
            prefix = f"curve_{cidx}_B{btag}"
            short = f"c{cidx}b{bidx}"
            compact[f"{short}_B"] = B
            compact[f"{short}_fb"] = out[f"{prefix}_fb_size"]
            compact[f"{short}_rfb"] = out[f"{prefix}_reps_fb_size"]
            compact[f"{short}_inv"] = out[f"{prefix}_sample_inverse_pairs_excluded"]
            compact[f"{short}_f3bad"] = (
                out[f"{prefix}_sample_f3_violations"]
                + out[f"{prefix}_reps_sample_f3_violations"]
                + out[f"{prefix}_full_f3_violations"]
                + out[f"{prefix}_reps_full_f3_violations"]
            )
            compact[f"{short}_exp"] = out[f"{prefix}_expected_B_over_p"]
            compact[f"{short}_srel"] = out[f"{prefix}_sample_relations"]
            compact[f"{short}_srate"] = out[f"{prefix}_sample_rate"]
            compact[f"{short}_sratio"] = out[f"{prefix}_sample_rate_ratio_to_B_over_p"]
            compact[f"{short}_sz"] = out[f"{prefix}_sample_binomial_z"]
            compact[f"{short}_s_rrel"] = out[f"{prefix}_reps_sample_relations"]
            compact[f"{short}_s_rratio"] = out[f"{prefix}_reps_sample_rate_ratio_to_B_over_p"]
            compact[f"{short}_s_rz"] = out[f"{prefix}_reps_sample_binomial_z"]
            compact[f"{short}_erel"] = out[f"{prefix}_full_relations"]
            compact[f"{short}_en"] = out[f"{prefix}_full_valid_pairs"]
            compact[f"{short}_eratio"] = out[f"{prefix}_full_rate_ratio_to_B_over_p"]
            compact[f"{short}_ez"] = out[f"{prefix}_full_binomial_z"]
            compact[f"{short}_e_rratio"] = out[f"{prefix}_reps_full_rate_ratio_to_B_over_p"]
            compact[f"{short}_e_rz"] = out[f"{prefix}_reps_full_binomial_z"]
            compact[f"{short}_ewin"] = out[f"{prefix}_full_exact_ratio_in_window"]

    print("T-8413 Semaev f3 factor-base relation-density verifier: 4 j=0 curves x 2 B values x 20000 pairs.")
    for cidx, (p, r, beta) in enumerate(CURVES):
        sqrtp = math.isqrt(p)
        B1 = sqrtp
        B2 = math.isqrt((9 * p) // 4)
        print(f"curve_{cidx}: p={p}, r={r}, beta={beta}, B1={B1}, B2={B2}")
    compact_json = json.dumps(compact, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
