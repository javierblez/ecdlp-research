#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9188:
Semaev f_3 small-x factor-base relation probability on
E: y^2 = x^3 + 7 over F_p, p = 1048583, B = 1024.

Enumerates all affine points in F_B = {(x,y) on E : 0 <= x < B}.
Since |F_B|^2 <= 1.2e6, exhaustively checks all ordered pairs (P1,P2)
with distinct abscissae x1 != x2, counts exact 2-split relations
x(P1+P2) < B, verifies the Semaev S_3 polynomial
  f3(x1,x2,x3) = (x1-x2)^2 x3^2
    - 2((x1+x2)(x1 x2 + a) + 2b) x3
    + ((x1 x2 - a)^2 - 4b(x1+x2))
vanishes on every hit, and compares the empirical rate and binomial
z-score against the uniform prediction B/p.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import sys
import time

SEED = 9188
P_MOD = 1048583
A_CURVE = 0
B_CURVE = 7
B_FACTOR = 1024
MAX_EXHAUSTIVE_SQUARE = 1200000


def is_prime_trial(n):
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_p3mod4(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    r = pow(a, (p + 1) // 4, p)
    return r if (r * r) % p == a else None


def s3_eval(a, b, u, v, w, p):
    return (
        (u - v) * (u - v) % p * (w * w % p)
        - 2 * (((u + v) % p) * ((u * v + a) % p) + 2 * b) * w
        + ((u * v - a) % p) * ((u * v - a) % p)
        - 4 * b * ((u + v) % p)
    ) % p


def main():
    t0 = time.perf_counter()
    p = P_MOD
    a = A_CURVE
    b = B_CURVE
    B = B_FACTOR
    violations = 0
    prime_ok = is_prime_trial(p)
    p_mod3 = p % 3
    p_mod4 = p % 4
    if not prime_ok:
        violations += 1

    # Enumerate F_B grouped by x-coordinate (0, 1, or 2 y values per x).
    xmap = {}
    f_points = 0
    points_on_curve_ok = 0
    for x in range(B):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            ys = [0]
        else:
            y = sqrt_p3mod4(rhs, p)
            if y is None:
                continue
            ys = [y, (p - y) % p]
        valid_ys = []
        for yy in ys:
            f_points += 1
            if (yy * yy - rhs) % p == 0:
                points_on_curve_ok += 1
                valid_ys.append(yy)
            else:
                violations += 1
        if valid_ys:
            xmap[x] = valid_ys

    distinct_x = len(xmap)
    f_total = sum(len(v) for v in xmap.values())
    same_abscissa_pairs = sum(len(v) * len(v) for v in xmap.values())
    total_ordered_distinct_x = f_total * f_total - same_abscissa_pairs
    exhaustive_ok = (f_total * f_total <= MAX_EXHAUSTIVE_SQUARE)
    if f_total != f_points:
        violations += 1

    # Precompute inverses of all nonzero differences between factor-base x's.
    inv_diff = {}
    for d in range(1, B):
        inv_diff[d] = pow(d, -1, p)

    hits = 0
    s3_verified = 0
    pairs_checked = 0
    xs = sorted(xmap.keys())
    for x1 in xs:
        ys1 = xmap[x1]
        for x2 in xs:
            if x2 == x1:
                continue
            ys2 = xmap[x2]
            if x2 > x1:
                inv_d = inv_diff[x2 - x1]
            else:
                inv_d = (-inv_diff[x1 - x2]) % p
            for y1 in ys1:
                for y2 in ys2:
                    pairs_checked += 1
                    m = (y2 - y1) % p * inv_d % p
                    x3 = (m * m - x1 - x2) % p
                    if x3 < B:
                        hits += 1
                        if s3_eval(a, b, x1, x2, x3, p) == 0:
                            s3_verified += 1
                        else:
                            violations += 1

    pairs_ok = (
        pairs_checked == total_ordered_distinct_x
        and pairs_checked >= 200000
        and exhaustive_ok
    )
    if not pairs_ok:
        violations += 1
    if s3_verified != hits:
        violations += 1
    if not (f_points > 0 and points_on_curve_ok == f_points):
        violations += 1

    empirical = hits / float(pairs_checked) if pairs_checked else 0.0
    uniform_pred = B / float(p)
    ratio = empirical / uniform_pred if uniform_pred else 0.0
    lower_band = 0.80
    upper_band = 1.20
    within_20pct = (lower_band <= ratio <= upper_band)
    expected_hits = pairs_checked * uniform_pred
    sd = math.sqrt(pairs_checked * uniform_pred * (1.0 - uniform_pred))
    z_score = (hits - expected_hits) / sd if sd > 0 else 0.0

    all_ok = (
        violations == 0
        and prime_ok
        and pairs_ok
        and s3_verified == hits
        and within_20pct
    )
    out = {
        "task_id": "T-9188",
        "seed": SEED,
        "p": p,
        "a": a,
        "b": b,
        "B": B,
        "p_mod3": p_mod3,
        "p_mod4": p_mod4,
        "prime_ok": prime_ok,
        "factor_base_points": f_total,
        "factor_base_distinct_x": distinct_x,
        "all_factor_base_points_on_curve_ok": points_on_curve_ok == f_points,
        "same_abscissa_excluded_pairs": same_abscissa_pairs,
        "total_ordered_distinct_x_pairs": total_ordered_distinct_x,
        "exhaustive_threshold_ok": exhaustive_ok,
        "pairs_checked": pairs_checked,
        "at_least_200k_pairs_ok": pairs_checked >= 200000,
        "relation_hits": hits,
        "s3_verified_on_hits": s3_verified,
        "empirical_probability": round(empirical, 12),
        "uniform_prediction_B_over_p": round(uniform_pred, 12),
        "ratio_empirical_to_uniform": round(ratio, 6),
        "within_20pct_band": within_20pct,
        "band_low": lower_band,
        "band_high": upper_band,
        "binomial_expected_hits": round(expected_hits, 6),
        "binomial_z_score": round(z_score, 6),
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "SUPPORTED" if all_ok else "REFUTED",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9188 in {elapsed:.3f}s; p={p}, B={B}, "
        f"|F_B|={f_total}, distinct_x={distinct_x}, pairs={pairs_checked}, "
        f"hits={hits}, s3_ok={s3_verified}/{hits}, "
        f"rate={empirical:.9f}, B/p={uniform_pred:.9f}, "
        f"ratio={ratio:.4f}, z={z_score:.4f}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
