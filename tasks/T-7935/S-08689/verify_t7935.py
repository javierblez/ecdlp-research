#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-7935 (Hasse-Frobenius.3 / R992):
Empirical separation of non-CM Sato-Tate semicircle distribution vs. CM j = 0
distribution across all primes p in [5, 5000].

  - Non-CM curve E1 / Q: y^2 = x^3 + x + 1  (Delta = -496 = -16 * 31; bad prime p = 31)
  - CM j = 0 curve E2 / Q: y^2 = x^3 + 7    (Delta = -21168 = -16 * 27 * 49; bad prime p = 7)

Computes exact Frobenius traces t_p = p + 1 - #E(F_p) across all 667 primes in [5, 5000],
verifies Hasse bound |t_p| <= 2*sqrt(p) on 100% of primes, verifies t_p = 0 on 100% of
primes p == 2 (mod 3) for E2, computes normalized angles theta_p = arccos(t_p / (2*sqrt(p))),
2nd and 4th empirical moments (all primes and good-reduction primes, plus p == 1 mod 3
conditional CM moments), kurtosis, and 8-bin angle histograms.
"""

import json
import math
from typing import List, Tuple


def sieve_primes(lo: int, hi: int) -> List[int]:
    is_p = [True] * (hi + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, math.isqrt(hi) + 1):
        if is_p[i]:
            for j in range(i * i, hi + 1, i):
                is_p[j] = False
    return [p for p in range(lo, hi + 1) if is_p[p]]


def frobenius_trace_exact(a: int, b: int, p: int) -> int:
    """
    Exact Frobenius trace t_p = p + 1 - #E(F_p) = -sum_{x=0}^{p-1} legendre(x^3 + a*x + b, p).
    Uses a precomputed O(p) quadratic-residue lookup table (exact for every p).
    """
    leg = [-1] * p
    leg[0] = 0
    for y in range(1, (p + 1) // 2):
        leg[(y * y) % p] = 1
    s = 0
    a_mod = a % p
    b_mod = b % p
    for x in range(p):
        rhs = (x * x * x + a_mod * x + b_mod) % p
        s += leg[rhs]
    return -s


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def verify_order_spotcheck(a: int, b: int, p: int, n: int) -> bool:
    """Find the first affine point on E(F_p) and verify [n]P = O."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            P = (x, 0)
            return ec_mul(n, P, a, p) is None
        if pow(rhs, (p - 1) >> 1, p) == 1:
            # Find y by simple search / Tonelli-Shanks
            if p % 4 == 3:
                y = pow(rhs, (p + 1) >> 2, p)
            else:
                q = p - 1
                s = 0
                while q % 2 == 0:
                    q //= 2
                    s += 1
                z = 2
                while pow(z, (p - 1) >> 1, p) != p - 1:
                    z += 1
                m, c, t, r = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) >> 1, p)
                while t != 1:
                    i = 1
                    tt = (t * t) % p
                    while tt != 1:
                        tt = (tt * tt) % p
                        i += 1
                    bv = pow(c, 1 << (m - i - 1), p)
                    m, c, t, r = i, (bv * bv) % p, (t * bv * bv) % p, (r * bv) % p
                y = r
            assert (y * y - rhs) % p == 0
            return ec_mul(n, (x, y), a, p) is None
    return False


def moments_and_angles(traces: List[Tuple[int, int]]) -> Tuple[float, float, float, float, List[int]]:
    """
    Compute exact empirical 1st, 2nd, 4th moments of x_p = t_p / (2*sqrt(p)) = cos(theta_p),
    plus kurtosis M4 / M2^2 and 8-bin angle histogram over [0, pi].
    """
    n = len(traces)
    m1 = 0.0
    m2 = 0.0
    m4 = 0.0
    bins = [0] * 8
    for p, t in traces:
        x = t / (2.0 * math.sqrt(p))
        # Clamp only for floating rounding at +-1
        x_clamped = max(-1.0, min(1.0, x))
        theta = math.acos(x_clamped)
        m1 += x
        x2 = x * x
        m2 += x2
        m4 += x2 * x2
        bi = min(7, int(8.0 * theta / math.pi))
        bins[bi] += 1
    m1 /= n
    m2 /= n
    m4 /= n
    kurt = m4 / (m2 * m2)
    return m1, m2, m4, kurt, bins


def main() -> None:
    violations = 0

    # Curve 1: non-CM y^2 = x^3 + x + 1, Delta = -16 * (4 + 27) = -496
    a1, b1 = 1, 1
    delta1 = -16 * (4 * a1 ** 3 + 27 * b1 ** 2)
    if delta1 != -496:
        violations += 1

    # Curve 2: CM j = 0 y^2 = x^3 + 7, Delta = -16 * (27 * 49) = -21168
    a2, b2 = 0, 7
    delta2 = -16 * (4 * a2 ** 3 + 27 * b2 ** 2)
    if delta2 != -21168:
        violations += 1

    primes = sieve_primes(5, 5000)
    num_primes = len(primes)

    e1_all: List[Tuple[int, int]] = []
    e1_good: List[Tuple[int, int]] = []
    e2_all: List[Tuple[int, int]] = []
    e2_good: List[Tuple[int, int]] = []
    e2_p1mod3_good: List[Tuple[int, int]] = []

    e1_hasse_ok = 0
    e2_hasse_ok = 0
    p_2mod3_count = 0
    e2_p2mod3_zero_count = 0
    p_1mod3_count = 0
    spotcheck_ok = 0
    spotcheck_total = 0

    for idx, p in enumerate(primes):
        # E1: y^2 = x^3 + x + 1
        t1 = frobenius_trace_exact(a1, b1, p)
        if t1 * t1 <= 4 * p:
            e1_hasse_ok += 1
        else:
            violations += 1
        e1_all.append((p, t1))
        if delta1 % p != 0:
            e1_good.append((p, t1))
            if idx % 33 == 0:
                spotcheck_total += 1
                if verify_order_spotcheck(a1, b1, p, p + 1 - t1):
                    spotcheck_ok += 1
                else:
                    violations += 1

        # E2: y^2 = x^3 + 7
        t2 = frobenius_trace_exact(a2, b2, p)
        if t2 * t2 <= 4 * p:
            e2_hasse_ok += 1
        else:
            violations += 1
        e2_all.append((p, t2))
        if delta2 % p != 0:
            e2_good.append((p, t2))
            if p % 3 == 1:
                e2_p1mod3_good.append((p, t2))
            if idx % 33 == 0:
                spotcheck_total += 1
                if verify_order_spotcheck(a2, b2, p, p + 1 - t2):
                    spotcheck_ok += 1
                else:
                    violations += 1

        if p % 3 == 2:
            p_2mod3_count += 1
            if t2 == 0:
                e2_p2mod3_zero_count += 1
            else:
                violations += 1
        elif p % 3 == 1:
            p_1mod3_count += 1

    # Moments for E1 (non-CM Sato-Tate)
    e1_all_m1, e1_all_m2, e1_all_m4, e1_all_kurt, _ = moments_and_angles(e1_all)
    e1_m1, e1_m2, e1_m4, e1_kurt, e1_bins = moments_and_angles(e1_good)

    # Moments for E2 (CM j = 0)
    e2_all_m1, e2_all_m2, e2_all_m4, e2_all_kurt, _ = moments_and_angles(e2_all)
    e2_m1, e2_m2, e2_m4, e2_kurt, e2_bins = moments_and_angles(e2_good)
    _, e2_split_m2, e2_split_m4, _, _ = moments_and_angles(e2_p1mod3_good)

    # Check empirical agreement with theoretical Sato-Tate vs CM predictions
    # Non-CM Sato-Tate: M2 = 0.25, M4 = 0.125, kurtosis = 2.0
    # CM j=0 mixture:   M2 = 0.25, M4 = 0.1875 (3/16), kurtosis = 3.0
    # CM j=0 p==1 mod3: M2 = 0.50, M4 = 0.375  (3/8)
    if abs(e1_m2 - 0.25) > 0.03 or abs(e1_m4 - 0.125) > 0.03:
        violations += 1
    if abs(e2_m2 - 0.25) > 0.03 or abs(e2_m4 - 0.1875) > 0.03:
        violations += 1
    if abs(e2_split_m2 - 0.5) > 0.05 or abs(e2_split_m4 - 0.375) > 0.05:
        violations += 1
    # Verify clear separation in 4th moment and kurtosis between CM and non-CM
    if not (e2_m4 - e1_m4 > 0.04 and e2_kurt - e1_kurt > 0.6):
        violations += 1

    # Central-bin Dirac spike fraction on E2 (bins 3+4 cover [3pi/8, 5pi/8] around pi/2)
    e1_center_frac = (e1_bins[3] + e1_bins[4]) / len(e1_good)
    e2_center_frac = (e2_bins[3] + e2_bins[4]) / len(e2_good)
    e2_exact_zero_frac = e2_p2mod3_zero_count / len(e2_good)
    e1_exact_zero_count = sum(1 for _, t in e1_good if t == 0)

    result = {
        "primes_in_5_to_5000": num_primes,
        "primes_1mod3": p_1mod3_count,
        "primes_2mod3": p_2mod3_count,
        "non_cm_delta": delta1,
        "non_cm_good_primes": len(e1_good),
        "non_cm_hasse_verified": e1_hasse_ok,
        "non_cm_zero_trace_count": e1_exact_zero_count,
        "non_cm_moment1_good": round(e1_m1, 6),
        "non_cm_moment2_good": round(e1_m2, 6),
        "non_cm_moment4_good": round(e1_m4, 6),
        "non_cm_moment2_all": round(e1_all_m2, 6),
        "non_cm_moment4_all": round(e1_all_m4, 6),
        "non_cm_kurtosis_good": round(e1_kurt, 4),
        "non_cm_center_bin_frac": round(e1_center_frac, 4),
        "sato_tate_pred_m2": 0.25,
        "sato_tate_pred_m4": 0.125,
        "cm_j0_delta": delta2,
        "cm_j0_good_primes": len(e2_good),
        "cm_j0_hasse_verified": e2_hasse_ok,
        "cm_j0_p2mod3_zero_traces": e2_p2mod3_zero_count,
        "cm_j0_p2mod3_all_zero": (e2_p2mod3_zero_count == p_2mod3_count),
        "cm_j0_zero_trace_frac_good": round(e2_exact_zero_frac, 4),
        "cm_j0_moment1_good": round(e2_m1, 6),
        "cm_j0_moment2_good": round(e2_m2, 6),
        "cm_j0_moment4_good": round(e2_m4, 6),
        "cm_j0_moment2_all": round(e2_all_m2, 6),
        "cm_j0_moment4_all": round(e2_all_m4, 6),
        "cm_j0_kurtosis_good": round(e2_kurt, 4),
        "cm_j0_p1mod3_moment2": round(e2_split_m2, 6),
        "cm_j0_p1mod3_moment4": round(e2_split_m4, 6),
        "cm_j0_center_bin_frac": round(e2_center_frac, 4),
        "cm_j0_pred_m2_mixture": 0.25,
        "cm_j0_pred_m4_mixture": 0.1875,
        "cm_j0_pred_m2_p1mod3": 0.5,
        "cm_j0_pred_m4_p1mod3": 0.375,
        "m4_gap_cm_minus_non_cm": round(e2_m4 - e1_m4, 6),
        "ec_order_spotchecks_passed": spotcheck_ok,
        "ec_order_spotchecks_total": spotcheck_total,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
