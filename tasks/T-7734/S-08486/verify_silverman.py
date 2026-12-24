#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for totalized Silverman height bounds and
Neron-Tate canonical heights on rational elliptic curves E/Q.

Checks, using exact Fraction arithmetic:
  * totalized naiveHeight (0 at infinity, log max(|num x|, den x) affinely);
  * 2-torsion integrality and height bound x.den = 1, |x.num| <= 1+|a|+|b|;
  * totalized doubling bound |h(2P) - 4 h(P)| <= C_dbl;
  * two-sided parallelogram bound for all pairs, including P=0, Q=0, P=Q,
    P=-Q, rational 2-torsion, and distinct-x pairs;
  * Tate limit sequence h(2^k P)/4^k convergence, bounded difference,
    exact approximate parallelogram law, quadraticity checks, and torsion vanishing.

Scope: arithmetic-geometry height theory only; no sub-sqrt ECDLP claim.
"""
from fractions import Fraction
import json
import math


def ec_neg(P):
    if P is None:
        return None
    return (P[0], -P[1])


def ec_add(P, Q, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 + a) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def ec_mul(k, P, a):
    if k < 0:
        return ec_mul(-k, ec_neg(P), a)
    R = None
    S = P
    while k > 0:
        if k & 1:
            R = ec_add(R, S, a)
        S = ec_add(S, S, a)
        k >>= 1
    return R


def on_curve(P, a, b):
    if P is None:
        return True
    x, y = P
    return y * y == x * x * x + a * x + b


def h_naive(P):
    if P is None:
        return 0.0
    x = P[0]
    return math.log(max(abs(x.numerator), x.denominator))


def tate(P, a, k):
    Q = P
    for _ in range(k):
        Q = ec_add(Q, Q, a)
    return h_naive(Q) / (4 ** k)


def main():
    violations = 0
    curves_checked = 0
    on_curve_checks = 0
    two_torsion_checks = 0
    doubling_checks = 0
    parallelogram_checks = 0
    upper_checks = 0
    lower_checks = 0
    zero_cases = 0
    equal_cases = 0
    opposite_cases = 0
    distinct_x_cases = 0
    canonical_checks = 0
    convergence_checks = 0
    torsion_vanish_checks = 0
    max_para_excess = 0.0
    max_dbl_excess = 0.0

    # (a, b, base points, torsion points with exact order, k_limit)
    curves = [
        (0, -2, [(Fraction(3), Fraction(5)),
                 (Fraction(129, 100), Fraction(-383, 1000))], [], 5),
        (0, 1, [(Fraction(2), Fraction(3)), (Fraction(0), Fraction(1))],
         [((Fraction(-1), Fraction(0)), 2),
          ((Fraction(0), Fraction(1)), 3),
          ((Fraction(2), Fraction(3)), 6)], 5),
        (-1, 0, [(Fraction(-1), Fraction(0)), (Fraction(0), Fraction(0)),
                 (Fraction(1), Fraction(0))],
         [((Fraction(-1), Fraction(0)), 2),
          ((Fraction(0), Fraction(0)), 2),
          ((Fraction(1), Fraction(0)), 2)], 4),
        (0, 17, [(Fraction(-2), Fraction(3)), (Fraction(2), Fraction(5))], [], 5),
        (2, 1, [(Fraction(0), Fraction(1)), (Fraction(1), Fraction(2))], [], 5),
        (-1, 1, [(Fraction(1), Fraction(1)), (Fraction(0), Fraction(1))], [], 5),
    ]

    for a, b, bases, torsion_specs, klim in curves:
        a = Fraction(a)
        b = Fraction(b)
        delta = 4 * a * a * a + 27 * b * b
        if delta == 0:
            violations += 1
            continue
        curves_checked += 1
        L = 1 + abs(a) + abs(b)
        C_dbl = math.log(1401 * (L ** 5))
        C_up = math.log(40 * L * L)
        C_total = max(C_up, C_dbl + 0.5 * C_up, 6.0 * math.log(float(L)) + 1.0)

        points = [None]
        for P in bases:
            on_curve_checks += 1
            if not on_curve(P, a, b):
                violations += 1
            points.append(P)
            points.append(ec_neg(P))
        for P in list(points[:6]):
            for Q in list(points[:6]):
                if P is not None and Q is not None:
                    R = ec_add(P, Q, a)
                    if not on_curve(R, a, b):
                        violations += 1
                    if R is not None and R not in points and len(points) < 14:
                        points.append(R)
                    D = ec_add(P, ec_neg(Q), a)
                    if not on_curve(D, a, b):
                        violations += 1
                    if D is not None and D not in points and len(points) < 14:
                        points.append(D)

        # 2-torsion integrality and height bound.
        two_torsion_points = []
        for P in points:
            if P is None:
                continue
            if ec_add(P, P, a) is None:
                two_torsion_points.append(P)
                two_torsion_checks += 1
                xnum = P[0].numerator
                xden = P[0].denominator
                if xden != 1 or abs(xnum) > L:
                    violations += 1
                if h_naive(P) > math.log(float(L)) + 1e-12:
                    violations += 1
        for T, order in torsion_specs:
            two_torsion_checks += 1
            if not on_curve(T, a, b) or ec_mul(order, T, a) is not None:
                violations += 1
            if order == 2:
                if T[0].denominator != 1 or abs(T[0].numerator) > L:
                    violations += 1
                if h_naive(T) > math.log(float(L)) + 1e-12:
                    violations += 1

        # Totalized doubling bound for every generated point (including O and 2-torsion).
        for P in points:
            doubling_checks += 1
            lhs = abs(h_naive(ec_mul(2, P, a)) - 4.0 * h_naive(P))
            if lhs > C_dbl + 1e-9:
                violations += 1
                max_dbl_excess = max(max_dbl_excess, lhs - C_dbl)

        # Totalized two-sided and upper/lower parallelogram bounds for all pairs.
        pq_points = points[:12]
        for P in pq_points:
            for Q in pq_points:
                parallelogram_checks += 1
                if P is None or Q is None:
                    zero_cases += 1
                elif P == Q:
                    equal_cases += 1
                elif P == ec_neg(Q):
                    opposite_cases += 1
                elif P[0] != Q[0]:
                    distinct_x_cases += 1
                S = h_naive(ec_add(P, Q, a)) + h_naive(ec_add(P, ec_neg(Q), a))
                R = 2.0 * h_naive(P) + 2.0 * h_naive(Q)
                diff = S - R
                if abs(diff) > C_total + 1e-9:
                    violations += 1
                    max_para_excess = max(max_para_excess, abs(diff) - C_total)
                if S > R + C_up + 1e-9:
                    violations += 1
                else:
                    upper_checks += 1
                if R - C_total <= S + 1e-9:
                    lower_checks += 1
                else:
                    violations += 1

        # Canonical height checks: Tate limits, bounded difference, parallelogram,
        # approximate quadraticity, and torsion vanishing.
        canon_points = [P for P in points[:6] if P is not None][:4]
        vals = {}
        for P in canon_points:
            prev = None
            seq = []
            for k in range(klim + 1):
                ak = tate(P, a, k)
                seq.append(ak)
                if prev is not None:
                    convergence_checks += 1
                    bound = C_dbl / (3.0 * (4.0 ** (k - 1)))
                    if abs(ak - prev) > bound + 1e-9:
                        violations += 1
                prev = ak
            vals[P] = seq[-1]
            canonical_checks += 1
            if abs(seq[-1] - h_naive(P)) > C_dbl / 3.0 + 1e-7:
                violations += 1
            # Compare successive approximations to a numerical limit estimate.
            if len(seq) >= 3:
                est = seq[-1]
                if abs(seq[-2] - est) > 1e-3 * max(1.0, abs(est)) + C_dbl / (3.0 * 4.0 ** (klim - 1)):
                    violations += 1
        if len(canon_points) >= 2:
            P, Q = canon_points[0], canon_points[1]
            hp = tate(P, a, klim - 1)
            hq = tate(Q, a, klim - 1)
            hpq = tate(ec_add(P, Q, a), a, klim - 1)
            hpmq = tate(ec_add(P, ec_neg(Q), a), a, klim - 1)
            canonical_checks += 1
            if abs((hpq + hpmq) - (2.0 * hp + 2.0 * hq)) > 0.05 * max(1.0, hp + hq) + 1e-6:
                violations += 1
            for m in (-2, -1, 2, 3):
                hmP = tate(ec_mul(m, P, a), a, max(1, klim - 1))
                hP = tate(P, a, max(1, klim - 1))
                canonical_checks += 1
                if abs(hmP - (m * m) * hP) > 0.08 * max(1.0, (m * m) * hP) + 1e-6:
                    violations += 1
        for T, order in torsion_specs:
            torsion_vanish_checks += 1
            if tate(T, a, klim + 1) > 0.01 + 1e-9:
                violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "curves_checked": curves_checked,
        "on_curve_checks": on_curve_checks,
        "two_torsion_checks": two_torsion_checks,
        "doubling_checks": doubling_checks,
        "parallelogram_checks": parallelogram_checks,
        "upper_checks": upper_checks,
        "lower_checks": lower_checks,
        "zero_cases": zero_cases,
        "equal_cases": equal_cases,
        "opposite_cases": opposite_cases,
        "distinct_x_cases": distinct_x_cases,
        "canonical_checks": canonical_checks,
        "convergence_checks": convergence_checks,
        "torsion_vanish_checks": torsion_vanish_checks,
        "max_para_excess": round(max_para_excess, 12),
        "max_dbl_excess": round(max_dbl_excess, 12),
        "deterministic": True,
        "timing_omitted": True,
        "no_sub_sqrt_ecdlp_claim": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
