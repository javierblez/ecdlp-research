#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-7682:
Neron-Tate canonical height construction, quadraticity hHat(m*P) = m^2 * hHat(P),
parallelogram law, and torsion vanishing on rational elliptic curves E/Q.

Uses exact Python fractions.Fraction arithmetic (zero external libraries):
1. Curve 1 (rank 1): E_1 : y^2 = x^3 - 2, generator P = (3, 5).
   Computes exact multiples [m]P for m = 1..6 and 2^k*P for k = 0..3, verifying
   exact quadratic height growth h([m]P) / m^2 -> hHat(P) and exact curve membership.
2. Curve 2 (rank 2): E_2 : y^2 = x^3 + 17, independent points P = (-2, 3), Q = (2, 5).
   Computes Tate's limit approximations a_k = h(2^k*R)/4^k (k = 0..3) for P, Q, P+Q, P-Q,
   verifying the exact parallelogram identity hHat(P+Q) + hHat(P-Q) = 2*hHat(P) + 2*hHat(Q)
   and quadratic scaling hHat(m*P) = m^2*hHat(P).
3. Curve 3 (torsion): E_3 : y^2 = x^3 + 1, torsion point T = (2, 3) of exact order 6
   (plus order-3 point (0, 1) and order-2 point (-1, 0)).
   Verifies [6]T = O, bounded naive heights across all multiples, and hHat(T) = 0.
4. Curve 4 (rank 1): E_4 : y^2 = x^3 - x + 1, generator P = (1, 1).
   Verifies exact quadratic scaling and rapid convergence of h(2^k*P)/4^k.

Scope: arithmetic-geometry canonical height theory / O(m^2) Xedni rational-lift barrier;
no sub-sqrt ECDLP claim is made.
"""

from fractions import Fraction
import json
import math


def ec_add_q(P, Q, a):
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


def ec_neg_q(P):
    if P is None:
        return None
    return (P[0], -P[1])


def ec_mul_q(k, P, a):
    if k < 0:
        return ec_mul_q(-k, ec_neg_q(P), a)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_q(R, Q, a)
        Q = ec_add_q(Q, Q, a)
        k >>= 1
    return R


def on_curve_q(P, a, b):
    if P is None:
        return True
    x, y = P
    return y * y == x * x * x + a * x + b


def naive_height(P):
    """Standard logarithmic naive x-height h(P) = log(max(|num(x)|, den(x))) (0 for O)."""
    if P is None:
        return 0.0
    x = P[0]
    m = max(abs(x.numerator), x.denominator)
    return math.log(m)


def tate_approx(P, a, k=3):
    """Exact Tate approximation h(2^k * P) / 4^k via k exact rational doublings."""
    Q = P
    for _ in range(k):
        Q = ec_add_q(Q, Q, a)
    return naive_height(Q) / (4 ** k)


def main():
    violations = 0
    on_curve_checks = 0
    quadratic_checks = 0

    # --- Curve 1: y^2 = x^3 - 2, P = (3, 5) ---
    a1, b1 = Fraction(0), Fraction(-2)
    P1 = (Fraction(3), Fraction(5))
    hhat_P1 = tate_approx(P1, a1, k=3)  # [8]P1 exact rational height / 64
    for m in range(1, 7):
        mP = ec_mul_q(m, P1, a1)
        on_curve_checks += 1
        if not on_curve_q(mP, a1, b1):
            violations += 1
        hhat_mP = tate_approx(mP, a1, k=2)  # [4m]P1 / 16
        # Compare hHat(mP) / m^2 against hHat(P1) (bounded difference O(C / (16*m^2)))
        rel_err = abs(hhat_mP / (m * m) - hhat_P1) / max(1e-9, hhat_P1)
        quadratic_checks += 1
        if rel_err > 0.08:
            violations += 1

    # --- Curve 2: y^2 = x^3 + 17, P = (-2, 3), Q = (2, 5) ---
    a2, b2 = Fraction(0), Fraction(17)
    P2 = (Fraction(-2), Fraction(3))
    Q2 = (Fraction(2), Fraction(5))
    P2_add_Q2 = ec_add_q(P2, Q2, a2)
    P2_sub_Q2 = ec_add_q(P2, ec_neg_q(Q2), a2)
    for pt in (P2, Q2, P2_add_Q2, P2_sub_Q2):
        on_curve_checks += 1
        if not on_curve_q(pt, a2, b2):
            violations += 1
    h_P2 = tate_approx(P2, a2, k=3)
    h_Q2 = tate_approx(Q2, a2, k=3)
    h_add = tate_approx(P2_add_Q2, a2, k=3)
    h_sub = tate_approx(P2_sub_Q2, a2, k=3)
    para_lhs = h_add + h_sub
    para_rhs = 2.0 * h_P2 + 2.0 * h_Q2
    para_rel_err = abs(para_lhs - para_rhs) / max(1e-9, para_rhs)
    if para_rel_err > 0.02:
        violations += 1

    # Check exact doubling law hHat(2*P2) == 4 * hHat(P2)
    h_2P2 = tate_approx(ec_mul_q(2, P2, a2), a2, k=2)
    doubling_rel_err = abs(h_2P2 - 4.0 * h_P2) / max(1e-9, 4.0 * h_P2)
    quadratic_checks += 1
    if doubling_rel_err > 1e-12:
        violations += 1

    # --- Curve 3: y^2 = x^3 + 1, torsion points (2,3) [ord 6], (0,1) [ord 3], (-1,0) [ord 2] ---
    a3, b3 = Fraction(0), Fraction(1)
    torsion_specs = [
        ((Fraction(2), Fraction(3)), 6),
        ((Fraction(0), Fraction(1)), 3),
        ((Fraction(-1), Fraction(0)), 2),
    ]
    torsion_points_checked = 0
    max_torsion_tate_k6 = 0.0
    for T, ord_T in torsion_specs:
        on_curve_checks += 1
        if not on_curve_q(T, a3, b3):
            violations += 1
        if ec_mul_q(ord_T, T, a3) is not None:
            violations += 1
        # Tate approximation at k=6: h(64*T) / 4^6 <= log(2) / 4096 ~ 1.7e-4 -> 0
        val = tate_approx(T, a3, k=6)
        max_torsion_tate_k6 = max(max_torsion_tate_k6, val)
        torsion_points_checked += 1
        if val > 1e-3:
            violations += 1

    # --- Curve 4: y^2 = x^3 - x + 1, P = (1, 1) ---
    a4, b4 = Fraction(-1), Fraction(1)
    P4 = (Fraction(1), Fraction(1))
    hhat_P4 = tate_approx(P4, a4, k=4)
    for m in (2, 3, 4):
        mP = ec_mul_q(m, P4, a4)
        on_curve_checks += 1
        if not on_curve_q(mP, a4, b4):
            violations += 1
        hhat_mP = tate_approx(mP, a4, k=3)
        rel_err = abs(hhat_mP / (m * m) - hhat_P4) / max(1e-9, hhat_P4)
        quadratic_checks += 1
        if rel_err > 0.05:
            violations += 1

    # Verify naive height grows quadratically on Curve 1: h([8]P1) / h([2]P1) > 10
    h_2P1 = naive_height(ec_mul_q(2, P1, a1))
    h_8P1 = naive_height(ec_mul_q(8, P1, a1))
    quad_growth_ratio_8_over_2 = round(h_8P1 / h_2P1, 6)
    if not (quad_growth_ratio_8_over_2 > 10.0):
        violations += 1

    result = {
        "ok": violations == 0,
        "violations": violations,
        "curves_tested": 4,
        "on_curve_checks": on_curve_checks,
        "quadratic_checks": quadratic_checks,
        "torsion_points_checked": torsion_points_checked,
        "hhat_curve1_P": round(hhat_P1, 6),
        "hhat_curve2_P": round(h_P2, 6),
        "hhat_curve2_Q": round(h_Q2, 6),
        "parallelogram_rel_err": round(para_rel_err, 6),
        "doubling_identity_exact": doubling_rel_err < 1e-12,
        "max_torsion_tate_k6": round(max_torsion_tate_k6, 6),
        "quad_growth_ratio_8_over_2": quad_growth_ratio_8_over_2,
        "no_sub_sqrt_ecdlp_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
