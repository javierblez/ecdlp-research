#!/usr/bin/env python3
"""Pure-stdlib verifier for Silverman sum-difference Vieta and height bounds."""
from fractions import Fraction
import json
import math


def ec_neg(P):
    return None if P is None else (P[0], -P[1])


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
        m = (3 * x1 * x1 + a) / (2 * y1)
    else:
        m = (y2 - y1) / (x2 - x1)
    x3 = m * m - x1 - x2
    y3 = m * (x1 - x3) - y1
    return (x3, y3)


def ec_mul(k, P, a):
    R = None
    base = P
    while k > 0:
        if k & 1:
            R = ec_add(R, base, a)
        k >>= 1
        if k:
            base = ec_add(base, base, a)
    return R


def on_curve(P, a, b):
    if P is None:
        return True
    x, y = P
    return y * y == x * x * x + a * x + b


def W0(X1, Z1, X2, Z2):
    return (X1 * Z2 - X2 * Z1) ** 2


def W1(a, b, X1, Z1, X2, Z2):
    return 2 * (
        (X1 * Z2 + X2 * Z1) * (X1 * X2 + a * Z1 * Z2)
        + 2 * b * Z1 * Z1 * Z2 * Z2
    )


def W2(a, b, X1, Z1, X2, Z2):
    return (X1 * X2 - a * Z1 * Z2) ** 2 - 4 * b * Z1 * Z2 * (
        X1 * Z2 + X2 * Z1
    )


def height_int(p, q):
    return max(abs(p), abs(q))


def check_pair(a, b, P, Q):
    viol = 0
    counts = {
        "vieta_identity_checks": 0,
        "gauss_primitive_checks": 0,
        "proportional_bound_checks": 0,
        "height_bound_checks": 0,
        "log_bound_checks": 0,
    }
    if P is None or Q is None or P[0] == Q[0]:
        return viol, counts
    x1, y1 = P
    x2, y2 = Q
    X1, Z1 = x1.numerator, x1.denominator
    X2, Z2 = x2.numerator, x2.denominator
    x3 = ((y2 - y1) / (x2 - x1)) ** 2 - x1 - x2
    x4 = ((-y2 - y1) / (x2 - x1)) ** 2 - x1 - x2
    w0 = W0(X1, Z1, X2, Z2)
    w1 = W1(a, b, X1, Z1, X2, Z2)
    w2 = W2(a, b, X1, Z1, X2, Z2)
    counts["vieta_identity_checks"] += 2
    if w0 == 0:
        viol += 1
    else:
        if x3 + x4 != Fraction(w1, w0):
            viol += 1
        if x3 * x4 != Fraction(w2, w0):
            viol += 1

    r3, s3 = x3.numerator, x3.denominator
    r4, s4 = x4.numerator, x4.denominator
    if math.gcd(abs(r3), s3) != 1 or math.gcd(abs(r4), s4) != 1:
        viol += 1
    u0 = s3 * s4
    u1 = r3 * s4 + r4 * s3
    u2 = r3 * r4
    tg = math.gcd(math.gcd(abs(u0), abs(u1)), abs(u2))
    counts["gauss_primitive_checks"] += 1
    if tg != 1:
        viol += 1
    counts["proportional_bound_checks"] += 3
    if abs(u0) > abs(w0):
        viol += 1
    if abs(u1) > abs(w1):
        viol += 1
    if abs(u2) > abs(w2):
        viol += 1

    L = 1 + abs(a) + abs(b)
    C = 40 * L * L
    H1 = height_int(X1, Z1)
    H2 = height_int(X2, Z2)
    Hr3 = height_int(r3, s3)
    Hr4 = height_int(r4, s4)
    counts["height_bound_checks"] += 1
    if Hr3 * Hr4 > C * H1 * H1 * H2 * H2:
        viol += 1
    counts["log_bound_checks"] += 1
    lhs = math.log(Hr3) + math.log(Hr4)
    rhs = 2 * math.log(H1) + 2 * math.log(H2) + math.log(C)
    if lhs > rhs + 1e-10:
        viol += 1
    return viol, counts


def main():
    # Four explicit elliptic curves over Q with rational points.
    curves = [
        (0, 1, (Fraction(2), Fraction(3))),      # y^2 = x^3 + 1
        (0, -2, (Fraction(3), Fraction(5))),     # y^2 = x^3 - 2
        (2, 1, (Fraction(0), Fraction(1))),      # y^2 = x^3 + 2x + 1
        (-1, 1, (Fraction(0), Fraction(1))),     # y^2 = x^3 - x + 1
    ]
    totals = {
        "vieta_identity_checks": 0,
        "gauss_primitive_checks": 0,
        "proportional_bound_checks": 0,
        "height_bound_checks": 0,
        "log_bound_checks": 0,
    }
    violations = 0
    curves_checked = 0
    points_checked = 0
    pairs_checked = 0
    for a, b, G in curves:
        if not on_curve(G, a, b):
            violations += 1
            continue
        curves_checked += 1
        pts = []
        for k in range(1, 7):
            Pk = ec_mul(k, G, a)
            if Pk is None:
                continue
            if on_curve(Pk, a, b):
                pts.append(Pk)
                points_checked += 1
            else:
                violations += 1
        for i in range(len(pts)):
            for j in range(len(pts)):
                if i == j:
                    continue
                viol, cnt = check_pair(a, b, pts[i], pts[j])
                pairs_checked += 1
                violations += viol
                for key in totals:
                    totals[key] += cnt[key]
    out = {
        "ok": violations == 0 and curves_checked >= 4 and pairs_checked > 0,
        "violations": violations,
        "curves_checked": curves_checked,
        "points_checked": points_checked,
        "pairs_checked": pairs_checked,
        "vieta_identity_checks": totals["vieta_identity_checks"],
        "gauss_primitive_checks": totals["gauss_primitive_checks"],
        "proportional_bound_checks": totals["proportional_bound_checks"],
        "height_bound_checks": totals["height_bound_checks"],
        "log_bound_checks": totals["log_bound_checks"],
        "no_sub_sqrt_ecdlp_claim": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
