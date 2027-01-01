#!/usr/bin/env python3
"""Deterministic verifier for ECDLP.R1125.H1 (Semaev 2-decomposition conservation).

Checks, over an exhaustive grid of natural numbers, the two conclusions
  (1) 27*r^2 <= 4*W_tot^3
  (2) r <= W_tot^2
from the hypotheses
  F >= 1, r <= T_rel*F^2, F*T_rel <= W_rel, F^2 <= W_LA,
  W_rel + W_LA <= W_tot.
Also checks the exact cubic AM-GM identity
  4*(a+b)^3 - 27*a^2*b = (a-2b)^2*(4a+b)
and the Semaev f_3 relation on real points of synthetic short-Weierstrass
curves: for P3 = -(P1+P2), with e1=x1+x2+x3, e2=x1x2+x2x3+x3x1,
e3=x1x2x3, the quantity (a-e2)^2 - 4*e1*(e3+b) is 0 mod p.
"""
import json
import sys


def cubic_amgm(a, b):
    return 27 * a * a * b <= 4 * (a + b) ** 3


def amgm_identity(a, b):
    return 4 * (a + b) ** 3 - 27 * a * a * b == (a - 2 * b) ** 2 * (4 * a + b)


def hypotheses_hold(F, T_rel, W_rel, W_LA, W_tot, r):
    return (1 <= F and r <= T_rel * F * F and F * T_rel <= W_rel
            and F * F <= W_LA and W_rel + W_LA <= W_tot)


def check_inequalities(F, T_rel, W_rel, W_LA, W_tot, r):
    if not hypotheses_hold(F, T_rel, W_rel, W_LA, W_tot, r):
        return True  # vacuously true
    return (27 * r * r <= 4 * W_tot ** 3) and (r <= W_tot ** 2)


def inv(x, p):
    return pow(x, p - 2, p)


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def curve_points(p, a, b):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                pts.append((x, y))
                break
    return pts


def semaev_f3_mod(P1, P2, p, a, b):
    """Return ((a-e2)^2 - 4*e1*(e3+b)) mod p for P3=-(P1+P2)."""
    P3 = neg(add(P1, P2, p, a), p)
    x1, _ = P1
    x2, _ = P2
    x3, _ = P3
    e1 = x1 + x2 + x3
    e2 = x1 * x2 + x2 * x3 + x3 * x1
    e3 = x1 * x2 * x3
    return ((a - e2) ** 2 - 4 * e1 * (e3 + b)) % p


def main():
    violations = 0
    checked = 0
    # Exhaustive small grid, including zero and edge cases.
    for F in range(0, 13):
        for T_rel in range(0, 13):
            for r in range(0, 13):
                for W_rel in range(0, 13):
                    if not (F * T_rel <= W_rel):
                        continue
                    for W_LA in range(0, 13):
                        if not (F * F <= W_LA):
                            continue
                        for W_tot in range(W_rel + W_LA, 13):
                            if not hypotheses_hold(F, T_rel, W_rel, W_LA, W_tot, r):
                                continue
                            checked += 1
                            if not check_inequalities(F, T_rel, W_rel, W_LA, W_tot, r):
                                violations += 1
    # AM-GM identity and inequality over a wider grid.
    identity_violations = 0
    amgm_violations = 0
    for a in range(0, 80):
        for b in range(0, 80):
            if not amgm_identity(a, b):
                identity_violations += 1
            if not cubic_amgm(a, b):
                amgm_violations += 1
    # Semaev f_3 relation on real points of synthetic curves.
    f3_checked = 0
    f3_violations = 0
    for (p, a, b) in [(1009, -30, 13), (101, 1, 7),
                      (10007, -30, 13), (2003, 5, 11)]:
        pts = curve_points(p, a % p, b % p)
        for i in range(min(200, len(pts))):
            for j in range(i + 1, min(i + 50, len(pts))):
                f3_checked += 1
                if semaev_f3_mod(pts[i], pts[j], p, a % p, b % p) != 0:
                    f3_violations += 1
    result = {
        "ok": violations == 0 and identity_violations == 0
              and amgm_violations == 0 and f3_violations == 0,
        "inequality_grid_checked": checked,
        "inequality_violations": violations,
        "amgm_identity_checks": 80 * 80,
        "amgm_identity_violations": identity_violations,
        "amgm_inequality_violations": amgm_violations,
        "f3_triples_checked": f3_checked,
        "f3_violations": f3_violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
