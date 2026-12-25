#!/usr/bin/env python3
"""Pure-stdlib verification of the Poisson 2-split coverage heuristic (T-9268).

Curve:  E : y^2 = x^3 + 7 over F_p,  p = 65537  (a = 0, b = 7).
Factor base:  F_256 = {(x, y) in E(F_p) : 0 <= x < 256}.

Method:
  1. Count |E(F_p)| exactly (Legendre symbol per x, plus point at infinity).
  2. Enumerate F_256.
  3. Hash all unordered sums P1 + P2 with x1 != x2 (point at infinity skipped).
  4. Test 1,000 deterministic targets Q in E(F_p) for 2-split membership.
  5. Verify Semaev f_3(x1, x2, x_Q) == 0 (mod p) on every hit.
  6. Compare empirical hit fraction vs 1 - exp(-|F_256|^2 / (2 |E|)).

Verdict: SUPPORTED if |empirical - prediction| <= 15% relative, else REFUTED.
"""

import json
import math

p = 65537
a = 0
b = 7
B = 256
NUM_TARGETS = 1000
REL_TOL = 0.15


def mod_inv(x):
    return pow(x % p, p - 2, p)


def legendre(x):
    x %= p
    if x == 0:
        return 0
    r = pow(x, (p - 1) // 2, p)
    return -1 if r == p - 1 else 1


def sqrt_mod(x):
    """Tonelli-Shanks; p - 1 = 65536 = 2^16, so Q = 1, S = 16."""
    x %= p
    if x == 0:
        return 0
    if legendre(x) != 1:
        return None
    Q, S = 1, 16
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    M, c, t, R = S, z, x, x
    while True:
        if t == 1:
            return R
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        bvar = c
        for _ in range(M - i - 1):
            bvar = (bvar * bvar) % p
        R = (R * bvar) % p
        t = (t * bvar * bvar) % p
        c = (bvar * bvar) % p
        M = i


def point_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None  # P2 = -P1 -> point at infinity
        lam = ((3 * x1 * x1 + a) % p) * mod_inv(2 * y1) % p  # doubling
    else:
        lam = ((y2 - y1) % p) * mod_inv(x2 - x1) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def semaev_f3(x1, x2, x3):
    """Semaev summation polynomial f_3 for y^2 = x^3 + a x + b.

    Derived from collinearity: P1+P2+P3 = O iff (x1,y1),(x2,y2),(x3,y3)
    lie on a line y = mx + c, whose intersections with the cubic give
    e1 = x1+x2+x3 = m^2, e2 = x1x2+x1x3+x2x3 = a - 2mc,
    e3 = x1x2x3 = c^2 - b. Eliminating m, c:
        f_3 = (a - e2)^2 - 4 e1 (e3 + b) = 0.
    """
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
    e3 = (x1 * x2 * x3) % p
    return ((a - e2) * (a - e2) - 4 * e1 * (e3 + b)) % p


def main():
    # 1. Exact group order and all affine points (sorted by x, then y).
    points = []
    for x in range(p):
        rhs = (x * x * x + b) % p
        s = legendre(rhs)
        if s == 1:
            y = sqrt_mod(rhs)
            points.append((x, y))
            points.append((x, (-y) % p))
        elif s == 0:
            points.append((x, 0))
    points.sort()
    order = len(points) + 1  # include the point at infinity

    # 2. Factor base F_256.
    factor_base = [P for P in points if 0 <= P[0] < B]
    f_size = len(factor_base)

    # 3. Hash all unordered pair sums with x1 != x2.
    sums = {}
    pair_count = 0
    n = f_size
    for i in range(n):
        x1, y1 = factor_base[i]
        for j in range(i + 1, n):
            x2, y2 = factor_base[j]
            if x1 == x2:
                continue
            pair_count += 1
            s = point_add((x1, y1), (x2, y2))
            if s is None:
                continue
            if s not in sums:
                sums[s] = ((x1, y1), (x2, y2))

    # 4. 1,000 deterministic targets (stride sample over sorted points).
    stride = max(1, len(points) // NUM_TARGETS)
    targets = points[::stride][:NUM_TARGETS]

    # 5. Membership test + f_3 verification on every hit.
    hits = 0
    f3_all_ok = True
    hit_details = []
    for Q in targets:
        if Q in sums:
            hits += 1
            (x1, y1), (x2, y2) = sums[Q]
            xQ = Q[0]
            f3_val = semaev_f3(x1, x2, xQ) % p
            if f3_val != 0:
                f3_all_ok = False
            hit_details.append({"Q": [xQ, Q[1]], "P1": [x1, y1], "P2": [x2, y2], "f3": f3_val})

    # 6. Empirical vs Poisson prediction.
    empirical = hits / NUM_TARGETS
    prediction = 1.0 - math.exp(-(f_size * f_size) / (2.0 * order))
    abs_diff = abs(empirical - prediction)
    rel_diff = abs_diff / prediction if prediction > 0 else float("inf")
    within_tol = rel_diff <= REL_TOL
    verdict = "SUPPORTED" if within_tol else "REFUTED"

    result = {
        "ok": True,
        "task": "T-9268",
        "curve": "y^2 = x^3 + 7",
        "p": p,
        "order": order,
        "factor_base_size": f_size,
        "pair_count": pair_count,
        "unique_sums": len(sums),
        "num_targets": NUM_TARGETS,
        "num_hits": hits,
        "empirical_coverage": empirical,
        "poisson_prediction": prediction,
        "abs_difference": abs_diff,
        "rel_difference": rel_diff,
        "within_15_percent": within_tol,
        "f3_verified_on_all_hits": f3_all_ok,
        "verdict": verdict,
    }
    print(json.dumps(result))
    print("ECDLP_RESULT_JSON: %s" % json.dumps(result))


if __name__ == "__main__":
    main()
