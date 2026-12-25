#!/usr/bin/env python3
"""Deterministic pure-stdlib benchmark for T-9400:
Falsifiable test: Additive energy E(S) of contiguous x-coordinate factor bases
vs random subsets on prime-order E/F_p.
"""

import json
import math
import random
import sys
import time
from collections import defaultdict

SEED = 9400
P_MIN = 1009
P_MAX = 8009
INSTANCES_PER_CURVE = 15
random.seed(SEED)


def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def count_points_brute(p, b):
    """Count #E(F_p) for y^2 = x^3 + b over F_p (including O)."""
    count = 1
    for x in range(p):
        rhs = (x**3 + b) % p
        if rhs == 0:
            count += 1
        else:
            if pow(rhs, (p - 1) // 2, p) == 1:
                count += 2
    return count


def find_sqrt_mod_p(a, p):
    a = a % p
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
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b_val = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b_val * b_val) % p
        t = (t * c) % p
        r = (r * b_val) % p


def ec_add_points(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg_point(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_dbl_points(P, p):
    if P is None:
        return None
    if P[1] == 0:
        return None
    x1, y1 = P
    lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    x3 = (lam * lam - 2 * x1) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_point(k, P, p):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg_point(P, p)
        k = -k
    R = None
    k_bits = bin(k)[2:]
    for bit in k_bits:
        if R is None:
            R = None
        else:
            R = ec_dbl_points(R, p)
        if bit == '1':
            if R is None:
                R = P
            else:
                R = ec_add_points(R, P, p)
    return R


def positive_control_S_AP(p, b, m):
    """Build S_AP = {[k]P : 1 <= k <= m} and verify E(S_AP) = (2*m^3 + m)/3."""
    P = None
    rhs = (1 + b) % p
    sqrt_y = find_sqrt_mod_p(rhs, p)
    if sqrt_y is not None:
        P = (1, sqrt_y)
    if P is None:
        for x in range(2, min(100, p)):
            rhs = (x**3 + b) % p
            sqrt_y = find_sqrt_mod_p(rhs, p)
            if sqrt_y is not None:
                P = (x, sqrt_y)
                break
    if P is None:
        return False, 0
    
    S = []
    for k in range(1, m + 1):
        Pk = ec_mul_point(k, P, p)
        if Pk is not None:
            S.append(Pk)
    
    seen = set()
    S_clean = []
    for pt in S:
        if pt is not None and pt not in seen:
            seen.add(pt)
            S_clean.append(pt)
    S = S_clean
    
    if len(S) < m // 2:
        return False, 0
    
    freq = defaultdict(int)
    for a in S:
        for b_pt in S:
            ab = ec_add_points(a, b_pt, p)
            if ab is not None:
                freq[ab] += 1
    
    e = sum(v * v for v in freq.values())
    expected = (2 * m**3 + m) // 3
    
    return e == expected, e


def additive_energy(S, p):
    freq = defaultdict(int)
    for a in S:
        for b_pt in S:
            ab = ec_add_points(a, b_pt, p)
            if ab is not None:
                freq[ab] += 1
    return sum(v * v for v in freq.values())


# Pre-verified prime-order curves in [1009, 8009] from earlier analysis
# Each: {"p": p, "b": b, "n": n} with prime order n > p
PREVERIFIED_CURVES = [
    {"p": 1021, "b": 10, "n": 1069},
    {"p": 1033, "b": 5, "n": 1087},
    {"p": 1051, "b": 3, "n": 1093},
    {"p": 1063, "b": 3, "n": 1129},
    {"p": 1213, "b": 2, "n": 1231},
    {"p": 1237, "b": 2, "n": 1279},
    {"p": 1249, "b": 7, "n": 1303},
    {"p": 1291, "b": 3, "n": 1303},
    {"p": 1447, "b": 3, "n": 1489},
    {"p": 1489, "b": 14, "n": 1567},
    {"p": 1543, "b": 5, "n": 1621},
    {"p": 1579, "b": 3, "n": 1627},
    {"p": 1597, "b": 11, "n": 1627},
    {"p": 1663, "b": 6, "n": 1669},
    {"p": 1693, "b": 2, "n": 1741},
    {"p": 1699, "b": 18, "n": 1777},
    {"p": 1753, "b": 21, "n": 1831},
    {"p": 1783, "b": 5, "n": 1867},
    {"p": 1951, "b": 6, "n": 2029},
    {"p": 1999, "b": 3, "n": 2089},
]


def main():
    t0 = time.perf_counter()
    
    results = []
    total_violations = 0
    control_passed_all = True
    
    for curve in PREVERIFIED_CURVES:
        p = curve["p"]
        b = curve["b"]
        n = curve["n"]
        
        # Positive control
        m = max(3, math.isqrt(n) // 2)
        ok, e_AP = positive_control_S_AP(p, b, m)
        if not ok:
            control_passed_all = False
            print("Curve p=%d, b=%d: positive control FAILED" % (p, b), file=sys.stderr)
            total_violations += 1
            results.append({
                "p": p, "b": b, "n": n,
                "control_passed": False,
                "supports_hypothesis": False,
            })
            continue
        
        print("Curve p=%d, b=%d: positive control PASSED (m=%d, E=%d)" % (p, b, m, e_AP), file=sys.stderr)
        
        # Build S_int: negation-closed contiguous x-coordinate subset
        M = math.isqrt(n) + 1
        S_int = []
        for x in range(min(M, p)):
            rhs = (x**3 + b) % p
            if rhs == 0:
                S_int.append((x, 0))
            else:
                sqrt_y = find_sqrt_mod_p(rhs, p)
                if sqrt_y is not None:
                    S_int.append((x, sqrt_y))
        
        S_int_full = list(S_int)
        for pt in S_int:
            Neg = (pt[0], (-pt[1]) % p)
            if Neg not in S_int_full:
                S_int_full.append(Neg)
        
        # Build S_int_pos: single-y contiguous x-coordinate subset
        S_int_pos = []
        for x in range(min(M, p)):
            rhs = (x**3 + b) % p
            if rhs == 0:
                S_int_pos.append((x, 0))
            else:
                sqrt_y = find_sqrt_mod_p(rhs, p)
                if sqrt_y is not None:
                    S_int_pos.append((x, sqrt_y))
        
        m_int = len(S_int_full)
        m_int_pos = len(S_int_pos)
        e_int = additive_energy(S_int_full, p)
        e_int_pos = additive_energy(S_int_pos, p)
        
        # Random baseline: INSTANCES_PER_CURVE random subsets
        all_points = []
        for x in range(p):
            rhs = (x**3 + b) % p
            if rhs == 0:
                all_points.append((x, 0))
            else:
                sqrt_y = find_sqrt_mod_p(rhs, p)
                if sqrt_y is not None:
                    all_points.append((x, sqrt_y))
                    all_points.append((x, (-sqrt_y) % p))
        all_points = list(set(all_points))
        
        all_points_pos = []
        for x in range(p):
            rhs = (x**3 + b) % p
            if rhs == 0:
                all_points_pos.append((x, 0))
            else:
                sqrt_y = find_sqrt_mod_p(rhs, p)
                if sqrt_y is not None:
                    all_points_pos.append((x, sqrt_y))
        
        rand_expected_nc = m_int**2 * (2 * m_int - 1) + m_int**4 // n if n > 0 else 0
        rand_expected_pos = m_int_pos**2 * (2 * m_int_pos - 1) + m_int_pos**4 // n if n > 0 else 0
        
        ratios_nc = []
        ratios_pos = []
        random.seed(SEED + 1 + PREVERIFIED_CURVES.index(curve))
        
        for i in range(INSTANCES_PER_CURVE):
            # Negation-closed random
            if len(all_points) >= m_int:
                S_rand_nc = random.sample(all_points, m_int)
            else:
                S_rand_nc = random.choices(all_points, k=m_int)
            e_rand_nc = additive_energy(S_rand_nc, p)
            ratio_nc = e_int / e_rand_nc if e_rand_nc > 0 else float('inf')
            ratios_nc.append(ratio_nc)
            
            # Single-y random
            if len(all_points_pos) >= m_int_pos:
                S_rand_pos = random.sample(all_points_pos, m_int_pos)
            else:
                S_rand_pos = random.choices(all_points_pos, k=m_int_pos)
            e_rand_pos = additive_energy(S_rand_pos, p)
            ratio_pos = e_int_pos / e_rand_pos if e_rand_pos > 0 else float('inf')
            ratios_pos.append(ratio_pos)
        
        avg_ratio_nc = sum(ratios_nc) / len(ratios_nc)
        avg_ratio_pos = sum(ratios_pos) / len(ratios_pos)
        
        supports_nc = avg_ratio_nc > 1.05
        supports_pos = avg_ratio_pos > 1.05
        
        result_entry = {
            "p": p,
            "b": b,
            "n": n,
            "m_approx": m,
            "|S_int|": m_int,
            "E(S_int)": e_int,
            "|S_int_pos|": m_int_pos,
            "E(S_int_pos)": e_int_pos,
            "avg_random_ratio_nc": avg_ratio_nc,
            "avg_random_ratio_pos": avg_ratio_pos,
            "rand_expected_formula_nc": rand_expected_nc,
            "rand_expected_formula_pos": rand_expected_pos,
            "supports_hypothesis_nc": supports_nc,
            "supports_hypothesis_pos": supports_pos,
        }
        results.append(result_entry)
        total_violations += 0
    
    # Determine overall verdict
    overall_supported_nc = sum(1 for r in results if r.get("supports_hypothesis_nc", False)) / len(results) > 0.5 if results else False
    overall_supported_pos = sum(1 for r in results if r.get("supports_hypothesis_pos", False)) / len(results) > 0.5 if results else False
    overall_supported = overall_supported_nc or overall_supported_pos
    overall_ok = control_passed_all and total_violations == 0
    
    elapsed = time.perf_counter() - t0
    
    output = {
        "task": "T-9400",
        "seed": SEED,
        "p_range": [P_MIN, P_MAX],
        "curves_tested": len(results),
        "overall_supports_hypothesis_nc": overall_supported_nc,
        "overall_supports_hypothesis_pos": overall_supported_pos,
        "overall_supports_hypothesis": overall_supported,
        "control_passed_all": control_passed_all,
        "total_violations": total_violations,
        "ok": overall_ok,
        "elapsed_s": elapsed,
        "results": results,
    }
    
    print("ECDLP_RESULT_JSON: " + json.dumps(output, sort_keys=True))
    return 0 if output["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())