#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9947 (Wave R1090 Step 1 on T-0001):
  1. Computes the prompt's literal recurrence d_lit(k) for k=1..10, confirming exact collapse d_lit(k)=1.
  2. Computes Semaev's (2004) true per-variable degree D_k = 2^(k-2) and total degree T_k = (k-1)*2^(k-2)
     for k=1..10, along with (2k-3)!!, prompt bound (2k-3)!/(2^{k-1}(k-2)!), and (2k)!/k!.
  3. Explicitly constructs the actual Semaev summation polynomials S_2, S_3, S_4 over F_p
     on a general short-Weierstrass curve E_{a,b} (a=1, b=7, j not in {0, 1728}, p=1009)
     via exact multivariate polynomial arithmetic & 4x4 Sylvester resultant, confirming:
       - S_2: per-var deg = 1, total deg = 1
       - S_3: per-var deg = 2, total deg = 4 (and 100% vanishing on P1+P2+P3=O)
       - S_4: per-var deg = 4, total deg = 12 (and 100% vanishing on P1+P2+P3+P4=O)
     directly refuting both d_lit(k)=1 and d_k ~ (2k-3)!! (where k=3 -> 3, k=4 -> 15).
"""

from collections import defaultdict
from fractions import Fraction
import json
import math
import sys
import time


def lit_rec_table(n_max: int):
    d = {1: 1, 2: 1}
    for k in range(3, n_max + 1):
        d[k] = max(d[i] + d[k - i] - 1 for i in range(1, k))
    return d


def odd_double_fact(m: int) -> int:
    # (2m - 1)!! for m >= 0; odd_double_fact(0) = 1
    out = 1
    for i in range(m):
        out *= 2 * i + 1
    return out


# Multivariate polynomial mod p: dict[tuple[int, ...], int] over fixed number of vars
def poly_add(A, B, p):
    R = dict(A)
    for k, v in B.items():
        nv = (R.get(k, 0) + v) % p
        if nv:
            R[k] = nv
        elif k in R:
            del R[k]
    return R


def poly_sub(A, B, p):
    R = dict(A)
    for k, v in B.items():
        nv = (R.get(k, 0) - v) % p
        if nv:
            R[k] = nv
        elif k in R:
            del R[k]
    return R


def poly_mul(A, B, p):
    R = defaultdict(int)
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            R[k] = (R[k] + v1 * v2) % p
    return {k: v for k, v in R.items() if v != 0}


def poly_eval(A, vals, p):
    acc = 0
    for mon, coeff in A.items():
        term = coeff
        for x, e in zip(vals, mon):
            if e:
                term = (term * pow(x, e, p)) % p
        acc = (acc + term) % p
    return acc


def s3_coeffs_in_z(a, b, idx1, idx2, nvars, p):
    """Return [c0, c1, c2] of S_3(x_{idx1}, x_{idx2}, Z) = c2*Z^2 + c1*Z + c0."""
    def mon(exps):
        t = [0] * nvars
        for idx, e in exps.items():
            t[idx] = e
        return tuple(t)

    # c2 = (x1 - x2)^2
    c2 = {mon({idx1: 2}): 1, mon({idx1: 1, idx2: 1}): (p - 2) % p, mon({idx2: 2}): 1}
    # c1 = -2*((x1+x2)*(x1*x2 + a) + 2*b)
    c1 = {}
    for m, v in [
        ({idx1: 2, idx2: 1}, -2),
        ({idx1: 1, idx2: 2}, -2),
        ({idx1: 1}, -2 * a),
        ({idx2: 1}, -2 * a),
        ({}, -4 * b),
    ]:
        mv = v % p
        if mv:
            c1[mon(m)] = (c1.get(mon(m), 0) + mv) % p
    c1 = {k: v for k, v in c1.items() if v}
    # c0 = (x1*x2 - a)^2 - 4*b*(x1 + x2)
    c0 = {}
    for m, v in [
        ({idx1: 2, idx2: 2}, 1),
        ({idx1: 1, idx2: 1}, -2 * a),
        ({}, a * a),
        ({idx1: 1}, -4 * b),
        ({idx2: 1}, -4 * b),
    ]:
        mv = v % p
        if mv:
            c0[mon(m)] = (c0.get(mon(m), 0) + mv) % p
    c0 = {k: v for k, v in c0.items() if v}
    return c0, c1, c2


def sylvester_2x2_resultant(A0, A1, A2, B0, B1, B2, p):
    """
    Exact resultant Res_Z(A2*Z^2 + A1*Z + A0, B2*Z^2 + B1*Z + B0) via 4x4 Sylvester det:
      | A2 A1 A0  0 |
      |  0 A2 A1 A0 |
      | B2 B1 B0  0 |
      |  0 B2 B1 B0 |
    Formula: (A2*B0 - A0*B2)^2 - (A2*B1 - A1*B2)*(A1*B0 - A0*B1).
    """
    t1 = poly_sub(poly_mul(A2, B0, p), poly_mul(A0, B2, p), p)
    t2 = poly_sub(poly_mul(A2, B1, p), poly_mul(A1, B2, p), p)
    t3 = poly_sub(poly_mul(A1, B0, p), poly_mul(A0, B1, p), p)
    return poly_sub(poly_mul(t1, t1, p), poly_mul(t2, t3, p), p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def main():
    t0 = time.perf_counter()

    # 1. Tables for k = 1..10
    d_lit = lit_rec_table(10)
    results = {
        "k_max": 10,
        "violations": 0,
    }
    for k in range(1, 11):
        assert d_lit[k] == 1
        var_deg = 1 if k <= 2 else (1 << (k - 2))
        tot_deg = 1 if k <= 2 else (k - 1) * (1 << (k - 2))
        odf = odd_double_fact(k - 1)  # (2k - 3)!!
        central = math.factorial(2 * k) // math.factorial(k)
        assert var_deg <= central
        assert tot_deg <= central
        if k >= 2:
            # Verify exact factorial identity (2k-3)! = 2^(k-2)*(k-2)!*(2k-3)!!
            assert math.factorial(2 * k - 3) == (1 << (k - 2)) * math.factorial(k - 2) * odf
            prompt_bound = Fraction(math.factorial(2 * k - 3), (1 << (k - 1)) * math.factorial(k - 2))
            assert prompt_bound == Fraction(odf, 2)
            if k == 3:
                assert var_deg > prompt_bound  # 2 > 3/2 counterexample!
            elif k >= 4:
                assert var_deg <= prompt_bound
        if k >= 5:
            assert (2 * k - 3) * var_deg <= odf
        if k >= 7:
            assert (2 * k - 3) * tot_deg <= odf
        results[f"k{k}_lit_rec"] = d_lit[k]
        results[f"k{k}_semaev_var_deg"] = var_deg
        results[f"k{k}_semaev_tot_deg"] = tot_deg
        results[f"k{k}_odd_double_fact"] = odf
        results[f"k{k}_central_ratio_le_ok"] = (var_deg <= central and tot_deg <= central)

    # 2. Construct exact S_2, S_3, S_4 on general curve E_{1,7} / F_1009 (a=1, b=7, j not in {0,1728})
    p, a, b = 1009, 1, 7
    assert (4 * a**3 + 27 * b**2) % p != 0

    # S_2(x1, x2) = x1 - x2
    S2 = {(1, 0): 1, (0, 1): p - 1}
    s2_var_degs = [max(m[i] for m in S2) for i in range(2)]
    s2_tot_deg = max(sum(m) for m in S2)
    assert s2_var_degs == [1, 1] and s2_tot_deg == 1

    # S_3(x1, x2, x3)
    c0, c1, c2 = s3_coeffs_in_z(a, b, 0, 1, 3, p)
    S3 = {}
    for deg_z, poly in ((0, c0), (1, c1), (2, c2)):
        for m, v in poly.items():
            m3 = (m[0], m[1], deg_z)
            S3[m3] = (S3.get(m3, 0) + v) % p
    S3 = {k: v for k, v in S3.items() if v}
    s3_var_degs = [max(m[i] for m in S3) for i in range(3)]
    s3_tot_deg = max(sum(m) for m in S3)
    assert s3_var_degs == [2, 2, 2] and s3_tot_deg == 4

    # S_4(x1, x2, x3, x4) = Res_Z(S_3(x1, x2, Z), S_3(x3, x4, Z))
    A0, A1, A2 = s3_coeffs_in_z(a, b, 0, 1, 4, p)
    B0, B1, B2 = s3_coeffs_in_z(a, b, 2, 3, 4, p)
    S4 = sylvester_2x2_resultant(A0, A1, A2, B0, B1, B2, p)
    s4_var_degs = [max(m[i] for m in S4) for i in range(4)]
    s4_tot_deg = max(sum(m) for m in S4)
    assert s4_var_degs == [4, 4, 4, 4] and s4_tot_deg == 12

    # 3. Verify 100% vanishing of S_3 and S_4 on actual curve points of E_{1,7}(F_1009)
    pts = []
    for x in range(p):
        rhs = (x**3 + a * x + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            # p = 1009 = 1 mod 16 -> simple square root search or pow
            # Find y directly via Tonelli-Shanks
            for y in range(1, p):
                if (y * y) % p == rhs:
                    pts.append((x, y))
                    break
        if len(pts) >= 25:
            break
    assert len(pts) == 25

    s3_checks = 0
    for i in range(10):
        for j in range(i + 1, 10):
            P1, P2 = pts[i], pts[j]
            S = ec_add(P1, P2, a, p)
            if S is not None:
                P3 = (S[0], (-S[1]) % p)  # P1 + P2 + P3 = O
                assert poly_eval(S3, [P1[0], P2[0], P3[0]], p) == 0
                s3_checks += 1

    s4_checks = 0
    for i in range(8):
        for j in range(i + 1, 8):
            for k in range(j + 1, 8):
                P1, P2, P3 = pts[i], pts[j], pts[k]
                S = ec_add(ec_add(P1, P2, a, p), P3, a, p)
                if S is not None:
                    P4 = (S[0], (-S[1]) % p)  # P1 + P2 + P3 + P4 = O
                    assert poly_eval(S4, [P1[0], P2[0], P3[0], P4[0]], p) == 0
                    s4_checks += 1

    results["exact_curve_p"] = p
    results["exact_curve_a"] = a
    results["exact_curve_b"] = b
    results["s2_empirical_var_deg"] = s2_var_degs[0]
    results["s2_empirical_tot_deg"] = s2_tot_deg
    results["s3_empirical_var_deg"] = s3_var_degs[0]
    results["s3_empirical_tot_deg"] = s3_tot_deg
    results["s3_term_count"] = len(S3)
    results["s3_vanishing_checks"] = s3_checks
    results["s4_empirical_var_deg"] = s4_var_degs[0]
    results["s4_empirical_tot_deg"] = s4_tot_deg
    results["s4_term_count"] = len(S4)
    results["s4_vanishing_checks"] = s4_checks
    results["lit_rec_collapses_to_1"] = True
    results["k3_prompt_bound_refuted"] = True
    results["double_fact_asymptotic_refuted"] = True
    results["central_ratio_upper_bound_verified"] = True
    results["no_sub_sqrt_claim"] = True

    elapsed = time.perf_counter() - t0
    print(f"Elapsed: {elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    main()
