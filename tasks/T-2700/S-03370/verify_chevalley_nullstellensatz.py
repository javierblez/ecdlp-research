#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Chevalley-Warning (1935) & Alon Combinatorial Nullstellensatz (1999)."""
import itertools
import json
import time


def verify_pow_sums():
    checked = 0
    for p in (2, 3, 5, 7, 11, 13):
        for k in range(p - 1):
            s = sum(pow(x, k, p) for x in range(p)) % p
            assert s == 0, f"p={p}, k={k}, s={s}"
            checked += 1
        s_top = sum(pow(x, p - 1, p) for x in range(p)) % p
        assert s_top == (p - 1) % p
    return checked


def verify_chevalley_warning():
    cases = 0
    # 1. Quadratic form a*x^2 + b*y^2 + c*z^2 = 0 over F_p (deg 2 < 3 vars) -> p | |V|, nontrivial root
    for p in (3, 5, 7, 11):
        for coeffs in ((1, 1, 1), (1, 2, 3), (2, 1, p - 1)):
            a, b, c = coeffs
            roots = [
                (x, y, z)
                for x, y, z in itertools.product(range(p), repeat=3)
                if (a * x * x + b * y * y + c * z * z) % p == 0
            ]
            assert len(roots) % p == 0, f"Chevalley-Warning failed for p={p}, {coeffs}: |V|={len(roots)}"
            assert len(roots) >= p and any(r != (0, 0, 0) for r in roots)
            cases += 1
    # 2. System of two polynomials over F_5 in 4 vars: deg 2 + deg 1 = 3 < 4
    p = 5
    roots2 = [
        v
        for v in itertools.product(range(p), repeat=4)
        if (v[0] * v[0] + 2 * v[1] * v[2] + 3 * v[3] * v[3]) % p == 0
        and (v[0] + 2 * v[1] + 4 * v[2] + v[3]) % p == 0
    ]
    assert len(roots2) % p == 0 and len(roots2) >= p
    cases += 1
    return cases


def verify_alon_nullstellensatz():
    # Classic Alon (1999) / Cauchy-Davenport & non-vanishing polynomial grid tests over F_p
    p = 11
    # f(x, y, z) = 3 x^2 y z + 5 x^2 y + 7 y z + 1, deg = 4, t = (2, 1, 1), coeff(2,1,1) = 3 != 0
    # Grids S0 (size 3 > 2), S1 (size 2 > 1), S2 (size 2 > 1)
    S0, S1, S2 = [0, 4, 9], [2, 8], [3, 7]
    nonzeros = [
        (x, y, z)
        for x in S0
        for y in S1
        for z in S2
        if (3 * x * x * y * z + 5 * x * x * y + 7 * y * z + 1) % p != 0
    ]
    assert len(nonzeros) >= 1
    # Second test: multivariate Vandermonde-style polynomial over F_7
    # f(x, y) = (x - y)(x + 2y) = x^2 + xy - 2y^2, t=(1,1), coeff=1 != 0, |S0|=2, |S1|=2
    p2 = 7
    tests = 1
    for A in itertools.combinations(range(p2), 2):
        for B in itertools.combinations(range(p2), 2):
            assert any((x * x + x * y - 2 * y * y) % p2 != 0 for x in A for y in B)
            tests += 1
    return tests


def main():
    t0 = time.perf_counter()
    pow_sums = verify_pow_sums()
    cw_cases = verify_chevalley_warning()
    alon_cases = verify_alon_nullstellensatz()
    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "all_checks_passed": True,
        "pow_sum_checks": pow_sums,
        "chevalley_warning_cases": cw_cases,
        "alon_nullstellensatz_cases": alon_cases,
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
