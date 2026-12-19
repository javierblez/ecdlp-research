#!/usr/bin/env python3
"""T-2259 fresh deterministic stdlib verifier (reads only rows_t2259.json).

Recomputes from scratch the full divisor scan for all 257 primes p in
[201,2000] over every divisor A>=2 of p-1 (3,011 cells):
  R_A(p) = #{u in F_p : u^A = 1 and (u+1)^A = (-1)^A}.
Because A | p-1, X^A-1 splits into A distinct linear factors over F_p, so
R_A(p) = deg gcd(X^A-1, (X+1)^A - (-1)^A) over F_p (root-GCD criterion).
A is a split exception order iff R_A(p) > 2*[3|A]. Checks every shipped cell,
S(p), minimal/ratio table, envelopes, ratio gaps and equality classification,
then prints a compact JSON (<6 KB) and writes results_t2259.json.
No peer code executed; uniform independent-unit fold idealisation only.
"""
import json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))


def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


def distinct_prime_factors(n):
    out = []; d = 2; t = n
    while d * d <= t:
        if t % d == 0:
            out.append(d)
            while t % d == 0: t //= d
        d += 1 if d == 2 else 2
    if t > 1: out.append(t)
    return out


def divisors_ge2(n):
    ds = [1]
    for q in distinct_prime_factors(n):
        e = 0; t = n
        while t % q == 0: t //= q; e += 1
        ds = [d * (q ** k) for d in ds for k in range(e + 1)]
    return sorted(d for d in ds if d >= 2)


def R_rootgcd(p, A):
    sign = 1 if A % 2 == 0 else p - 1
    cnt = 0
    for u in range(1, p):
        if pow(u, A, p) == 1 and pow(u + 1, A, p) == sign:
            cnt += 1
    return cnt


def threshold(A):
    return 2 if A % 3 == 0 else 0


def main():
    rows = json.load(open(os.path.join(HERE, "rows_t2259.json"), encoding="ascii"))
    assert rows["task"] == "T-2259" and rows["dataonly"] is True

    primes = [p for p in range(201, 2001) if is_prime(p)]
    p1 = [p for p in primes if p % 4 == 1]
    p3 = [p for p in primes if p % 4 == 3]
    assert len(primes) == 257 and len(p1) == 126 and len(p3) == 131

    # Fresh full divisor scan by the root-GCD criterion.
    fresh_cells = []; fresh_S = {}; fresh_min = []; R_by = {}
    total_cells = 0; total_orders = 0; a2_clean = 0
    for p in primes:
        sp = []
        for A in divisors_ge2(p - 1):
            r = R_rootgcd(p, A); exc = r > threshold(A)
            R_by[(p, A)] = r
            fresh_cells.append([p, A, r, 1 if exc else 0])
            total_cells += 1
            if exc: sp.append(A)
            elif A == 2: a2_clean += 1
        assert sp and sp[-1] == p - 1
        fresh_S[str(p)] = sp
        m = sp[0]; g = math.gcd(m, p - 1)
        fresh_min.append([p, m, m // g, (p - 1) // g])
        total_orders += len(sp)
    assert total_cells == 3011 and total_orders == 1322 and a2_clean == 257
    assert fresh_cells == rows["cells"], "cell table mismatch"
    assert fresh_S == rows["S"], "S(p) tables mismatch"
    assert fresh_min == rows["min_table"], "min/ratio table mismatch"
    assert rows["scan"]["primes"] == primes
    assert rows["scan"]["p1mod4"] == p1 and rows["scan"]["p3mod4"] == p3
    assert rows["scan"]["divisor_cells"] == 3011 and rows["scan"]["a2_clean_cells"] == 257
    assert rows["scan"]["split_exception_orders"] == 1322

    # C0: all 126 p=1 mod4 have A=(p-1)/4 in S(p), m <= A, ratio <= 1/4,
    # and the quartic-character lower bound R_A >= (p-11-6*sqrt(p))/16 holds.
    eq_quarter = []; a4_exc = 0; m_le = 0; min_R = (10 ** 9, None); bound_ok = 0
    for p in p1:
        A4 = (p - 1) // 4; r = R_by[(p, A4)]; sp = fresh_S[str(p)]; m = sp[0]
        assert A4 in sp and r > threshold(A4) and m <= A4 and m * 4 <= p - 1
        a4_exc += 1; m_le += 1
        if r < min_R[0]: min_R = (r, p)
        rhs = p - 11 - 16 * r
        assert rhs < 0 or 36 * p >= rhs * rhs
        bound_ok += 1
        if m == A4: eq_quarter.append(p)
    eq_quarter_expected = [233, 269, 277, 293, 317, 389, 509, 557, 653, 773,
                           797, 1109, 1229, 1493, 1637, 1733, 1949, 1997]
    assert a4_exc == 126 and m_le == 126 and bound_ok == 126
    assert eq_quarter == eq_quarter_expected
    assert rows["c0_quarters"]["A4_in_S_count"] == 126
    assert rows["c0_quarters"]["equality_quarter_18"] == eq_quarter

    # C1: ratio gaps and values above 0.2; p=3 mod4 divisor bound and
    # Legendre-symbol exact count R_A = (p+1)/4 for A=(p-1)/2.
    ratio_counts = {}; gap_bad = []; legendre_ok = 0
    half_primes = []; third_primes = []; quarter_primes = []
    for p in primes:
        sp = fresh_S[str(p)]; m = sp[0]; num = m; den = p - 1
        g = math.gcd(num, den); key = f"{num // g}/{den // g}"
        ratio_counts[key] = ratio_counts.get(key, 0) + 1
        if num * 3 > den and num * 2 < den: gap_bad.append(p)
        if num * 2 == den: half_primes.append(p)
        if num * 3 == den: third_primes.append(p)
        if num * 4 == den: quarter_primes.append(p)
        if p % 4 == 3:
            A2 = (p - 1) // 2
            assert A2 % 2 == 1 and R_by[(p, A2)] == (p + 1) // 4
            assert A2 in sp and m <= A2
            legendre_ok += 1
            for d in divisors_ge2(p - 1):
                if d < A2:
                    assert d * 3 <= 2 * A2
                    if d * 3 == 2 * A2:
                        assert A2 % 3 == 0 and d == 2 * (A2 // 3)
    assert not gap_bad
    expected_half = [227, 263, 347, 359, 383, 443, 467, 479, 503, 563, 587, 719,
                     839, 863, 887, 947, 983, 1019, 1187, 1283, 1307, 1319, 1367,
                     1427, 1439, 1487, 1523, 1619, 1823, 1907, 1979]
    assert half_primes == expected_half and len(half_primes) == 31
    assert third_primes == [223] and fresh_S["223"] == [74, 111, 222]
    assert quarter_primes == eq_quarter_expected
    above = {k: v for k, v in ratio_counts.items()
             if int(k.split("/")[0]) * 5 > int(k.split("/")[1])}
    assert above == {"1/2": 31, "1/3": 1, "1/4": 18}
    assert legendre_ok == 131
    assert rows["c1_ratio_gap"]["ratio_half_primes"] == half_primes
    assert rows["c1_ratio_gap"]["above_0.2"] == above

    # C2: classify the 31 equality primes (all p=3 mod4): 27 have A prime
    # (equality automatic: only divisors of 2A below A are 1 and clean A=2),
    # 4 have A=q*r semiprime with q,r,2q,2r clean.
    assert all(p % 4 == 3 for p in half_primes)
    prime_A = [p for p in half_primes if is_prime((p - 1) // 2)]
    semiprime_A = [p for p in half_primes if not is_prime((p - 1) // 2)]
    assert len(prime_A) == 27 and semiprime_A == [443, 947, 1427, 1979]
    semiprime_rows = []
    for p in semiprime_A:
        A = (p - 1) // 2; q, r = distinct_prime_factors(A)
        assert q * r == A and is_prime(q) and is_prime(r)
        clean = [q, r, 2 * q, 2 * r]
        assert all(d not in fresh_S[str(p)] for d in clean)
        assert fresh_S[str(p)] == [A, p - 1]
        semiprime_rows.append({"p": p, "A": A, "q": q, "r": r, "clean": clean,
                               "S": fresh_S[str(p)]})
    p3_prime_A = [p for p in p3 if is_prime((p - 1) // 2)]
    assert p3_prime_A == prime_A and len(p3_prime_A) == 27
    other_p3 = [p for p in p3 if p not in set(half_primes)]
    assert len(other_p3) == 100
    assert all(fresh_S[str(p)][0] < (p - 1) // 2 for p in other_p3)
    assert rows["c2_equality"]["equality_31"] == half_primes
    assert rows["c2_equality"]["prime_A_27"] == prime_A
    assert rows["c2_equality"]["semiprime_A_4"] == semiprime_rows

    summary = {
        "ok": True, "task": "T-2259",
        "scan": {"primes": 257, "p1mod4": 126, "p3mod4": 131,
                 "divisor_cells": 3011, "a2_clean_cells": 257,
                 "divisor_cells_ge3": 2754, "split_exception_orders": 1322,
                 "cells_matched": 3011, "S_tables_matched": 257,
                 "min_table_matched": 257, "root_gcd_recomputed": 3011},
        "c0_quartic_envelope": {
            "p1mod4_primes": 126, "A_quarter_in_S_count": 126,
            "A_quarter_R_gt_threshold": 126, "m_le_quarter_count": 126,
            "no_ratio_gt_quarter": True, "character_bound_holds_count": 126,
            "min_R_A_quarter": min_R[0], "min_R_A_quarter_prime": min_R[1],
            "character_bound": "R_A >= (p-11-6*sqrt(p))/16 > 7 for p>=211",
            "equality_quarter_count": 18, "equality_quarter_primes": eq_quarter},
        "c1_ratio_gap": {
            "no_ratio_in_open_one_third_one_half": True,
            "ratio_half_count": 31, "ratio_half_primes": half_primes,
            "ratio_one_third_count": 1, "ratio_one_third_primes": third_primes,
            "p223_S": fresh_S["223"], "p223_m": 74,
            "ratio_quarter_count": 18, "ratios_above_0.2": above,
            "p3mod4_proper_divisor_bound_verified": True,
            "legendre_A2_exact_count": 131,
            "legendre_A2_formula": "R_(p-1)/2(p)=(p+1)/4 for p=3 mod4"},
        "c2_equality_classification": {
            "equality_count": 31, "all_equality_p3mod4": True,
            "A_prime_count": 27, "A_prime_primes": prime_A,
            "A_semiprime_count": 4, "semiprime": semiprime_rows,
            "all_p3mod4_A_prime_equality": True,
            "p3mod4_A_prime_total": 27, "other_p3mod4_count": 100,
            "p3mod4_A_exception_count": 131, "no_other_equality": True},
        "verdict": {
            "outcome": "supports", "all_predictions_matched": True,
            "reason": "126/126 p=1 mod4 have A=(p-1)/4 in S and m<=A (18 equality); no ratio in (1/3,1/2); ratios above 0.2 are 1/2 (31), 1/3 (p=223 only), 1/4 (18); 31 equality primes = 27 prime-A + 4 semiprime-A; all 3,011 divisor cells freshly matched.",
            "scope": "uniform independent-unit fold idealisation only; data-only; no walk simulation; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2259.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
