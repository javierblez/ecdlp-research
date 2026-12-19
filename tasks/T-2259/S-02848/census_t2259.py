#!/usr/bin/env python3
"""T-2259 fresh deterministic stdlib producer (no peer code executed).

Scans all 257 primes p in [201,2000] over every divisor A>=2 of p-1
(3,011 divisor cells). For each cell computes
  R_A(p) = #{u in F_p : u^A = 1 and (u+1)^A = (-1)^A}
         = deg gcd(X^A-1, (X+1)^A - (-1)^A) over F_p,
because A | p-1 makes X^A-1 split with simple roots in F_p.
A is a split exception order iff R_A(p) > 2*[3 | A]; S(p) is the sorted
set of split exception orders and m(p) = min S(p).

Writes compact rows_t2259.json containing every divisor cell, every S(p),
minimal-order/ratio table, and the ratio-gap and equality classification
tables. Uniform independent-unit idealisation only; data-only; no walk
simulation; no wall-clock or o(sqrt(r)) claim.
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
    fac = distinct_prime_factors(n)
    ds = [1]
    for q in fac:
        # exponent of q in n
        e = 0; t = n
        while t % q == 0: t //= q; e += 1
        ds = [d * (q ** k) for d in ds for k in range(e + 1)]
    return sorted(d for d in ds if d >= 2)


def R_exact(p, A):
    sign = 1 if A % 2 == 0 else p - 1
    cnt = 0
    for u in range(1, p):
        if pow(u, A, p) == 1 and pow(u + 1, A, p) == sign:
            cnt += 1
    return cnt


def threshold(A):
    return 2 if A % 3 == 0 else 0


def main():
    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257
    p1 = [p for p in primes if p % 4 == 1]
    p3 = [p for p in primes if p % 4 == 3]
    assert len(p1) == 126 and len(p3) == 131

    cells = []; S = {}; min_table = []
    total_cells = 0; total_orders = 0; a2_clean = 0
    for p in primes:
        sp = []
        for A in divisors_ge2(p - 1):
            r = R_exact(p, A); exc = r > threshold(A)
            cells.append([p, A, r, 1 if exc else 0])
            total_cells += 1
            if exc: sp.append(A)
            elif A == 2: a2_clean += 1
        assert sp and sp[-1] == p - 1
        S[str(p)] = sp
        m = sp[0]; g = math.gcd(m, p - 1)
        min_table.append([p, m, m // g, (p - 1) // g])
        total_orders += len(sp)
    assert total_cells == 3011 and total_orders == 1322 and a2_clean == 257

    # C0: p = 1 mod 4, A=(p-1)/4 always split exception, envelope m <= A,
    # character-sum lower bound R_A >= (p-11-6*sqrt(p))/16 > 7 for p >= 211.
    eq_quarter = []; all_a4_exc = 0; all_m_le = 0; min_R = (10 ** 9, None)
    for p in p1:
        A4 = (p - 1) // 4; r = R_exact(p, A4)
        sp = S[str(p)]; m = sp[0]
        assert r > threshold(A4) and A4 in sp
        all_a4_exc += 1
        if m <= A4: all_m_le += 1
        assert m * 4 <= p - 1
        if r < min_R[0]: min_R = (r, p)
        # exact form of 16*r >= p-11-6*sqrt(p): if LHS right side p-11-16r >= 0
        # then require 36*p >= (p-11-16*r)^2.
        rhs = p - 11 - 16 * r
        bound_ok = (rhs < 0) or (36 * p >= rhs * rhs)
        assert bound_ok, (p, A4, r)
        if m == A4: eq_quarter.append(p)
    assert all_a4_exc == 126 and all_m_le == 126
    eq_quarter_expected = [233, 269, 277, 293, 317, 389, 509, 557, 653, 773,
                           797, 1109, 1229, 1493, 1637, 1733, 1949, 1997]
    assert eq_quarter == eq_quarter_expected and len(eq_quarter) == 18

    # C1: ratio gap and values above 0.2.
    ratio_counts = {}
    gap_violations = []
    for p in primes:
        sp = S[str(p)]; m = sp[0]; num = m; den = p - 1
        # classify by exact reduced fraction
        g = math.gcd(num, den); key = f"{num // g}/{den // g}"
        ratio_counts[key] = ratio_counts.get(key, 0) + 1
        if num * 3 > den and num * 2 < den:
            gap_violations.append(p)
        if p % 4 == 3:
            A2 = (p - 1) // 2
            r2 = R_exact(p, A2)
            # exact Legendre count R_A = (p+1)/4 for p = 3 mod 4, A=(p-1)/2
            assert r2 == (p + 1) // 4 and A2 in sp and m <= A2
            # proper divisor ratio bound: d/(2A) <= 1/3 for 3<=d<A dividing 2A
            for d in divisors_ge2(p - 1):
                if d < A2:
                    assert d * 3 <= 2 * A2
                    if d * 3 == 2 * A2:
                        assert A2 % 3 == 0 and d == 2 * (A2 // 3)
    assert not gap_violations
    ratio_half_primes = [p for p in primes if S[str(p)][0] * 2 == p - 1]
    ratio_third_primes = [p for p in primes if S[str(p)][0] * 3 == p - 1]
    ratio_quarter_primes = [p for p in primes if S[str(p)][0] * 4 == p - 1]
    assert len(ratio_half_primes) == 31
    assert ratio_third_primes == [223]
    assert S["223"] == [74, 111, 222] and S["223"][0] * 3 == 222
    assert ratio_quarter_primes == eq_quarter_expected
    above = {k: v for k, v in ratio_counts.items()
             if int(k.split("/")[0]) * 5 > int(k.split("/")[1])}
    assert above == {"1/2": 31, "1/3": 1, "1/4": 18}, above

    # C2: equality primes m=(p-1)/2, all p=3 mod 4; prime-A and semiprime-A.
    eq_half_expected = [227, 263, 347, 359, 383, 443, 467, 479, 503, 563, 587,
                        719, 839, 863, 887, 947, 983, 1019, 1187, 1283, 1307,
                        1319, 1367, 1427, 1439, 1487, 1523, 1619, 1823, 1907, 1979]
    assert ratio_half_primes == eq_half_expected and len(ratio_half_primes) == 31
    assert all(p % 4 == 3 for p in ratio_half_primes)
    prime_A = [p for p in ratio_half_primes if is_prime((p - 1) // 2)]
    semiprime_A = [p for p in ratio_half_primes if not is_prime((p - 1) // 2)]
    assert len(prime_A) == 27 and len(semiprime_A) == 4
    assert semiprime_A == [443, 947, 1427, 1979]
    semiprime_rows = []
    for p in semiprime_A:
        A = (p - 1) // 2; q, r = distinct_prime_factors(A)
        sp = S[str(p)]
        assert q * r == A and q != r and is_prime(q) and is_prime(r)
        clean = [q, r, 2 * q, 2 * r]
        assert all(d not in sp for d in clean)
        assert sp == [A, p - 1]
        semiprime_rows.append({"p": p, "A": A, "q": q, "r": r,
                               "clean": clean, "S": sp})
    assert [x["p"] for x in semiprime_rows] == [443, 947, 1427, 1979]
    # every p=3 mod4 with A prime is in the equality list, and no other equality
    p3_prime_A = [p for p in p3 if is_prime((p - 1) // 2)]
    assert p3_prime_A == prime_A and len(p3_prime_A) == 27
    other_p3 = [p for p in p3 if p not in set(ratio_half_primes)]
    assert len(other_p3) == 100
    assert all(S[str(p)][0] < (p - 1) // 2 for p in other_p3)

    rows = {
        "task": "T-2259", "dataonly": True,
        "scan": {"primes": primes, "p1mod4": p1, "p3mod4": p3,
                 "divisor_cells": total_cells, "a2_clean_cells": a2_clean,
                 "divisor_cells_ge3": total_cells - a2_clean,
                 "split_exception_orders": total_orders},
        "criterion": "R_A(p)=#{u in F_p: u^A=1 and (u+1)^A=(-1)^A}=deg gcd(X^A-1,(X+1)^A-(-1)^A); exception iff R_A>2*[3|A]",
        "cells": cells,                    # [p, A, R_A, exception_flag] x 3011
        "S": S,                            # S(p) for all 257 primes
        "min_table": min_table,            # [p, m(p), ratio_num, ratio_den]
        "c0_quarters": {"A4_in_S_count": all_a4_exc, "m_le_quarter_count": all_m_le,
                        "equality_quarter_18": eq_quarter,
                        "min_R_A4": min_R[0], "min_R_A4_prime": min_R[1],
                        "character_bound": "R_A >= (p-11-6*sqrt(p))/16 > 7 for p>=211"},
        "c1_ratio_gap": {"above_0.2": above, "ratio_third_primes": ratio_third_primes,
                         "p223_S": S["223"], "p223_m": 74,
                         "ratio_half_primes": ratio_half_primes,
                         "legendre_exact_A2": "R_(p-1)/2(p)=(p+1)/4 for all 131 p=3 mod4",
                         "ratio_counts": ratio_counts},
        "c2_equality": {"equality_31": ratio_half_primes,
                        "prime_A_27": prime_A, "semiprime_A_4": semiprime_rows,
                        "eq_quarter_18": eq_quarter,
                        "p3mod4_A_prime_total": len(p3_prime_A),
                        "p3mod4_other_count": len(other_p3)},
    }
    out = json.dumps(rows, separators=(",", ":"), sort_keys=True, ensure_ascii=True)
    open(os.path.join(HERE, "rows_t2259.json"), "w", encoding="ascii", newline="\n").write(out)
    print("rows bytes", len(out), "cells", total_cells, "orders", total_orders,
          "eq_quarter", len(eq_quarter), "eq_half", len(ratio_half_primes))


if __name__ == "__main__":
    main()
