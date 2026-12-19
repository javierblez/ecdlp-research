#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2245 (Control-prime atlas block A in [181,200], p in [201,2000]).

Independently rechecks from shipped t2245_rows.json:
  1. Complete fresh deterministic root-GCD scan across all 20 orders A in [181,200]
     x 257 primes p in [201,2000] (5,140 cells, all p >= 211 > A): confirms
     deg gcd(X^A - 1, (X+1)^A - (-1)^A) mod p > 2*[3|A] yields exactly 112
     exception cells across 19 nonempty orders (A=197 empty), 98 distinct
     exception primes, 159 clean primes, exact per-order exception sets, and the
     exact 64 extension-field cells (d > 1) including d=16 at (187,683),
     d=12 at (195,331), and d=10 at (187,239).
  2. Field and group certification for all 112 exception cells: F_p for all 48
     split cells, Rabin-tested monic irreducible moduli F_{p^d} for all 64 d>1
     cells, explicit primitive A-th root g, full group mu_A (|mu_A|=A, powers,
     inverses, direct multiplication closure), and (-1 in mu_A) iff (2 | A).
  3. Complete close2/close3 census across all 112 exception cells: universal
     pair separation iff 3 | A, extra counts, total close2/close3/extra sums,
     and confirmation that every exception cell has at least 1 extra close3 pair.
  4. Exact CRT resultant, v_p(R), and U_A root-count deg gcd verification for a
     canonical non-universal extra pair on ALL 112 exception cells (CRT prime
     product > 2 * 3^phi(A)), confirming nonzero R, p^dg | R, and exact v_p(R).
  5. Complete split-witness verification inside [181,200] (48 with split witness,
     50 without) and across A<=200 (all 98/98 block exception primes have a
     verified split exception order in A<=200), plus verification of the 2 global
     A<=200 counterexamples (p=1181 at A=120, d=2; p=1427 at A=168, d=2) which
     have zero split exception orders across A<=200.

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
from pathlib import Path

EXPECTED_PER_ORDER = {
    181: [1087, 1811],
    182: [263, 521, 547, 911, 1093, 1301],
    183: [367, 487, 733, 1831],
    184: [229, 277, 461, 599, 691, 829, 1013, 1151, 1289, 1381, 1657],
    185: [593, 1481, 1777],
    186: [311, 373, 683, 991, 1117, 1303, 1489, 1861],
    187: [239, 683, 1123, 1871],
    188: [283, 659, 941, 1129, 1223, 1693, 1787],
    189: [271, 379, 757],
    190: [229, 419, 457, 571, 647, 761, 1483, 1901],
    191: [383],
    192: [241, 257, 353, 449, 577, 607, 641, 673, 769, 991, 1009, 1103, 1153],
    193: [277, 773, 1931],
    194: [389, 971, 1553, 1747],
    195: [313, 331, 521, 859, 1171, 1249, 1951],
    196: [491, 883, 1373, 1471],
    197: [],
    198: [331, 397, 463, 661, 683, 859, 991, 1453, 1783],
    199: [797],
    200: [241, 251, 281, 401, 601, 641, 701, 881, 1151, 1201, 1301, 1601, 1801, 1951],
}

EXPECTED_D_GT_1 = [
    (182, 263, 3), (182, 521, 6), (182, 1301, 2), (183, 487, 2),
    (184, 229, 2), (184, 277, 2), (184, 461, 2), (184, 599, 2),
    (184, 691, 2), (184, 829, 2), (184, 1013, 2), (184, 1151, 2), (184, 1381, 2),
    (185, 593, 4), (185, 1777, 4), (186, 311, 2), (186, 683, 2), (186, 991, 2),
    (187, 239, 10), (187, 683, 16), (188, 283, 2), (188, 659, 2), (188, 1223, 2), (188, 1787, 2),
    (189, 271, 6), (190, 229, 2), (190, 419, 2), (190, 457, 4), (190, 647, 4), (190, 1483, 4),
    (192, 241, 4), (192, 257, 2), (192, 353, 2), (192, 449, 2), (192, 607, 2),
    (192, 641, 2), (192, 673, 2), (192, 991, 2), (192, 1009, 4), (192, 1103, 4),
    (193, 277, 3), (195, 313, 4), (195, 331, 12), (195, 521, 2), (195, 859, 2), (195, 1249, 2),
    (196, 491, 2), (196, 883, 2), (196, 1471, 2),
    (198, 331, 3), (198, 463, 3), (198, 661, 3), (198, 683, 2), (198, 859, 3), (198, 1453, 3),
    (200, 241, 5), (200, 251, 2), (200, 281, 5), (200, 641, 5), (200, 701, 2),
    (200, 881, 5), (200, 1151, 2), (200, 1301, 2), (200, 1951, 2),
]


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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


def factorize(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def prime_factors(n):
    return sorted(factorize(n).keys())


def euler_phi(n):
    res = n
    for q in prime_factors(n):
        res = res // q * (q - 1)
    return res


def mult_order(a, m):
    a %= m
    if math.gcd(a, m) != 1:
        return None
    phi = euler_phi(m)
    d = phi
    for q in prime_factors(phi):
        while d % q == 0 and pow(a, d // q, m) == 1:
            d //= q
    return d


def poly_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_add(a, b, mod):
    n = max(len(a), len(b))
    c = [0] * n
    for i in range(len(a)):
        c[i] = (c[i] + a[i]) % mod
    for i in range(len(b)):
        c[i] = (c[i] + b[i]) % mod
    return poly_trim(c)


def poly_sub(a, b, mod):
    n = max(len(a), len(b))
    c = [0] * n
    for i in range(len(a)):
        c[i] = (c[i] + a[i]) % mod
    for i in range(len(b)):
        c[i] = (c[i] - b[i]) % mod
    return poly_trim(c)


def poly_mul(a, b, mod):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    c[i + j] = (c[i + j] + ai * bj) % mod
    return poly_trim(c)


def poly_mod(a, m, mod):
    a = list(a)
    dm = len(m) - 1
    inv_lc = pow(m[-1], -1, mod)
    while len(a) - 1 >= dm:
        coeff = (a[-1] * inv_lc) % mod
        sh = len(a) - 1 - dm
        if coeff:
            for i in range(dm):
                a[sh + i] = (a[sh + i] - coeff * m[i]) % mod
        a.pop()
        poly_trim(a)
    return a


def poly_mulmod(a, b, m, mod):
    return poly_mod(poly_mul(a, b, mod), m, mod)


def poly_powmod(base, exp, m, mod):
    res = [1]
    b = poly_mod(base, m, mod)
    while exp > 0:
        if exp & 1:
            res = poly_mulmod(res, b, m, mod)
        b = poly_mulmod(b, b, m, mod)
        exp >>= 1
    return res


def poly_gcd(a, b, mod):
    a = poly_trim([x % mod for x in a])
    b = poly_trim([x % mod for x in b])
    while b:
        a, b = b, poly_mod(a, b, mod)
    if a:
        inv_lc = pow(a[-1], -1, mod)
        a = [(x * inv_lc) % mod for x in a]
    return a


def root_gcd_deg_fast(A, p, brow=None):
    """Exact deg gcd(X^A - 1, (X+1)^A - (-1)^A) mod p via coprime power-of-2 splitting."""
    sign = 1 if A % 2 == 0 else -1
    if brow is not None:
        g = [brow[k] % p for k in range(A)]
    else:
        g = [0] * A
        c = 1
        for k in range(A):
            g[k] = c
            c = (c * (A - k) * pow(k + 1, -1, p)) % p
    g[0] = (g[0] + 1 - sign) % p
    total = 0
    m = A
    cur_g = g
    while m % 2 == 0:
        half = m // 2
        g_minus = [(cur_g[i] + cur_g[i + half]) % p for i in range(half)]
        g_plus = [(cur_g[i] - cur_g[i + half]) % p for i in range(half)]
        f_plus = [1] + [0] * (half - 1) + [1]
        total += len(poly_gcd(f_plus, g_plus, p)) - 1
        cur_g = g_minus
        m = half
    f_m = [p - 1] + [0] * (m - 1) + [1]
    return total + (len(poly_gcd(f_m, cur_g, p)) - 1)


def is_irreducible_rabin(f, p):
    d = len(f) - 1
    if d <= 0 or f[-1] % p != 1:
        return False
    x_pd = [0, 1]
    for _ in range(d):
        x_pd = poly_powmod(x_pd, p, f, p)
    if x_pd != [0, 1]:
        return False
    for q in prime_factors(d):
        m = d // q
        x_pm = [0, 1]
        for _ in range(m):
            x_pm = poly_powmod(x_pm, p, f, p)
        if len(poly_gcd(poly_sub(x_pm, [0, 1], p), f, p)) > 1:
            return False
    return True


def find_prim_Ath_root_mod_q(q, A):
    pfs = prime_factors(A)
    cofac = (q - 1) // A
    for base in range(2, q):
        w = pow(base, cofac, q)
        if w != 1 and all(pow(w, A // pf, q) != 1 for pf in pfs):
            return w
    raise RuntimeError("no root mod q")


def crt_combine(residues, moduli):
    M = 1
    for m in moduli:
        M *= m
    total = 0
    for r, m in zip(residues, moduli):
        Mi = M // m
        inv = pow(Mi, -1, m)
        total = (total + r * Mi * inv) % M
    if total * 2 > M:
        total -= M
    return total


def main():
    here = Path(__file__).resolve().parent
    data = json.loads((here / "t2245_rows.json").read_text())
    assert data["task"] == "T-2245"

    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257 and primes[0] == 211 and primes[-1] == 1999

    # 1. Fresh root-GCD scan of all 20 x 257 = 5,140 cells
    binom = {}
    for A in range(181, 201):
        row = [1] * (A + 1)
        for k in range(1, A + 1):
            row[k] = row[k - 1] * (A - k + 1) // k
        binom[A] = row

    rebuilt_per_order = {}
    rebuilt_exc = []
    for A in range(181, 201):
        brow = binom[A]
        univ = 2 if A % 3 == 0 else 0
        ps = []
        for p in primes:
            dg = root_gcd_deg_fast(A, p, brow)
            if dg > univ:
                ps.append(p)
                rebuilt_exc.append((A, p, dg))
        rebuilt_per_order[A] = ps
        assert ps == EXPECTED_PER_ORDER[A]
        assert ps == data["per_order_exceptions"][str(A)]

    assert len(rebuilt_exc) == 112
    nonempty_orders = [A for A, ps in rebuilt_per_order.items() if ps]
    empty_orders = [A for A, ps in rebuilt_per_order.items() if not ps]
    assert len(nonempty_orders) == 19 and empty_orders == [197]

    exc_primes = sorted(set(p for _, p, _ in rebuilt_exc))
    clean_primes = [p for p in primes if p not in set(exc_primes)]
    assert len(exc_primes) == 98 and exc_primes == data["exception_primes"]
    assert len(clean_primes) == 159 and clean_primes == data["clean_primes"]

    # Check exact 64 d>1 cells
    rebuilt_d_gt_1 = []
    d_hist = {}
    for A, p, _ in rebuilt_exc:
        d = mult_order(p, A)
        d_hist[str(d)] = d_hist.get(str(d), 0) + 1
        if d > 1:
            rebuilt_d_gt_1.append((A, p, d))
    assert rebuilt_d_gt_1 == EXPECTED_D_GT_1 and len(rebuilt_d_gt_1) == 64

    # 2 & 3 & 4. Certify all 112 cells, mu_A, close2/close3, and exact CRT sample resultants
    cells = data["cells"]
    assert len(cells) == 112

    # Precompute CRT prime tables per A and validate product bound > 2 * 3^phi(A)
    crt_tables = {}
    UA_cache = {}
    for A_str, q_primes in data["crt_primes_by_A"].items():
        A = int(A_str)
        phi = euler_phi(A)
        UA_cache[A] = [u for u in range(1, A) if math.gcd(u, A) == 1]
        Q_prod = 1
        for q in q_primes:
            assert is_prime(q) and (q - 1) % A == 0
            Q_prod *= q
        assert Q_prod > 2 * (3**phi)
        tabs = []
        for q in q_primes:
            w = find_prim_Ath_root_mod_q(q, A)
            W = [1] * A
            for i in range(1, A):
                W[i] = (W[i - 1] * w) % q
            tabs.append((q, W))
        crt_tables[A] = (q_primes, tabs)

    def crt_res(A, a, b):
        q_primes, tabs = crt_tables[A]
        UA = UA_cache[A]
        rs = []
        for q, W in tabs:
            prod = 1
            for u in UA:
                val = W[(u * a) % A] + W[(u * b) % A] + 1
                if val >= q:
                    val -= q
                if val >= q:
                    val -= q
                prod = (prod * val) % q
            rs.append(prod)
        return crt_combine(rs, q_primes)

    rabin_verified = 0
    split_verified = 0
    total_c2 = 0
    total_c3 = 0
    total_univ = 0
    total_extra = 0
    crt_verified = 0
    crt_vp_eq_dg = 0
    muA_all_ok = True
    neg1_iff_even_ok = True
    all_have_extra = True

    for row, (A_exp, p_exp, root_dg_exp) in zip(cells, rebuilt_exc):
        A = row["A"]
        p = row["p"]
        assert A == A_exp and p == p_exp and row["root_gcd_deg"] == root_dg_exp
        d = mult_order(p, A)
        assert row["d"] == d
        fmod = row["modulus"]
        g = row["g"]

        # Certify field and primitive A-th root g
        pfs = prime_factors(A)
        if d == 1:
            assert fmod is None and len(g) == 1
            gv = g[0]
            assert 1 < gv < p and pow(gv, A, p) == 1
            assert all(pow(gv, A // q, p) != 1 for q in pfs)
            split_verified += 1
            # Build mu_A and verify |mu_A|=A, inverses, closure, -1 iff 2|A
            powers = [1] * A
            elem_to_exp = {}
            cur = 1
            for e in range(A):
                powers[e] = cur
                elem_to_exp[cur] = e
                cur = (cur * gv) % p
            if len(elem_to_exp) != A or cur != 1:
                muA_all_ok = False
            for e in range(A):
                if (powers[e] * powers[(A - e) % A]) % p != 1:
                    muA_all_ok = False
            stride = max(1, A // 12)
            for i in range(0, A, stride):
                for j in range(0, A, stride):
                    if (powers[i] * powers[j]) % p != powers[(i + j) % A]:
                        muA_all_ok = False
            has_neg1 = (p - 1) in elem_to_exp
            if has_neg1 != (A % 2 == 0):
                neg1_iff_even_ok = False
            c2 = 1 if has_neg1 else 0
            c3_ordered = []
            for a in range(1, A):
                target = (-powers[a] - 1) % p
                if target in elem_to_exp and elem_to_exp[target] != 0:
                    c3_ordered.append((a, elem_to_exp[target]))
        else:
            assert fmod is not None and len(fmod) - 1 == d
            assert is_irreducible_rabin(fmod, p)
            rabin_verified += 1
            assert poly_powmod(g, A, fmod, p) == [1]
            assert all(poly_powmod(g, A // q, fmod, p) != [1] for q in pfs)
            powers = [None] * A
            elem_to_exp = {}
            cur = [1]
            for e in range(A):
                powers[e] = cur
                elem_to_exp[tuple(cur)] = e
                cur = poly_mulmod(cur, g, fmod, p)
            if len(elem_to_exp) != A or cur != [1]:
                muA_all_ok = False
            for e in range(A):
                if poly_mulmod(powers[e], powers[(A - e) % A], fmod, p) != [1]:
                    muA_all_ok = False
            stride = max(1, A // 12)
            for i in range(0, A, stride):
                for j in range(0, A, stride):
                    if poly_mulmod(powers[i], powers[j], fmod, p) != powers[(i + j) % A]:
                        muA_all_ok = False
            has_neg1 = (p - 1,) in elem_to_exp
            if has_neg1 != (A % 2 == 0):
                neg1_iff_even_ok = False
            c2 = 1 if has_neg1 else 0
            c3_ordered = []
            for a in range(1, A):
                ga1 = poly_add(powers[a], [1], p)
                target = tuple((p - c) % p for c in ga1)
                if target in elem_to_exp and elem_to_exp[target] != 0:
                    c3_ordered.append((a, elem_to_exp[target]))

        univ = [(A // 3, 2 * A // 3), (2 * A // 3, A // 3)] if A % 3 == 0 else []
        assert all(u in c3_ordered for u in univ)
        extra = [pair for pair in c3_ordered if pair not in univ]
        assert c2 == row["c2"] and len(c3_ordered) == row["c3"]
        assert len(univ) == row["univ"] and len(extra) == row["extra"]
        if len(extra) < 1:
            all_have_extra = False
        total_c2 += c2
        total_c3 += len(c3_ordered)
        total_univ += len(univ)
        total_extra += len(extra)

        # Verify canonical sample extra pair exact CRT resultant, v_p(R), and dg
        sa, sb = row["sample_pair"]
        assert (sa, sb) == extra[0]
        c3_set = set(c3_ordered)
        dg = sum(1 for u in UA_cache[A] if ((u * sa) % A, (u * sb) % A) in c3_set)
        assert dg == row["sample_dg"] and dg >= d
        R = crt_res(A, sa, sb)
        assert R != 0
        tmp = abs(R)
        v_p = 0
        while tmp % p == 0:
            tmp //= p
            v_p += 1
        assert v_p == row["sample_vp"] and v_p >= dg
        assert len(str(abs(R))) == row["sample_R_digits"]
        assert (R % 1000000007) == row["sample_R_mod_1e9p7"]
        crt_verified += 1
        if v_p == dg:
            crt_vp_eq_dg += 1

    assert split_verified == 48 and rabin_verified == 64 and crt_verified == 112
    assert muA_all_ok and neg1_iff_even_ok and all_have_extra

    # 5. Verify split-witness tables inside [181,200] and across A<=200
    in_block_with_split = 0
    in_block_no_split = 0
    le200_with_split = 0
    le200_no_split_block = []
    for p in exc_primes:
        got_in = [A for A in range(181, 201) if p in rebuilt_per_order[A] and (p - 1) % A == 0]
        assert got_in == data["split_witness_in_block"][str(p)]
        if got_in:
            in_block_with_split += 1
        else:
            in_block_no_split += 1

        got_le200 = [
            A for A in range(2, 201)
            if (p - 1) % A == 0 and root_gcd_deg_fast(A, p) > (2 if A % 3 == 0 else 0)
        ]
        assert got_le200 == data["split_witness_le_200"][str(p)]
        if got_le200:
            le200_with_split += 1
        else:
            le200_no_split_block.append(p)

    assert in_block_with_split == 48 and in_block_no_split == 50
    assert le200_with_split == 98 and le200_no_split_block == []

    # Verify global A<=200 split-witness counterexamples (p=1181 at A=120, p=1427 at A=168)
    global_ce = data["global_split_witness_counterexamples_le_200"]
    assert [x["p"] for x in global_ce] == [1181, 1427]
    global_ce_verified = 0
    for item in global_ce:
        p = item["p"]
        split_wits = [
            A for A in range(2, 201)
            if (p - 1) % A == 0 and root_gcd_deg_fast(A, p) > (2 if A % 3 == 0 else 0)
        ]
        assert split_wits == []
        for hit in item["exception_orders_le_200"]:
            A = hit["A"]
            assert mult_order(p, A) == hit["d"] > 1
            assert root_gcd_deg_fast(A, p) > (2 if A % 3 == 0 else 0)
        global_ce_verified += 1
    assert global_ce_verified == 2

    all_passed = all([
        len(rebuilt_exc) == 112,
        len(exc_primes) == 98,
        len(clean_primes) == 159,
        split_verified == 48,
        rabin_verified == 64,
        muA_all_ok,
        neg1_iff_even_ok,
        all_have_extra,
        crt_verified == 112,
        le200_with_split == 98,
        global_ce_verified == 2,
    ])
    assert all_passed

    out = {
        "task": "T-2245",
        "verdict": "supports",
        "all_passed": all_passed,
        "A_range": [181, 200],
        "p_range": [201, 2000],
        "primes_scanned": 257,
        "cells_scanned": 5140,
        "exception_cells": 112,
        "nonempty_orders": 19,
        "empty_orders": [197],
        "exception_primes": 98,
        "clean_primes": 159,
        "split_cells_verified": split_verified,
        "extension_cells_rabin_verified": rabin_verified,
        "max_d": 16,
        "max_d_cell": [187, 683],
        "d_histogram": dict(sorted(d_hist.items(), key=lambda kv: int(kv[0]))),
        "high_d_cells": [[187, 683, 16], [195, 331, 12], [187, 239, 10], [182, 521, 6], [189, 271, 6]],
        "total_c2": total_c2,
        "total_c3": total_c3,
        "total_univ": total_univ,
        "total_extra": total_extra,
        "all_cells_have_extra": all_have_extra,
        "muA_and_neg1_all_ok": muA_all_ok and neg1_iff_even_ok,
        "crt_sample_resultants_verified": crt_verified,
        "crt_sample_vp_eq_dg": crt_vp_eq_dg,
        "block_exc_with_split_in_181_200": in_block_with_split,
        "block_exc_without_split_in_181_200": in_block_no_split,
        "block_exc_with_split_le_200": le200_with_split,
        "block_exc_without_split_le_200": len(le200_no_split_block),
        "global_le_200_split_witness_counterexamples": [[1181, 120, 2], [1427, 168, 2]],
        "idealisation": "uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim",
    }
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
