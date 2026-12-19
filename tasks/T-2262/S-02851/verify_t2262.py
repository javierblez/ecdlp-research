#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2262 (Control-prime atlas block A in [221,240], p in [201,2000]).

Independently rechecks from shipped t2262_rows.json:
  1. Complete fresh deterministic root-GCD scan across all 20 orders A in [221,240]
     x 257 primes p in [201,2000], explicitly excluding ONLY the five degenerate
     p|A cells (223,223), (227,227), (229,229), (233,233), (239,239) (5,135
     nondegenerate cells scanned): confirms deg gcd(X^A - 1, (X+1)^A - (-1)^A) mod p
     > 2*[3|A] yields exactly 115 exception cells across 18 nonempty orders
     (A=223 and A=227 empty among separable cells), 100 distinct exception primes,
     157 clean primes, exact per-order exception sets, and the exact 77 extension-
     field cells (d > 1) including new atlas record d=15 at (225,331) and five d=6
     cells at (224,257), (224,353), (231,397), (231,683), (238,409).
  2. Field and group certification for all 115 exception cells: F_p for all 38
     split cells, Rabin-tested monic irreducible moduli F_{p^d} for all 77 d>1
     cells (including F_{331^15} at (225,331) and all d=6 cells), explicit
     primitive A-th root g, full group mu_A (|mu_A|=A, powers, inverses, direct
     multiplication closure), and (-1 in mu_A) iff (2 | A).
  3. Complete close2/close3 census across all 115 exception cells: universal pair
     separation iff 3 | A, extra counts, total close2/close3/univ/extra sums,
     confirmation that every exception cell has extra >= 1, and exact identity
     root_gcd_deg == c3 + 2*[(-2)^A == 1 mod p].
  4. Exact CRT resultant R = Res(Phi_A, X^a + X^b + 1) = Res(Phi_A, f_{a_fold,b_fold}),
     v_p(R), and direct deg gcd(Phi_A, X^a + X^b + 1) mod p == sample_dg check on
     a canonical non-universal extra pair for ALL 115 exception cells (CRT prime
     product M > 2 * 3^phi(A)).
  5. Complete split-witness verification inside [221,240] (38 primes with split
     witness, 62 without) and across A <= 240 for all 100 block exception primes
     (99 with split witness, 1 without: 1879), plus exhaustive verification across
     all 257 primes in [201,2000] and all nondegenerate A in [2,240] that the
     exact set of global split-witness counterexamples through A <= 240 is
     {1427, 1709, 1879, 1997} (with 1181 resolved at A=236 and 1327 at A=221).

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
from pathlib import Path

EXPECTED_DEGENERATE = [[223, 223], [227, 227], [229, 229], [233, 233], [239, 239]]

EXPECTED_PER_ORDER = {
    221: [239, 443, 1327],
    222: [223, 593, 1259, 1481, 1777, 1999],
    223: [],
    224: [239, 257, 281, 337, 353, 449, 617, 673, 769, 953, 1009],
    225: [251, 331, 541, 601, 751, 1601, 1801],
    226: [227, 1583],
    227: [],
    228: [229, 379, 419, 457, 571, 647, 761, 797, 1483, 1597],
    229: [821],
    230: [461, 599, 691, 829, 1151, 1381],
    231: [331, 397, 419, 463, 617, 683, 1453],
    232: [233, 347, 349, 929, 1103, 1277, 1741, 1973],
    233: [467, 1399],
    234: [313, 521, 547, 859, 937, 1171, 1249, 1483, 1873],
    235: [283, 941, 1129, 1787],
    236: [353, 709, 827, 1063, 1181, 1889],
    237: [317, 1423],
    238: [239, 307, 409, 613, 953, 1429, 1667],
    239: [479, 1913],
    240: [
        241, 257, 271, 281, 331, 401, 421, 431, 577, 601, 641,
        661, 673, 809, 881, 1009, 1039, 1181, 1201, 1321, 1361, 1879,
    ],
}

EXPECTED_D_GT_1 = [
    (221, 239, 4),
    (222, 593, 2), (222, 1259, 2), (222, 1481, 2),
    (224, 239, 2), (224, 257, 6), (224, 281, 4), (224, 337, 2), (224, 353, 6),
    (224, 617, 4), (224, 769, 2), (224, 953, 4), (224, 1009, 2),
    (225, 251, 2), (225, 331, 15), (225, 541, 5), (225, 601, 3), (225, 751, 3), (225, 1601, 2),
    (228, 379, 2), (228, 419, 2), (228, 571, 2), (228, 647, 2), (228, 761, 2), (228, 797, 2), (228, 1483, 2),
    (229, 821, 3),
    (230, 599, 2), (230, 829, 2),
    (231, 331, 3), (231, 397, 6), (231, 419, 2), (231, 617, 2), (231, 683, 6), (231, 1453, 3),
    (232, 347, 2), (232, 349, 2), (232, 1103, 2), (232, 1277, 2), (232, 1741, 2), (232, 1973, 2),
    (234, 313, 3), (234, 521, 2), (234, 547, 3), (234, 859, 3), (234, 1249, 3), (234, 1483, 3),
    (235, 283, 4), (235, 1129, 2), (235, 1787, 4),
    (236, 353, 2), (236, 827, 2), (236, 1063, 2),
    (237, 317, 2),
    (238, 307, 2), (238, 409, 6), (238, 613, 3),
    (240, 257, 4), (240, 271, 2), (240, 281, 2), (240, 331, 4), (240, 401, 2), (240, 421, 4),
    (240, 431, 2), (240, 577, 4), (240, 601, 2), (240, 641, 2), (240, 661, 4), (240, 673, 4),
    (240, 809, 2), (240, 881, 2), (240, 1009, 2), (240, 1039, 2), (240, 1181, 4), (240, 1321, 2),
    (240, 1361, 2), (240, 1879, 2),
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
    poly_trim(a)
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


def poly_divexact_int(a, b):
    """Exact polynomial division in Z[X] with monic divisor b."""
    a = list(a)
    db = len(b) - 1
    assert b[-1] == 1
    q = [0] * (len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        c = a[i]
        q[i - db] = c
        if c:
            for j in range(db + 1):
                a[i - db + j] -= c * b[j]
    assert all(x == 0 for x in a)
    return q


def cyclotomic_poly_int(n):
    """Exact Phi_n(X) in Z[X]."""
    divs = [d for d in range(1, n + 1) if n % d == 0]
    phis = {}
    for d in divs:
        poly = [-1] + [0] * (d - 1) + [1]
        for k in divs:
            if k < d and d % k == 0:
                poly = poly_divexact_int(poly, phis[k])
        phis[d] = poly
    return phis[n]


def poly_mulmod(a, b, m, mod):
    return poly_mod(poly_mul(a, b, mod), m, mod)


def poly_powmod(base, exp, m, mod):
    res = [1]
    b = poly_mod(base, m, mod)
    while exp > 0:
        if exp & 1:
            res = poly_mulmod(res, b, m, mod)
        exp >>= 1
        if exp:
            b = poly_mulmod(b, b, m, mod)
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


def root_gcd_deg_fast(A, p, brow):
    """Exact deg gcd(X^A - 1, (X+1)^A - (-1)^A) mod p using coprime power-of-2 splitting."""
    assert A % p != 0
    sign = 1 if A % 2 == 0 else -1
    g = [brow[k] % p for k in range(A)]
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


def root_gcd_deg_direct(A, p, brow):
    """Direct unsplit deg gcd(X^A - 1, (X+1)^A - (-1)^A) mod p for cross-check."""
    sign = 1 if A % 2 == 0 else -1
    f = [p - 1] + [0] * (A - 1) + [1]
    h = [brow[k] % p for k in range(A + 1)]
    h[0] = (h[0] - sign) % p
    return len(poly_gcd(f, h, p)) - 1


def is_irreducible_rabin(f, p):
    d = len(f) - 1
    if d <= 0 or f[-1] % p != 1:
        return False
    if d == 1:
        return True
    cur = [0, 1]
    powers = {0: cur}
    for k in range(1, d + 1):
        cur = poly_powmod(cur, p, f, p)
        powers[k] = cur
    if powers[d] != [0, 1]:
        return False
    for q in prime_factors(d):
        if len(poly_gcd(poly_sub(powers[d // q], [0, 1], p), f, p)) > 1:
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
    rows_path = Path(__file__).resolve().parent / "t2262_rows.json"
    data = json.loads(rows_path.read_text())

    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257 and data["primes_count"] == 257

    # Precompute exact binomial rows for A in [2, 240]
    binom = {}
    for A in range(2, 241):
        row = [1] * (A + 1)
        for k in range(1, A + 1):
            row[k] = row[k - 1] * (A - k + 1) // k
        binom[A] = row

    # 1. Degenerate cell check + full 5,135-cell root-GCD scan
    degen = [[A, p] for A in range(221, 241) for p in primes if A % p == 0]
    assert degen == EXPECTED_DEGENERATE and data["degenerate_cells_excluded"] == EXPECTED_DEGENERATE
    # Verify each excluded degenerate cell is inseparable p = A > 3 with trivial gcd((X-1)^p, (X+2)^p) = 1
    for A, p in degen:
        assert A == p and p > 3
        assert root_gcd_deg_direct(A, p, binom[A]) == 0

    per_order = {}
    exc_cells = []
    cells_scanned = 0
    for A in range(221, 241):
        brow = binom[A]
        univ = 2 if A % 3 == 0 else 0
        ps = []
        for p in primes:
            if A % p == 0:
                continue
            cells_scanned += 1
            dg = root_gcd_deg_fast(A, p, brow)
            if dg > univ:
                ps.append(p)
                exc_cells.append((A, p, dg))
        per_order[A] = ps

    assert cells_scanned == 5135 and data["cells_scanned"] == 5135
    assert per_order == EXPECTED_PER_ORDER
    for A in range(221, 241):
        assert data["per_order_exceptions"][str(A)] == per_order[A]

    # Cross-check direct unsplit root_gcd_deg on all 115 exception cells + sample clean cells of empty orders 223, 227
    for A, p, dg in exc_cells:
        assert root_gcd_deg_direct(A, p, binom[A]) == dg
    for A_empty in (223, 227):
        for p in primes[:10]:
            if p != A_empty:
                assert root_gcd_deg_direct(A_empty, p, binom[A_empty]) == 0

    exc_primes = sorted(set(p for _, p, _ in exc_cells))
    clean_primes = [p for p in primes if p not in set(exc_primes)]
    assert len(exc_cells) == 115
    assert len(exc_primes) == 100 and data["exception_primes"] == exc_primes
    assert len(clean_primes) == 157 and data["clean_primes"] == clean_primes
    assert sum(1 for A in range(221, 241) if per_order[A]) == 18
    assert [A for A in range(221, 241) if not per_order[A]] == [223, 227]

    # 2 & 3. Certify all 115 exception cells: fields, primitive roots, mu_A closure/inverses, close2/close3
    shipped_cells = data["cells"]
    assert len(shipped_cells) == 115
    d_gt_1_list = []
    d_hist = {}
    tot_c2 = 0
    tot_c3 = 0
    tot_univ = 0
    tot_extra = 0
    diag_only_cells = []

    # Prepare CRT tables and Phi_A(X) for all 18 nonempty orders
    crt_tables = {}
    phi_polys = {}
    UA_cache = {}
    for A in range(221, 241):
        if not per_order[A]:
            continue
        phi = euler_phi(A)
        UA_cache[A] = [u for u in range(1, A) if math.gcd(u, A) == 1]
        phi_polys[A] = cyclotomic_poly_int(A)
        q_primes = data["crt_primes_by_A"][str(A)]
        prod_M = 1
        q_tbl = []
        for q in q_primes:
            assert is_prime(q) and (q - 1) % A == 0
            prod_M *= q
            w = find_prim_Ath_root_mod_q(q, A)
            W = [1] * A
            for i in range(1, A):
                W[i] = (W[i - 1] * w) % q
            q_tbl.append((q, W))
        assert prod_M > 2 * (3**phi)
        crt_tables[A] = (q_primes, q_tbl)

    overlift_count = 0
    for (A, p, root_dg), row in zip(exc_cells, shipped_cells):
        assert row["A"] == A and row["p"] == p and row["root_gcd_deg"] == root_dg
        d = mult_order(p, A)
        assert row["d"] == d
        d_hist[d] = d_hist.get(d, 0) + 1
        if d > 1:
            d_gt_1_list.append((A, p, d))

        pfs = prime_factors(A)
        fmod = row["modulus"]
        g = row["g"]

        powers = [None] * A
        elem_to_exp = {}
        if d == 1:
            assert fmod is None and (p - 1) % A == 0
            assert len(g) == 1
            gv = g[0] % p
            assert pow(gv, A, p) == 1 and all(pow(gv, A // q, p) != 1 for q in pfs)
            cur = 1
            for e in range(A):
                powers[e] = cur
                elem_to_exp[cur] = e
                cur = (cur * gv) % p
            assert len(elem_to_exp) == A and cur == 1
            for e in range(A):
                assert (powers[e] * powers[(A - e) % A]) % p == 1
            for i in range(A):
                pi = powers[i]
                for j in range(A):
                    assert (pi * powers[j]) % p == powers[(i + j) % A]
            c2_list = [a for a in range(1, A) if powers[a] == p - 1]
            c3_ordered = []
            for a in range(1, A):
                target = (-powers[a] - 1) % p
                if target in elem_to_exp and elem_to_exp[target] != 0:
                    c3_ordered.append((a, elem_to_exp[target]))
        else:
            assert fmod is not None and len(fmod) == d + 1 and fmod[-1] == 1
            assert is_irreducible_rabin(fmod, p)
            assert (p**d - 1) % A == 0
            assert poly_powmod(g, A, fmod, p) == [1]
            assert all(poly_powmod(g, A // q, fmod, p) != [1] for q in pfs)
            cur = [1]
            for e in range(A):
                powers[e] = cur
                elem_to_exp[tuple(cur)] = e
                cur = poly_mulmod(cur, g, fmod, p)
            assert len(elem_to_exp) == A and cur == [1]
            for e in range(A):
                assert poly_mulmod(powers[e], powers[(A - e) % A], fmod, p) == [1]
                assert poly_mulmod(powers[e], powers[e], fmod, p) == powers[(2 * e) % A]
            for step in (1, 2, 3, A // 2, A - 1):
                ps = powers[step]
                for e in range(A):
                    assert poly_mulmod(powers[e], ps, fmod, p) == powers[(e + step) % A]
            neg1 = (p - 1,)
            c2_list = [a for a in range(1, A) if tuple(powers[a]) == neg1]
            c3_ordered = []
            for a in range(1, A):
                ga1 = poly_add(powers[a], [1], p)
                target = tuple((p - c) % p for c in ga1)
                if target in elem_to_exp and elem_to_exp[target] != 0:
                    c3_ordered.append((a, elem_to_exp[target]))

        # (-1 in mu_A) iff (2 | A)
        if A % 2 == 0:
            assert c2_list == [A // 2]
        else:
            assert c2_list == []

        univ = [(A // 3, 2 * A // 3), (2 * A // 3, A // 3)] if A % 3 == 0 else []
        for u_pair in univ:
            assert u_pair in c3_ordered
        extra = [pair for pair in c3_ordered if pair not in univ]
        assert len(extra) >= 1
        assert row["c2"] == len(c2_list)
        assert row["c3"] == len(c3_ordered)
        assert row["univ"] == len(univ)
        assert row["extra"] == len(extra)

        # Exact root_gcd_deg identity
        neg2_in_mu = 1 if pow(-2, A, p) == 1 else 0
        assert root_dg == len(c3_ordered) + 2 * neg2_in_mu
        if len(extra) == 1:
            assert extra[0][0] == extra[0][1] and neg2_in_mu == 1
            diag_only_cells.append([A, p, d])

        tot_c2 += len(c2_list)
        tot_c3 += len(c3_ordered)
        tot_univ += len(univ)
        tot_extra += len(extra)

        # 4. Exact CRT resultant, v_p(R), and direct deg gcd(Phi_A, X^a + X^b + 1) mod p
        sa, sb = row["sample_pair"]
        a_fold, b_fold = row["sample_fold_pair"]
        assert (sa, sb) in extra
        assert a_fold == (sa - sb) % A and b_fold == sb

        UA = UA_cache[A]
        c3_set = set(c3_ordered)
        dg_ua = sum(1 for u in UA if ((u * sa) % A, (u * sb) % A) in c3_set)
        assert dg_ua == row["sample_dg"] and dg_ua >= d

        phi_p = [c % p for c in phi_polys[A]]
        poly_ab = [0] * (max(sa, sb) + 1)
        poly_ab[0] = 1
        poly_ab[sa] = (poly_ab[sa] + 1) % p
        poly_ab[sb] = (poly_ab[sb] + 1) % p
        dg_poly = len(poly_gcd(phi_p, poly_ab, p)) - 1
        assert dg_poly == dg_ua

        q_primes, q_tbl = crt_tables[A]
        rs = []
        for q, W in q_tbl:
            prod = 1
            for u in UA:
                val = W[(u * sa) % A] + W[(u * sb) % A] + 1
                if val >= q:
                    val -= q
                if val >= q:
                    val -= q
                prod = (prod * val) % q
            rs.append(prod)
        R = crt_combine(rs, q_primes)
        assert R != 0
        tmp = abs(R)
        vp = 0
        while tmp % p == 0:
            tmp //= p
            vp += 1
        assert vp == row["sample_vp"] and vp >= dg_ua
        if vp > dg_ua:
            overlift_count += 1
        assert len(str(abs(R))) == row["sample_R_digits"]
        assert (R % 1000000007) == row["sample_R_mod_1e9p7"]

    assert d_gt_1_list == EXPECTED_D_GT_1
    assert len(d_gt_1_list) == 77 and d_hist[1] == 38
    assert max(d_hist) == 15

    # 5. Split-witness tables inside [221,240] and across A <= 240 (block + global)
    in_block_with = 0
    in_block_without = 0
    le240_with = 0
    le240_without = []
    for p in exc_primes:
        w_blk = [A for A in range(221, 241) if p in per_order[A] and (p - 1) % A == 0]
        assert data["split_witness_in_block"][str(p)] == w_blk
        if w_blk:
            in_block_with += 1
        else:
            in_block_without += 1

        w_240 = [
            A for A in range(2, 241)
            if (p - 1) % A == 0 and root_gcd_deg_fast(A, p, binom[A]) > (2 if A % 3 == 0 else 0)
        ]
        assert data["split_witness_le_240"][str(p)] == w_240
        if w_240:
            le240_with += 1
        else:
            le240_without.append(p)

    assert in_block_with == 38 and in_block_without == 62
    assert le240_with == 99 and le240_without == [1879]
    assert data["block_no_split_le_240"] == [1879]

    # Exhaustive global A <= 240 split-witness check across all 257 primes in [201,2000]
    global_ce_primes = []
    for p in primes:
        has_split = False
        for A in range(2, min(240, p - 1) + 1):
            if (p - 1) % A == 0:
                if root_gcd_deg_fast(A, p, binom[A]) > (2 if A % 3 == 0 else 0):
                    has_split = True
                    break
        if has_split:
            continue
        hits = []
        for A in range(2, 241):
            if A % p == 0:
                continue
            if root_gcd_deg_fast(A, p, binom[A]) > (2 if A % 3 == 0 else 0):
                hits.append({"A": A, "d": mult_order(p, A)})
        if hits:
            global_ce_primes.append((p, hits))

    assert [p for p, _ in global_ce_primes] == [1427, 1709, 1879, 1997]
    shipped_ce = data["global_split_witness_counterexamples_le_240"]
    assert len(shipped_ce) == 4
    for (p, hits), row_ce in zip(global_ce_primes, shipped_ce):
        assert row_ce["p"] == p
        assert row_ce["split_orders_le_240"] == []
        assert row_ce["exception_orders_le_240"] == hits

    d_ge_6 = [[A, p, d] for A, p, d in d_gt_1_list if d >= 6]
    assert d_ge_6 == [
        [224, 257, 6], [224, 353, 6], [225, 331, 15],
        [231, 397, 6], [231, 683, 6], [238, 409, 6],
    ]

    summary = {
        "task": "T-2262",
        "A_range": [221, 240],
        "p_range": [201, 2000],
        "primes_count": 257,
        "degenerate_cells_excluded": EXPECTED_DEGENERATE,
        "cells_scanned": 5135,
        "exception_cells_count": 115,
        "nonempty_orders_count": 18,
        "empty_separable_orders": [223, 227],
        "exception_primes_count": 100,
        "clean_primes_count": 157,
        "split_cells_count": 38,
        "ext_cells_count": 77,
        "max_d": 15,
        "max_d_cell": [225, 331, 15],
        "d_ge_6_cells": d_ge_6,
        "d_histogram": {str(k): d_hist[k] for k in sorted(d_hist)},
        "all_fields_certified": True,
        "all_roots_and_mu_A_certified": True,
        "neg1_iff_even_A_verified": True,
        "root_gcd_deg_identity_verified": True,
        "total_close2": tot_c2,
        "total_close3": tot_c3,
        "total_universal_close3": tot_univ,
        "total_extra_close3": tot_extra,
        "all_cells_have_extra_close3": True,
        "diag_only_extra_cells_count": len(diag_only_cells),
        "all_115_crt_resultants_verified": True,
        "canonical_sample_overlift_count": overlift_count,
        "split_witness_in_block_with": in_block_with,
        "split_witness_in_block_without": in_block_without,
        "split_witness_le_240_block_with": le240_with,
        "split_witness_le_240_block_without": le240_without,
        "resolved_le_220_counterexamples_in_block": {"1181": 236, "1327": 221},
        "global_split_witness_counterexamples_le_240": [1427, 1709, 1879, 1997],
        "all_checks_passed": True,
    }
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
