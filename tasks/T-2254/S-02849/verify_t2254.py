#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2254 (Control-prime atlas block A in [201,220], p in [201,2000]).

Independently rechecks from shipped t2254_rows.json:
  1. Complete fresh deterministic root-GCD scan across all 20 orders A in [201,220]
     x 257 primes p in [201,2000], explicitly excluding ONLY the sole degenerate
     p|A cell (211,211) (5,139 nondegenerate cells scanned): confirms
     deg gcd(X^A - 1, (X+1)^A - (-1)^A) mod p > 2*[3|A] yields exactly 112
     exception cells across 19 nonempty orders (A=211 empty among separable cells),
     99 distinct exception primes, 158 clean primes, exact per-order exception sets,
     and the exact 69 extension-field cells (d > 1) including d=10 at (209,457),
     d=9 at (216,241), and d=6 at (208,257), (210,271).
  2. Field and group certification for all 112 exception cells: F_p for all 43
     split cells, Rabin-tested monic irreducible moduli F_{p^d} for all 69 d>1
     cells, explicit primitive A-th root g, full group mu_A (|mu_A|=A, powers,
     inverses, direct multiplication closure), and (-1 in mu_A) iff (2 | A).
  3. Complete close2/close3 census across all 112 exception cells: universal pair
     separation iff 3 | A, extra counts, total close2/close3/univ/extra sums,
     confirmation that every exception cell has extra >= 1, and exact identity
     root_gcd_deg == c3 + 2*[(-2)^A == 1 mod p].
  4. Exact CRT resultant R = Res(Phi_A, X^a + X^b + 1) = Res(Phi_A, f_{a_fold,b_fold}),
     v_p(R), and direct deg gcd(Phi_A, X^a + X^b + 1) mod p == sample_dg check on
     a canonical non-universal extra pair for ALL 112 exception cells (CRT prime
     product M > 2 * 3^phi(A)).
  5. Complete split-witness verification inside [201,220] (43 primes with split
     witness, 56 without) and across A <= 220 for all 99 block exception primes
     (95 with split witness, 4 without: 1327, 1427, 1709, 1997), plus exhaustive
     verification across all 257 primes in [201,2000] and all nondegenerate A in
     [2,220] that the exact set of global split-witness counterexamples through
     A <= 220 is {1181, 1327, 1427, 1709, 1997}.

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
from pathlib import Path

EXPECTED_PER_ORDER = {
    201: [269, 1609],
    202: [607, 809, 1213],
    203: [463],
    204: [239, 307, 409, 577, 613, 883, 919, 953, 1021, 1429, 1597, 1871],
    205: [821, 1231],
    206: [619, 1031, 1237],
    207: [277, 691, 829, 967, 1657, 1933],
    208: [233, 257, 313, 521, 677, 937, 1249, 1301, 1327, 1613, 1873],
    209: [419, 457, 683],
    210: [211, 251, 271, 281, 331, 337, 349, 379, 421, 449, 463, 547, 631, 701, 911, 1051, 1301, 1471, 1709],
    211: [],
    212: [743, 953, 1061, 1697],
    213: [569, 853, 1279],
    214: [643, 857, 1499],
    215: [431, 1291, 1721],
    216: [241, 269, 271, 379, 433, 487, 541, 757, 811, 919, 937, 1009, 1297, 1873, 1997],
    217: [373, 1303, 1427],
    218: [1091],
    219: [283, 293, 373, 439, 877, 1607, 1753],
    220: [331, 353, 397, 617, 661, 683, 881, 991, 1013, 1321, 1871],
}

EXPECTED_D_GT_1 = [
    (201, 269, 2), (203, 463, 2),
    (204, 239, 2), (204, 307, 2), (204, 577, 2), (204, 883, 2),
    (204, 919, 2), (204, 953, 2), (204, 1597, 2), (204, 1871, 2),
    (207, 277, 3), (207, 691, 3), (207, 967, 3), (207, 1933, 3),
    (208, 233, 2), (208, 257, 6), (208, 313, 2), (208, 521, 2),
    (208, 677, 4), (208, 937, 2), (208, 1301, 4), (208, 1327, 2), (208, 1613, 4),
    (209, 457, 10), (209, 683, 2),
    (210, 251, 2), (210, 271, 6), (210, 281, 2), (210, 331, 3), (210, 337, 4),
    (210, 349, 2), (210, 379, 2), (210, 449, 2), (210, 463, 4), (210, 547, 4),
    (210, 701, 2), (210, 911, 2), (210, 1301, 2), (210, 1709, 2),
    (212, 743, 2), (212, 953, 2), (213, 569, 2),
    (216, 241, 9), (216, 269, 2), (216, 271, 2), (216, 379, 2), (216, 487, 2),
    (216, 541, 2), (216, 757, 2), (216, 811, 2), (216, 919, 2), (216, 937, 3),
    (216, 1009, 3), (216, 1873, 3), (216, 1997, 2),
    (217, 373, 3), (217, 1427, 2),
    (219, 283, 3), (219, 293, 2), (219, 373, 3), (219, 1607, 2),
    (220, 331, 2), (220, 353, 4), (220, 397, 4), (220, 617, 4), (220, 683, 4),
    (220, 991, 2), (220, 1013, 4), (220, 1871, 2),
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
    rows_path = Path(__file__).resolve().parent / "t2254_rows.json"
    data = json.loads(rows_path.read_text())

    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257 and data["primes_count"] == 257

    # Precompute exact binomial rows for A in [2, 220]
    binom = {}
    for A in range(2, 221):
        row = [1] * (A + 1)
        for k in range(1, A + 1):
            row[k] = row[k - 1] * (A - k + 1) // k
        binom[A] = row

    # 1. Degenerate cell check + full 5,139-cell root-GCD scan
    degen = [[A, p] for A in range(201, 221) for p in primes if A % p == 0]
    assert degen == [[211, 211]] and data["degenerate_cells_excluded"] == [[211, 211]]

    per_order = {}
    exc_cells = []
    cells_scanned = 0
    for A in range(201, 221):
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

    assert cells_scanned == 5139 and data["cells_scanned"] == 5139
    assert per_order == EXPECTED_PER_ORDER
    for A in range(201, 221):
        assert data["per_order_exceptions"][str(A)] == per_order[A]

    # Cross-check direct unsplit root_gcd_deg on all 112 exception cells + sample of A=211 clean cells
    for A, p, dg in exc_cells:
        assert root_gcd_deg_direct(A, p, binom[A]) == dg
    for p in primes[:10]:
        if p != 211:
            assert root_gcd_deg_direct(211, p, binom[211]) == 0

    exc_primes = sorted(set(p for _, p, _ in exc_cells))
    clean_primes = [p for p in primes if p not in set(exc_primes)]
    assert len(exc_cells) == 112
    assert len(exc_primes) == 99 and data["exception_primes"] == exc_primes
    assert len(clean_primes) == 158 and data["clean_primes"] == clean_primes
    assert sum(1 for A in range(201, 221) if per_order[A]) == 19
    assert per_order[211] == []

    # 2 & 3. Certify all 112 exception cells: fields, primitive roots, mu_A closure/inverses, close2/close3
    shipped_cells = data["cells"]
    assert len(shipped_cells) == 112
    d_gt_1_list = []
    d_hist = {}
    tot_c2 = 0
    tot_c3 = 0
    tot_univ = 0
    tot_extra = 0
    diag_only_cells = []

    # Prepare CRT tables and Phi_A(X) for all 19 nonempty orders
    crt_tables = {}
    phi_polys = {}
    UA_cache = {}
    for A in range(201, 221):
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
            # Full inverses and direct multiplication closure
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
            # Full inverses and direct multiplication closure across generator, steps, and diagonal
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

        # Direct polynomial gcd(Phi_A, X^a + X^b + 1) mod p check
        phi_p = [c % p for c in phi_polys[A]]
        poly_ab = [0] * (max(sa, sb) + 1)
        poly_ab[0] = 1
        poly_ab[sa] = (poly_ab[sa] + 1) % p
        poly_ab[sb] = (poly_ab[sb] + 1) % p
        dg_poly = len(poly_gcd(phi_p, poly_ab, p)) - 1
        assert dg_poly == dg_ua

        # Exact CRT resultant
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
    assert len(d_gt_1_list) == 69 and d_hist[1] == 43
    assert max(d_hist) == 10

    # 5. Split-witness tables inside [201,220] and across A <= 220 (block + global)
    in_block_with = 0
    in_block_without = 0
    le220_with = 0
    le220_without = []
    for p in exc_primes:
        w_blk = [A for A in range(201, 221) if p in per_order[A] and (p - 1) % A == 0]
        assert data["split_witness_in_block"][str(p)] == w_blk
        if w_blk:
            in_block_with += 1
        else:
            in_block_without += 1

        w_220 = [
            A for A in range(2, 221)
            if (p - 1) % A == 0 and root_gcd_deg_fast(A, p, binom[A]) > (2 if A % 3 == 0 else 0)
        ]
        assert data["split_witness_le_220"][str(p)] == w_220
        if w_220:
            le220_with += 1
        else:
            le220_without.append(p)

    assert in_block_with == 43 and in_block_without == 56
    assert le220_with == 95 and le220_without == [1327, 1427, 1709, 1997]
    assert data["block_no_split_le_220"] == [1327, 1427, 1709, 1997]

    # Exhaustive global A <= 220 split-witness check across all 257 primes in [201,2000]
    global_ce_primes = []
    for p in primes:
        has_split = False
        for A in range(2, min(220, p - 1) + 1):
            if (p - 1) % A == 0:
                if root_gcd_deg_fast(A, p, binom[A]) > (2 if A % 3 == 0 else 0):
                    has_split = True
                    break
        if has_split:
            continue
        hits = []
        for A in range(2, 221):
            if A % p == 0:
                continue
            if root_gcd_deg_fast(A, p, binom[A]) > (2 if A % 3 == 0 else 0):
                hits.append({"A": A, "d": mult_order(p, A)})
        if hits:
            global_ce_primes.append((p, hits))

    assert [p for p, _ in global_ce_primes] == [1181, 1327, 1427, 1709, 1997]
    shipped_ce = data["global_split_witness_counterexamples_le_220"]
    assert len(shipped_ce) == 5
    for (p, hits), row_ce in zip(global_ce_primes, shipped_ce):
        assert row_ce["p"] == p
        assert row_ce["split_orders_le_220"] == []
        assert row_ce["exception_orders_le_220"] == hits

    summary = {
        "task": "T-2254",
        "A_range": [201, 220],
        "p_range": [201, 2000],
        "primes_count": 257,
        "degenerate_cells_excluded": [[211, 211]],
        "cells_scanned": 5139,
        "exception_cells_count": 112,
        "nonempty_orders_count": 19,
        "empty_separable_orders": [211],
        "exception_primes_count": 99,
        "clean_primes_count": 158,
        "split_cells_count": 43,
        "ext_cells_count": 69,
        "max_d": 10,
        "max_d_cell": [209, 457, 10],
        "d_ge_6_cells": [[208, 257, 6], [209, 457, 10], [210, 271, 6], [216, 241, 9]],
        "d_histogram": {str(k): d_hist[k] for k in sorted(d_hist)},
        "p683_block_cells": [[209, 683, 2], [220, 683, 4]],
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
        "all_112_crt_resultants_verified": True,
        "canonical_sample_overlift_count": overlift_count,
        "split_witness_in_block_with": in_block_with,
        "split_witness_in_block_without": in_block_without,
        "split_witness_le_220_block_with": le220_with,
        "split_witness_le_220_block_without": le220_without,
        "global_split_witness_counterexamples_le_220": [1181, 1327, 1427, 1709, 1997],
        "all_checks_passed": True,
    }
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
