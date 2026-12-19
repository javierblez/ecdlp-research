#!/usr/bin/env python3
"""Fresh deterministic stdlib-only producer for T-2262:
Control-prime atlas block A in [221, 240] on primes p in [201, 2000],
excluding the five degenerate p|A cells (223,223), (227,227), (229,229), (233,233), (239,239).
"""
import json
import math
import time
from pathlib import Path

t0 = time.time()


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


def find_irred_poly(p, d):
    for c0 in range(1, p):
        f = [0] * (d + 1)
        f[d] = 1
        f[0] = c0
        if is_irreducible_rabin(f, p):
            return f
    for c1 in range(1, p):
        for c0 in range(1, p):
            f = [0] * (d + 1)
            f[d] = 1
            f[1] = c1
            f[0] = c0
            if is_irreducible_rabin(f, p):
                return f
    for c2 in range(1, p):
        for c1 in range(p):
            for c0 in range(1, p):
                f = [0] * (d + 1)
                f[d] = 1
                f[2] = c2
                f[1] = c1
                f[0] = c0
                if is_irreducible_rabin(f, p):
                    return f
    raise RuntimeError(f"No irred poly for p={p}, d={d}")


def find_prim_root(p, d, fmod, A):
    order = p**d - 1
    assert order % A == 0
    cofac = order // A
    pfs = prime_factors(A)
    if d == 1:
        for base in range(2, p):
            g = pow(base, cofac, p)
            if g != 1 and all(pow(g, A // q, p) != 1 for q in pfs):
                return [g]
        raise RuntimeError("no root d=1")

    def cands():
        for c0 in range(p):
            yield [c0, 1]
        for c1 in range(1, p):
            for c0 in range(p):
                yield [c0, c1]
        for c2 in range(1, p):
            for c1 in range(p):
                for c0 in range(p):
                    yield [c0, c1, c2]

    for cand in cands():
        cand = poly_trim(cand)
        if not cand:
            continue
        g = poly_powmod(cand, cofac, fmod, p)
        if g == [1] or not g:
            continue
        if poly_powmod(g, A, fmod, p) != [1]:
            continue
        if all(poly_powmod(g, A // q, fmod, p) != [1] for q in pfs):
            return g
    raise RuntimeError(f"no root for A={A}, p={p}, d={d}")


def find_splitting_primes(A, bound_bits):
    start_k = (1 << 59) // A
    primes_q = []
    prod_bits = 0
    k = start_k
    while prod_bits <= bound_bits + 4:
        q = k * A + 1
        if is_prime(q):
            primes_q.append(q)
            prod_bits += q.bit_length() - 1
        k += 1
    return primes_q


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


primes = [p for p in range(201, 2001) if is_prime(p)]
assert len(primes) == 257

# Precompute binomial rows for A in [2, 240]
binom = {}
for A in range(2, 241):
    row = [1] * (A + 1)
    for k in range(1, A + 1):
        row[k] = row[k - 1] * (A - k + 1) // k
    binom[A] = row

# Identify degenerate p|A cells in [221,240] x [201,2000]
degenerate_cells = [[A, p] for A in range(221, 241) for p in primes if A % p == 0]
print("Degenerate cells excluded:", degenerate_cells)
assert degenerate_cells == [[223, 223], [227, 227], [229, 229], [233, 233], [239, 239]]

# Scan all 5,135 nondegenerate cells
t_scan = time.time()
per_order = {}
exc_cells_raw = []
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
            exc_cells_raw.append((A, p, dg))
    per_order[str(A)] = ps
scan_s = time.time() - t_scan
assert cells_scanned == 5135
print(f"Split-halving scan [221,240]x257-5 ({cells_scanned} cells): {len(exc_cells_raw)} exc cells in {scan_s:.2f}s")

exc_primes = sorted(set(p for _, p, _ in exc_cells_raw))
clean_primes = [p for p in primes if p not in set(exc_primes)]
print(f"exc_cells={len(exc_cells_raw)}, exc_primes={len(exc_primes)}, clean_primes={len(clean_primes)}")
print("Empty separable orders:", [A for A in range(221, 241) if not per_order[str(A)]])
for A in range(221, 241):
    print(f"  {A}: {per_order[str(A)]}")

# Precompute CRT prime tables per nonempty A in [221, 240]
crt_cache = {}
UA_cache = {}
for A in range(221, 241):
    if not per_order[str(A)]:
        continue
    phi = euler_phi(A)
    UA_cache[A] = [u for u in range(1, A) if math.gcd(u, A) == 1]
    bound_bits = int(math.ceil(phi * math.log2(3))) + 2
    q_primes = find_splitting_primes(A, bound_bits)
    q_tables = []
    for q in q_primes:
        w = find_prim_Ath_root_mod_q(q, A)
        W = [1] * A
        for i in range(1, A):
            W[i] = (W[i - 1] * w) % q
        q_tables.append((q, W))
    crt_cache[A] = (q_primes, q_tables)


def crt_res(A, a, b):
    q_primes, q_tables = crt_cache[A]
    UA = UA_cache[A]
    rs = []
    for q, W in q_tables:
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


# Certify all exception cells + compute canonical extra pair CRT resultant/v_p/dg
t_cert = time.time()
cell_rows = []
overlift_samples = []
diag_pairs_cells = []
d_gt_1_list = []
for A, p, root_dg in exc_cells_raw:
    d = mult_order(p, A)
    if d > 1:
        d_gt_1_list.append((A, p, d))
    fmod = None if d == 1 else find_irred_poly(p, d)
    g = find_prim_root(p, d, fmod, A)

    powers = [None] * A
    elem_to_exp = {}
    if d == 1:
        gv = g[0]
        cur = 1
        for e in range(A):
            powers[e] = cur
            elem_to_exp[cur] = e
            cur = (cur * gv) % p
        assert len(elem_to_exp) == A and cur == 1
        c2_list = [a for a in range(1, A) if powers[a] == p - 1]
        c3_ordered = []
        for a in range(1, A):
            target = (-powers[a] - 1) % p
            if target in elem_to_exp and elem_to_exp[target] != 0:
                c3_ordered.append((a, elem_to_exp[target]))
    else:
        cur = [1]
        for e in range(A):
            powers[e] = cur
            elem_to_exp[tuple(cur)] = e
            cur = poly_mulmod(cur, g, fmod, p)
        assert len(elem_to_exp) == A and cur == [1]
        neg1 = (p - 1,)
        c2_list = [a for a in range(1, A) if tuple(powers[a]) == neg1]
        c3_ordered = []
        for a in range(1, A):
            ga1 = poly_add(powers[a], [1], p)
            target = tuple((p - c) % p for c in ga1)
            if target in elem_to_exp and elem_to_exp[target] != 0:
                c3_ordered.append((a, elem_to_exp[target]))

    assert (len(c2_list) == 1) == (A % 2 == 0)
    if A % 2 == 0:
        assert c2_list == [A // 2]
    univ = [(A // 3, 2 * A // 3), (2 * A // 3, A // 3)] if A % 3 == 0 else []
    extra = [pair for pair in c3_ordered if pair not in univ]
    assert len(extra) >= 1
    diag = [pair for pair in extra if pair[0] == pair[1]]
    if diag:
        diag_pairs_cells.append((A, p, d, diag))

    non_diag_extra = [pair for pair in extra if pair[0] != pair[1]]
    sa, sb = non_diag_extra[0] if non_diag_extra else extra[0]
    a_fold, b_fold = (sa - sb) % A, sb
    UA = UA_cache[A]
    c3_set = set(c3_ordered)
    sample_dg = sum(1 for u in UA if ((u * sa) % A, (u * sb) % A) in c3_set)
    assert sample_dg >= d
    R_sample = crt_res(A, sa, sb)
    assert R_sample != 0
    tmp = abs(R_sample)
    v_p = 0
    while tmp % p == 0:
        tmp //= p
        v_p += 1
    assert v_p >= sample_dg
    if v_p > sample_dg:
        overlift_samples.append((A, p, d, [sa, sb], sample_dg, v_p))

    cell_rows.append({
        "A": A,
        "p": p,
        "d": d,
        "root_gcd_deg": root_dg,
        "modulus": fmod,
        "g": g,
        "c2": len(c2_list),
        "c3": len(c3_ordered),
        "univ": len(univ),
        "extra": len(extra),
        "sample_pair": [sa, sb],
        "sample_fold_pair": [a_fold, b_fold],
        "sample_dg": sample_dg,
        "sample_vp": v_p,
        "sample_R_digits": len(str(abs(R_sample))),
        "sample_R_mod_1e9p7": R_sample % 1000000007,
    })

print(f"Certified {len(cell_rows)} cells + exact CRT resultants in {time.time() - t_cert:.2f}s")
print(f"d > 1 count: {len(d_gt_1_list)}, d == 1 count: {len(cell_rows) - len(d_gt_1_list)}")
print(f"Diagonal (a==b) extra pairs found in {len(diag_pairs_cells)} cells: {diag_pairs_cells}")
print(f"Sample over-lifts (v_p > sample_dg) among canonical pairs: {overlift_samples}")
for r in cell_rows:
    if r["d"] >= 6:
        print(f"  d>=6 cell: (A={r['A']}, p={r['p']}, d={r['d']}), mod={r['modulus']}, g={r['g']}, c3={r['c3']}, extra={r['extra']}, sample=({r['sample_pair']}, dg={r['sample_dg']}, vp={r['sample_vp']})")

# Split-witness tables inside [221, 240] and across A <= 240 for all 100 block exception primes
t_sw = time.time()
split_in_block = {}
split_le_240 = {}
for p in exc_primes:
    split_in_block[str(p)] = [A for A in range(221, 241) if p in per_order[str(A)] and (p - 1) % A == 0]
    wits = []
    for A in range(2, 241):
        if (p - 1) % A == 0:
            if root_gcd_deg_fast(A, p, binom[A]) > (2 if A % 3 == 0 else 0):
                wits.append(A)
    split_le_240[str(p)] = wits

block_split_primes = [p for p in exc_primes if split_in_block[str(p)]]
block_nosplit_primes = [p for p in exc_primes if not split_in_block[str(p)]]
le240_split_primes = [p for p in exc_primes if split_le_240[str(p)]]
le240_nosplit_primes = [p for p in exc_primes if not split_le_240[str(p)]]
print(f"Block split-witness ({time.time() - t_sw:.2f}s): {len(block_split_primes)} have split inside [221,240], {len(block_nosplit_primes)} do not")
print(f"A<=240 split-witness (100 block exc primes): {len(le240_split_primes)} have split, {len(le240_nosplit_primes)} do not: {le240_nosplit_primes}")

# Global counterexamples across ALL 257 primes in [201, 2000] and ALL nondegenerate A in [2, 240]
t_glob = time.time()
all_split_le_240 = {}
for p in primes:
    wits = []
    for A in range(2, min(240, p - 1) + 1):
        if (p - 1) % A == 0:
            if root_gcd_deg_fast(A, p, binom[A]) > (2 if A % 3 == 0 else 0):
                wits.append(A)
    all_split_le_240[p] = wits

global_ce = []
for p in primes:
    if all_split_le_240[p]:
        continue
    hits = []
    for A in range(2, 241):
        if A % p == 0:
            continue
        if root_gcd_deg_fast(A, p, binom[A]) > (2 if A % 3 == 0 else 0):
            hits.append({"A": A, "d": mult_order(p, A)})
    if hits:
        global_ce.append({
            "p": p,
            "in_block_221_240": p in set(exc_primes),
            "p_minus_1_factors": factorize(p - 1),
            "split_orders_le_240": [],
            "exception_orders_le_240": hits,
        })

print(f"Global A<=240 counterexamples ({len(global_ce)}) verified in {time.time() - t_glob:.2f}s:")
for ce in global_ce:
    print(" ", ce)

d_hist = {}
for r in cell_rows:
    d_hist[str(r["d"])] = d_hist.get(str(r["d"]), 0) + 1

out = {
    "task": "T-2262",
    "A_range": [221, 240],
    "p_range": [201, 2000],
    "primes_count": len(primes),
    "degenerate_cells_excluded": degenerate_cells,
    "cells_scanned": cells_scanned,
    "per_order_exceptions": per_order,
    "exception_primes": exc_primes,
    "clean_primes": clean_primes,
    "cells": cell_rows,
    "split_witness_in_block": split_in_block,
    "split_witness_le_240": split_le_240,
    "block_no_split_le_240": le240_nosplit_primes,
    "global_split_witness_counterexamples_le_240": global_ce,
    "crt_primes_by_A": {str(A): crt_cache[A][0] for A in sorted(crt_cache)},
}

out_path = Path(__file__).resolve().parent / "t2262_rows.json"
out_path.write_text(json.dumps(out, separators=(",", ":")))
print(f"Wrote {out_path} ({out_path.stat().st_size} bytes) in total {time.time() - t0:.2f}s")
print(f"d_hist: {d_hist}")
print(f"Totals: c2={sum(r['c2'] for r in cell_rows)}, c3={sum(r['c3'] for r in cell_rows)}, univ={sum(r['univ'] for r in cell_rows)}, extra={sum(r['extra'] for r in cell_rows)}")
