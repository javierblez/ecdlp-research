#!/usr/bin/env python3
"""Producer for T-2245: Control-prime atlas block A in [181,200] on primes 201..2000."""
import json
import math
import time
from pathlib import Path

t0 = time.time()

def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q: return True
        if n % q == 0: return False
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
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
    if n > 1: fac[n] = fac.get(n, 0) + 1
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
    if math.gcd(a, m) != 1: return None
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
    for i in range(len(a)): c[i] = (c[i] + a[i]) % mod
    for i in range(len(b)): c[i] = (c[i] + b[i]) % mod
    return poly_trim(c)

def poly_sub(a, b, mod):
    n = max(len(a), len(b))
    c = [0] * n
    for i in range(len(a)): c[i] = (c[i] + a[i]) % mod
    for i in range(len(b)): c[i] = (c[i] - b[i]) % mod
    return poly_trim(c)

def poly_mul(a, b, mod):
    if not a or not b: return []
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
    """Exact deg gcd(X^A - 1, (X+1)^A - (-1)^A) mod p using coprime power-of-2 splitting of X^A - 1."""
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
    # Split X^A - 1 into pairwise coprime factors by repeated halving: X^{2m}-1 = (X^m-1)(X^m+1)
    # Wait: even better, for A = 2^e * m (m odd), X^A - 1 = (X^m - 1) * prod_{j=0}^{e-1} (X^{2^j m} + 1)!
    total = 0
    m = A
    cur_g = g  # mod X^m - 1
    while m % 2 == 0:
        half = m // 2
        g_minus = [(cur_g[i] + cur_g[i + half]) % p for i in range(half)]
        g_plus  = [(cur_g[i] - cur_g[i + half]) % p for i in range(half)]
        # gcd(X^half + 1, g_plus)
        f_plus = [1] + [0] * (half - 1) + [1]
        total += len(poly_gcd(f_plus, g_plus, p)) - 1
        cur_g = g_minus
        m = half
    # Remaining odd part X^m - 1 = (X - 1)(X^{m-1} + ... + 1)
    if sum(cur_g) % p == 0:
        total += 1
        # Divide out (X - 1)? Or just compute gcd with X^m - 1 directly!
        f_m = [p - 1] + [0] * (m - 1) + [1]
        return total - 1 + (len(poly_gcd(f_m, cur_g, p)) - 1)
    else:
        f_m = [p - 1] + [0] * (m - 1) + [1]
        return total + (len(poly_gcd(f_m, cur_g, p)) - 1)

def is_irreducible_rabin(f, p):
    d = len(f) - 1
    if d <= 0 or f[-1] % p != 1: return False
    x_pd = [0, 1]
    for _ in range(d):
        x_pd = poly_powmod(x_pd, p, f, p)
    if x_pd != [0, 1]: return False
    for q in prime_factors(d):
        m = d // q
        x_pm = [0, 1]
        for _ in range(m):
            x_pm = poly_powmod(x_pm, p, f, p)
        if len(poly_gcd(poly_sub(x_pm, [0, 1], p), f, p)) > 1:
            return False
    return True

def find_irred_poly(p, d):
    for c0 in range(1, p):
        f = [0] * (d + 1); f[d] = 1; f[0] = c0
        if is_irreducible_rabin(f, p): return f
    for c1 in range(1, p):
        for c0 in range(1, p):
            f = [0] * (d + 1); f[d] = 1; f[1] = c1; f[0] = c0
            if is_irreducible_rabin(f, p): return f
    for c2 in range(1, p):
        for c1 in range(p):
            for c0 in range(1, p):
                f = [0] * (d + 1); f[d] = 1; f[2] = c2; f[1] = c1; f[0] = c0
                if is_irreducible_rabin(f, p): return f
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
        if not cand: continue
        g = poly_powmod(cand, cofac, fmod, p)
        if g == [1] or not g: continue
        if poly_powmod(g, A, fmod, p) != [1]: continue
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
    for m in moduli: M *= m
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

# Precompute binomial rows for A in [181, 200]
binom = {}
for A in range(181, 201):
    row = [1] * (A + 1)
    for k in range(1, A + 1):
        row[k] = row[k - 1] * (A - k + 1) // k
    binom[A] = row

t_scan = time.time()
per_order = {}
exc_cells_raw = []
for A in range(181, 201):
    brow = binom[A]
    univ = 2 if A % 3 == 0 else 0
    ps = []
    for p in primes:
        dg = root_gcd_deg_fast(A, p, brow)
        if dg > univ:
            ps.append(p)
            exc_cells_raw.append((A, p, dg))
    per_order[str(A)] = ps
scan_s = time.time() - t_scan
print(f"Split-halving scan [181,200]x257: {len(exc_cells_raw)} cells in {scan_s:.2f}s")

exc_primes = sorted(set(p for _, p, _ in exc_cells_raw))
clean_primes = [p for p in primes if p not in set(exc_primes)]
assert len(exc_cells_raw) == 112 and len(exc_primes) == 98 and len(clean_primes) == 159

# Precompute CRT prime tables per A in [181, 200] (only for nonempty orders)
crt_cache = {}
UA_cache = {}
for A in range(181, 201):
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
            if val >= q: val -= q
            if val >= q: val -= q
            prod = (prod * val) % q
        rs.append(prod)
    return crt_combine(rs, q_primes)

# Certify all 112 exception cells + compute canonical extra pair CRT resultant/v_p/dg!
t_cert = time.time()
cell_rows = []
overlift_samples = []
for A, p, root_dg in exc_cells_raw:
    d = mult_order(p, A)
    fmod = None if d == 1 else find_irred_poly(p, d)
    g = find_prim_root(p, d, fmod, A)

    # Build mu_A and enumerate close2, close3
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

    univ = [(A // 3, 2 * A // 3), (2 * A // 3, A // 3)] if A % 3 == 0 else []
    extra = [pair for pair in c3_ordered if pair not in univ]
    assert len(extra) >= 1

    # Canonical sample extra pair: pick min(extra) and compute exact dg (U_A root count) + exact CRT R and v_p(R)!
    sa, sb = extra[0]
    UA = UA_cache[A]
    c3_set = set(c3_ordered)
    sample_dg = sum(1 for u in UA if ((u * sa) % A, (u * sb) % A) in c3_set)
    assert sample_dg >= d  # because g and its d Frobenius conjugates are all roots!
    R_sample = crt_res(A, sa, sb)
    assert R_sample != 0
    tmp = abs(R_sample)
    v_p = 0
    while tmp % p == 0:
        tmp //= p
        v_p += 1
    assert v_p >= sample_dg
    if v_p > sample_dg:
        overlift_samples.append((A, p, d, (sa, sb), sample_dg, v_p))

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
        "sample_dg": sample_dg,
        "sample_vp": v_p,
        "sample_R_digits": len(str(abs(R_sample))),
        "sample_R_mod_1e9p7": R_sample % 1000000007,
    })

print(f"Certified 112 cells + exact CRT resultants in {time.time() - t_cert:.2f}s")
print(f"Sample over-lifts among canonical pairs: {overlift_samples}")

# Split-witness tables inside [181, 200] and across A <= 200
split_in_block = {}
split_le_200 = {}
for p in exc_primes:
    split_in_block[str(p)] = [A for A in range(181, 201) if p in per_order[str(A)] and (p - 1) % A == 0]
    wits = []
    for A in range(2, 201):
        if (p - 1) % A == 0:
            if root_gcd_deg_fast(A, p) > (2 if A % 3 == 0 else 0):
                wits.append(A)
    split_le_200[str(p)] = wits

# Global counterexamples across ALL 257 primes in [201, 2000] and ALL A in [2, 200]
global_ce = []
for p in (1181, 1427):
    wits = [A for A in range(2, 201) if (p - 1) % A == 0 and root_gcd_deg_fast(A, p) > (2 if A % 3 == 0 else 0)]
    hits = [A for A in range(2, 201) if root_gcd_deg_fast(A, p) > (2 if A % 3 == 0 else 0)]
    assert wits == [] and len(hits) >= 1
    global_ce.append({
        "p": p,
        "p_minus_1_factors": factorize(p - 1),
        "split_orders_le_200": wits,
        "exception_orders_le_200": [{"A": A, "d": mult_order(p, A)} for A in hits],
    })

out = {
    "task": "T-2245",
    "A_range": [181, 200],
    "p_range": [201, 2000],
    "primes_count": len(primes),
    "cells_scanned": 20 * len(primes),
    "per_order_exceptions": per_order,
    "exception_primes": exc_primes,
    "clean_primes": clean_primes,
    "cells": cell_rows,
    "split_witness_in_block": split_in_block,
    "split_witness_le_200": split_le_200,
    "global_split_witness_counterexamples_le_200": global_ce,
    "crt_primes_by_A": {str(A): crt_cache[A][0] for A in sorted(crt_cache)},
}

out_path = Path("/home/rou/src/ecdlp/work/t2245/t2245_rows.json")
out_path.write_text(json.dumps(out, separators=(",", ":")))
print(f"Wrote {out_path} ({out_path.stat().st_size} bytes) in total {time.time() - t0:.2f}s")
