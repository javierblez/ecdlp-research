#!/usr/bin/env python3
"""Producer for T-2248 (p=71, A=504k, k=1..4): generates t2248_rows.json."""
import json
import math
from pathlib import Path

P = 71
KS = [1, 2, 3, 4]
AS = [504 * k for k in KS]
AUX_Q = 8423927
BASE_R = (2**6) * (71**4) * (AUX_Q**2)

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
        shift = len(a) - 1 - dm
        if coeff:
            for i in range(dm):
                a[shift + i] = (a[shift + i] - coeff * m[i]) % mod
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
        g = poly_gcd(poly_sub(x_pm, [0, 1], p), f, p)
        if len(g) > 1:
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
    raise RuntimeError(f"No irred poly for p={p}, d={d}")

def find_primitive_Ath_root(p, d, fmod, A):
    order = p**d - 1
    assert order % A == 0
    cofac = order // A
    pfs = prime_factors(A)
    def candidates():
        for c0 in range(p):
            yield [c0, 1] if d > 1 else [c0]
        if d >= 2:
            for c1 in range(1, p):
                for c0 in range(p):
                    yield [c0, c1]
            for c2 in range(1, p):
                for c1 in range(p):
                    for c0 in range(p):
                        yield [c0, c1, c2]
    for cand in candidates():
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
    raise RuntimeError(f"No primitive {A}-th root")

def hensel_lift_root(g, A, fmod, p, target_pow):
    cur = list(g)
    m = 1
    while m < target_pow:
        next_m = min(2 * m, target_pow)
        mod = p ** next_m
        gA = poly_powmod(cur, A, fmod, mod)
        delta = poly_sub(gA, [1], mod)
        invA = pow(A, -1, mod)
        corr = poly_mulmod(cur, delta, fmod, mod)
        corr = [(c * invA) % mod for c in corr]
        cur = poly_sub(cur, corr, mod)
        assert poly_powmod(cur, A, fmod, mod) == [1]
        m = next_m
    return cur

def poly_val_p(poly, p, max_e):
    if not poly:
        return max_e
    v = max_e
    for c in poly:
        if c == 0:
            continue
        e = 0
        x = c
        while x % p == 0 and e < max_e:
            x //= p
            e += 1
        if e < v:
            v = e
    return v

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

def find_splitting_primes(A, bound_bits):
    start_k = (1 << 59) // A
    primes = []
    prod_bits = 0
    k = start_k
    while prod_bits <= bound_bits + 4:
        q = k * A + 1
        if is_prime(q):
            primes.append(q)
            prod_bits += q.bit_length() - 1
        k += 1
    return primes

def find_prim_Ath_root_mod_q(q, A):
    pfs = prime_factors(A)
    cofac = (q - 1) // A
    for base in range(2, q):
        w = pow(base, cofac, q)
        if w == 1:
            continue
        if all(pow(w, A // pf, q) != 1 for pf in pfs):
            return w
    raise RuntimeError("no root")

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

def cyclotomic_poly_mod(n, mod):
    # Compute Phi_n(x) mod mod using Mobius inversion over divisors
    divs = [d for d in range(1, n + 1) if n % d == 0]
    def mobius(m):
        fac = factorize(m)
        for e in fac.values():
            if e > 1:
                return 0
        return -1 if len(fac) % 2 else 1
    num = [1]
    den = [1]
    for d in divs:
        mu = mobius(n // d)
        if mu == 0:
            continue
        # multiply by (x^d - 1)
        poly = [0] * (d + 1)
        poly[0] = mod - 1
        poly[d] = 1
        if mu == 1:
            num = poly_mul(num, poly, mod)
        else:
            den = poly_mul(den, poly, mod)
    # exact division num / den in F_mod[x]
    rem = list(num)
    dd = len(den) - 1
    inv_lc = pow(den[-1], -1, mod)
    q = [0] * (len(rem) - dd)
    while len(rem) - 1 >= dd:
        coeff = (rem[-1] * inv_lc) % mod
        sh = len(rem) - 1 - dd
        q[sh] = coeff
        for i in range(dd):
            rem[sh + i] = (rem[sh + i] - coeff * den[i]) % mod
        rem.pop()
        poly_trim(rem)
    assert not rem
    return poly_trim(q)

# Quick check of auxiliary factors at p=2 and q=8423927 for base (71, 504), rep=(1, 71)
phi504_mod2 = cyclotomic_poly_mod(504, 2)
f1_71_mod2 = [0] * 72
f1_71_mod2[0] = 1; f1_71_mod2[1] = 1; f1_71_mod2[71] = 1
g_mod2 = poly_gcd(phi504_mod2, f1_71_mod2, 2)
print(f"mod 2: deg Phi_504={len(phi504_mod2)-1}, deg gcd(Phi_504, t^71+t+1)={len(g_mod2)-1}")
# Note: Phi_504(t) = Phi_63(t)^4 mod 2! Check deg gcd(Phi_63, t^71+t+1) mod 2!
phi63_mod2 = cyclotomic_poly_mod(63, 2)
g63_mod2 = poly_gcd(phi63_mod2, f1_71_mod2, 2)
print(f"mod 2: deg gcd(Phi_63, t^71+t+1)={len(g63_mod2)-1}, gcd={g63_mod2}")

# Check AUX_Q = 8423927
print(f"AUX_Q={AUX_Q}, prime={is_prime(AUX_Q)}, ord_504(AUX_Q)={mult_order(AUX_Q, 504)}")
phi504_modQ = cyclotomic_poly_mod(504, AUX_Q)
f1_71_modQ = [0] * 72
f1_71_modQ[0] = 1; f1_71_modQ[1] = 1; f1_71_modQ[71] = 1
g_modQ = poly_gcd(phi504_modQ, f1_71_modQ, AUX_Q)
print(f"mod {AUX_Q}: deg gcd(Phi_504, t^71+t+1)={len(g_modQ)-1}, gcd={g_modQ}")

# Build full compact rows artifact
moduli_by_d = {}
for d in sorted(set(mult_order(P, A) for A in AS)):
    moduli_by_d[d] = find_irred_poly(P, d)

cells = []
for k, A in zip(KS, AS):
    d = mult_order(P, A)
    phi = euler_phi(A)
    K = phi // 144
    fmod = moduli_by_d[d]
    g = find_primitive_Ath_root(P, d, fmod, A)
    g2 = hensel_lift_root(g, A, fmod, P, 2)
    g3 = hensel_lift_root(g, A, fmod, P, 3)

    powers = [None] * A
    cur = [1]
    elem_to_exp = {}
    for e in range(A):
        powers[e] = cur
        elem_to_exp[tuple(cur)] = e
        cur = poly_mulmod(cur, g, fmod, P)
    assert len(elem_to_exp) == A and cur == [1]

    neg1 = (P - 1,)
    c2_list = [a for a in range(1, A) if tuple(powers[a]) == neg1]

    c3_ordered = []
    for a in range(1, A):
        ga_plus_1 = poly_add(powers[a], [1], P)
        target = tuple((P - c) % P for c in ga_plus_1)
        if target in elem_to_exp:
            b = elem_to_exp[target]
            if b != 0:
                c3_ordered.append((a, b))
    univ = [(A // 3, 2 * A // 3), (2 * A // 3, A // 3)]
    extra = [pair for pair in c3_ordered if pair not in univ]
    extra_set = set(extra)

    mod3 = P**3
    pows3 = [None] * A
    cur3 = [1]
    for e in range(A):
        pows3[e] = cur3
        cur3 = poly_mulmod(cur3, g3, fmod, mod3)
    assert cur3 == [1]

    UA = [u for u in range(1, A) if math.gcd(u, A) == 1]

    # Build U_A orbits of extra pairs
    seen = {}
    orbits = []
    for pair in extra:
        a, b = pair
        orb = frozenset(((u * a) % A, (u * b) % A) for u in UA)
        if orb not in seen:
            rep = min(orb)
            inter = sorted(orb & extra_set)
            seen[orb] = len(orbits)
            orbits.append((rep, orb, inter))
    orbits.sort(key=lambda x: x[0])

    # CRT primes
    bound_bits = int(math.ceil(phi * math.log2(3))) + 2
    q_primes = find_splitting_primes(A, bound_bits)
    q_tables = []
    for q in q_primes:
        w = find_prim_Ath_root_mod_q(q, A)
        W = [1] * A
        for i in range(1, A):
            W[i] = (W[i - 1] * w) % q
        q_tables.append((q, W))

    def crt_res(a, b):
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

    size_hist = {}
    inter_hist = {}
    union_size = 0
    orbit_catalog = []
    over_lift_orbits = []
    over_lift_pairs = []

    for rep, orb, inter in orbits:
        sz = len(orb)
        ic = len(inter)
        size_hist[str(sz)] = size_hist.get(str(sz), 0) + 1
        inter_hist[str(ic)] = inter_hist.get(str(ic), 0) + 1
        union_size += sz

        ra, rb = rep
        dg = 0
        vp_sum = 0
        vhist = {}
        for u in UA:
            s = poly_add(poly_add(pows3[(u * ra) % A], pows3[(u * rb) % A], mod3), [1], mod3)
            v = poly_val_p(s, P, 3)
            if v >= 1:
                dg += 1
                vp_sum += v
                vhist[str(v)] = vhist.get(str(v), 0) + 1

        R_rep = crt_res(ra, rb)
        tmp = abs(R_rep)
        v71 = 0
        while tmp % P == 0:
            tmp //= P
            v71 += 1
        assert v71 == vp_sum
        is_over = v71 > dg

        orbit_catalog.append({
            "rep": list(rep),
            "size": sz,
            "inter": ic,
            "dg": dg,
            "v71": v71,
            "over_lift": is_over,
        })

        if is_over:
            assert R_rep == BASE_R ** K
            # Verify all actual pairs in this over-lift orbit have exact same R
            for ap in inter:
                R_ap = crt_res(ap[0], ap[1])
                assert R_ap == R_rep
                over_lift_pairs.append({
                    "pair": list(ap),
                    "orbit_rep": list(rep),
                    "local_lift_flag": 1,
                    "dg": dg,
                    "v71": v71,
                    "R_str": str(R_ap),
                })
            over_lift_orbits.append({
                "rep": list(rep),
                "size": sz,
                "inter": ic,
                "actual_pairs": [list(ap) for ap in inter],
                "dg": dg,
                "v71": v71,
                "val_hist_mod_p3": vhist,
                "R_str": str(R_rep),
            })

    over_lift_pairs.sort(key=lambda x: x["pair"])
    cells.append({
        "k": k,
        "A": A,
        "d": d,
        "phi": phi,
        "K": K,
        "modulus": fmod,
        "g": g,
        "g2": g2,
        "g3": g3,
        "c2": len(c2_list),
        "c2_list": c2_list,
        "c3": len(c3_ordered),
        "universal_pairs": [list(u) for u in univ],
        "extra_count": len(extra),
        "orbit_count": len(orbits),
        "size_hist": dict(sorted(size_hist.items(), key=lambda kv: int(kv[0]))),
        "inter_hist": dict(sorted(inter_hist.items(), key=lambda kv: int(kv[0]))),
        "union_size": union_size,
        "over_lift_orbit_count": len(over_lift_orbits),
        "over_lift_pair_count": len(over_lift_pairs),
        "over_lift_positive_pairs": sum(o["size"] for o in over_lift_orbits),
        "over_lift_orbits": over_lift_orbits,
        "over_lift_pairs": over_lift_pairs,
        "orbit_catalog": orbit_catalog,
        "crt_primes": q_primes,
    })

out = {
    "task": "T-2248",
    "p": P,
    "base_A": 504,
    "aux_prime": AUX_Q,
    "base_R_str": str(BASE_R),
    "base_R_factorization": "2^6 * 71^4 * 8423927^2",
    "base_sqrt_R_str": str((2**3) * (71**2) * AUX_Q),
    "moduli_by_d": {str(d): poly for d, poly in sorted(moduli_by_d.items())},
    "cells": cells,
}
out_path = Path("/home/rou/src/ecdlp/work/t2248/t2248_rows.json")
out_path.write_text(json.dumps(out, separators=(",", ":")))
print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")
