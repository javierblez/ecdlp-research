#!/usr/bin/env python3
"""Fresh deterministic stdlib-only producer for T-2261:
Eighth base over-lift family from primitive root (103, 624):
p = 103, A = 624*k (k = 1..2; A = 624, 1248).
"""
import json
import math
import time
from pathlib import Path

t0 = time.time()
P = 103
P2 = P * P
BASE_A = 624
AUX_PRIME = 4998431569
BASE_R = (P**4) * (AUX_PRIME**2)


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
    assert math.gcd(a, m) == 1
    phi = euler_phi(m)
    d = phi
    for q in prime_factors(phi):
        while d % q == 0 and pow(a, d // q, m) == 1:
            d //= q
    return d


def p_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def p_add(a, b, mod):
    n = max(len(a), len(b))
    c = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % mod for i in range(n)]
    return p_trim(c)


def p_sub(a, b, mod):
    n = max(len(a), len(b))
    c = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % mod for i in range(n)]
    return p_trim(c)


def p_mul(a, b, mod):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    c[i + j] = (c[i + j] + ai * bj) % mod
    return p_trim(c)


def p_mod_monic(a, m, mod):
    a = [x % mod for x in a]
    p_trim(a)
    dm = len(m) - 1
    assert m[-1] % mod == 1
    while len(a) - 1 >= dm:
        coeff = a[-1]
        sh = len(a) - 1 - dm
        if coeff:
            for i in range(dm):
                a[sh + i] = (a[sh + i] - coeff * m[i]) % mod
        a.pop()
        p_trim(a)
    return a


def p_mulmod(a, b, m, mod):
    return p_mod_monic(p_mul(a, b, mod), m, mod)


def p_powmod(base, exp, m, mod):
    res = [1]
    b = p_mod_monic(base, m, mod)
    while exp > 0:
        if exp & 1:
            res = p_mulmod(res, b, m, mod)
        exp >>= 1
        if exp:
            b = p_mulmod(b, b, m, mod)
    return res


def p_gcd(a, b, mod):
    a = p_trim([x % mod for x in a])
    b = p_trim([x % mod for x in b])
    while b:
        inv_lc = pow(b[-1], -1, mod)
        bm = [(x * inv_lc) % mod for x in b]
        a, b = b, p_mod_monic(a, bm, mod)
    if a:
        inv_lc = pow(a[-1], -1, mod)
        a = [(x * inv_lc) % mod for x in a]
    return a


def is_irreducible_rabin(f, mod):
    d = len(f) - 1
    if d <= 0 or f[-1] % mod != 1:
        return False
    cur = [0, 1]
    powers = {0: cur}
    for k in range(1, d + 1):
        cur = p_powmod(cur, mod, f, mod)
        powers[k] = cur
    if powers[d] != [0, 1]:
        return False
    for q in prime_factors(d):
        if len(p_gcd(p_sub(powers[d // q], [0, 1], mod), f, mod)) > 1:
            return False
    return True


def find_irred_poly(mod, d):
    for c0 in range(1, mod):
        f = [0] * (d + 1)
        f[d] = 1
        f[0] = c0
        if is_irreducible_rabin(f, mod):
            return f
    for c1 in range(1, mod):
        for c0 in range(1, mod):
            f = [0] * (d + 1)
            f[d] = 1
            f[1] = c1
            f[0] = c0
            if is_irreducible_rabin(f, mod):
                return f
    raise RuntimeError(f"No irred poly for p={mod}, d={d}")


def find_prim_root(mod, d, f, A):
    order = mod**d - 1
    assert order % A == 0
    cofac = order // A
    pfs = prime_factors(A)
    for c0 in range(mod):
        cand = p_trim([c0, 1])
        g = p_powmod(cand, cofac, f, mod)
        if g and g != [1] and p_powmod(g, A, f, mod) == [1]:
            if all(p_powmod(g, A // q, f, mod) != [1] for q in pfs):
                return g
    raise RuntimeError(f"No prim root for A={A}")


def hensel_lift_root(g, A, f, mod):
    """Exact Hensel lift g (mod p) -> g2 (mod p^2) solving g2^A == 1 mod (f, p^2)."""
    mod2 = mod * mod
    gA = p_powmod(g, A, f, mod2)
    diff = p_sub(gA, [1], mod2)
    assert all(c % mod == 0 for c in diff)
    h = [(c // mod) % mod for c in diff]
    invA = pow(A, -1, mod)
    u = p_mulmod(h, g, f, mod)
    u = [(-c * invA) % mod for c in u]
    g2 = p_add(g, [c * mod for c in u], mod2)
    assert p_powmod(g2, A, f, mod2) == [1]
    assert p_mod_monic(g2, f, mod) == g
    return g2


def find_splitting_primes(A, bound_bits):
    start_k = (1 << 59) // A
    qs = []
    bits = 0
    k = start_k
    while bits <= bound_bits + 4:
        q = k * A + 1
        if is_prime(q):
            qs.append(q)
            bits += q.bit_length() - 1
        k += 1
    return qs


def find_prim_root_q(q, A):
    pfs = prime_factors(A)
    cof = (q - 1) // A
    for b in range(2, q):
        w = pow(b, cof, q)
        if w != 1 and all(pow(w, A // pf, q) != 1 for pf in pfs):
            return w
    raise RuntimeError("no root mod q")


def crt_combine(residues, moduli):
    M = 1
    for m in moduli:
        M *= m
    tot = 0
    for r, m in zip(residues, moduli):
        Mi = M // m
        tot = (tot + r * Mi * pow(Mi, -1, m)) % M
    if tot * 2 > M:
        tot -= M
    return tot


assert is_prime(P) and is_prime(AUX_PRIME)
assert BASE_R == 2812007018964066616881901441 == 53028360515521**2

cells = []
for k in (1, 2):
    A = BASE_A * k
    d = mult_order(P, A)
    phi = euler_phi(A)
    K = phi // euler_phi(BASE_A)
    fmod = find_irred_poly(P, d)
    g = find_prim_root(P, d, fmod, A)
    g2 = hensel_lift_root(g, A, fmod, P)

    powers = [None] * A
    powers2 = [None] * A
    e2i = {}
    cur = [1]
    cur2 = [1]
    for e in range(A):
        powers[e] = cur
        powers2[e] = cur2
        e2i[tuple(cur)] = e
        cur = p_mulmod(cur, g, fmod, P)
        cur2 = p_mulmod(cur2, g2, fmod, P2)
    assert len(e2i) == A and cur == [1] and cur2 == [1]

    c2 = [a for a in range(1, A) if powers[a] == [P - 1]]
    assert c2 == [A // 2]
    c3 = []
    for a in range(1, A):
        ga1 = p_add(powers[a], [1], P)
        tgt = tuple((P - c) % P for c in ga1)
        if tgt in e2i and e2i[tgt] != 0:
            c3.append((a, e2i[tgt]))
    univ = [(A // 3, 2 * A // 3), (2 * A // 3, A // 3)]
    for pair in univ:
        assert pair in c3
    extra = [pair for pair in c3 if pair not in univ]
    extra_set = set(extra)

    # CRT primes for exact Res(Phi_A, X^a + X^b + 1) = Res(Phi_A, f_{(a-b)%A, b})
    UA = [u for u in range(1, A) if math.gcd(u, A) == 1]
    bound_bits = int(math.ceil(phi * math.log2(3))) + 2
    qs = find_splitting_primes(A, bound_bits)
    qtbl = []
    for q in qs:
        w = find_prim_root_q(q, A)
        W = [1] * A
        for i in range(1, A):
            W[i] = (W[i - 1] * w) % q
        qtbl.append((q, W))

    def crt_res(a, b):
        rs = []
        for q, W in qtbl:
            prod = 1
            for u in UA:
                v = W[(u * a) % A] + W[(u * b) % A] + 1
                if v >= q:
                    v -= q
                if v >= q:
                    v -= q
                prod = (prod * v) % q
            rs.append(prod)
        return crt_combine(rs, qs)

    # Evaluate every extra pair: local Hensel lift, dg, exact R, exact v_103
    extra_rows = []
    lifted_set = set()
    for a, b in extra:
        s2 = p_add(p_add(powers2[a], powers2[b], P2), [1], P2)
        lift_flag = 1 if s2 == [] else 0
        if lift_flag:
            lifted_set.add((a, b))
        dg = sum(1 for u in UA if ((u * a) % A, (u * b) % A) in extra_set)
        R = crt_res(a, b)
        assert R != 0
        tmp = abs(R)
        vp = 0
        while tmp % P == 0:
            tmp //= P
            vp += 1
        if lift_flag:
            assert dg == 2 * K and vp == 4 * K and R == BASE_R**K
        else:
            assert vp == dg
        extra_rows.append({
            "a": a,
            "b": b,
            "a_fold": (a - b) % A,
            "b_fold": b,
            "gcd_abA": math.gcd(math.gcd(a, b), A),
            "lift_flag": lift_flag,
            "dg": dg,
            "v_103": vp,
            "excess": vp - dg,
            "R": str(R),
        })

    # Frobenius closure
    frob_extra = all(((P * a) % A, (P * b) % A) in extra_set for a, b in extra)
    frob_lifted = all(((P * a) % A, (P * b) % A) in lifted_set for a, b in lifted_set)
    assert frob_extra and frob_lifted

    # U_A orbit catalog
    seen = set()
    orbit_rows = []
    size_hist = {}
    inter_hist = {}
    union_all = set()
    union_ol = set()
    row_by_pair = {(r["a"], r["b"]): r for r in extra_rows}
    for a, b in extra:
        if (a, b) in seen:
            continue
        orb = set(((u * a) % A, (u * b) % A) for u in UA)
        inter = sorted(orb & extra_set)
        seen.update(inter)
        rep = inter[0]
        rr = row_by_pair[rep]
        is_ol = rr["lift_flag"] == 1
        assert all((row_by_pair[x]["lift_flag"] == 1) == is_ol for x in inter)
        assert all(row_by_pair[x]["R"] == rr["R"] for x in inter)
        size_hist[str(len(orb))] = size_hist.get(str(len(orb)), 0) + 1
        inter_hist[str(len(inter))] = inter_hist.get(str(len(inter)), 0) + 1
        union_all |= orb
        if is_ol:
            union_ol |= orb
        orbit_rows.append({
            "rep": [rep[0], rep[1]],
            "inter_pairs": [[x[0], x[1]] for x in inter],
            "gcd_abA": rr["gcd_abA"],
            "orbit_size": len(orb),
            "inter_size": len(inter),
            "is_overlift": is_ol,
            "dg": rr["dg"],
            "v_103": rr["v_103"],
            "R": rr["R"],
        })

    cells.append({
        "k": k,
        "A": A,
        "p": P,
        "d": d,
        "phi": phi,
        "K": K,
        "modulus": fmod,
        "g": g,
        "g2": g2,
        "c2": len(c2),
        "c3": len(c3),
        "univ": len(univ),
        "extra": len(extra),
        "overlift_actual_count": len(lifted_set),
        "non_overlift_actual_count": len(extra) - len(lifted_set),
        "frob_extra_closed": frob_extra,
        "frob_overlift_closed": frob_lifted,
        "orbit_count": len(orbit_rows),
        "overlift_orbit_count": sum(1 for o in orbit_rows if o["is_overlift"]),
        "orbit_size_hist": size_hist,
        "orbit_inter_hist": inter_hist,
        "union_all_size": len(union_all),
        "union_overlift_size": len(union_ol),
        "crt_primes": qs,
        "extra_rows": extra_rows,
        "orbits": orbit_rows,
    })

out = {
    "task": "T-2261",
    "p": P,
    "base_A": BASE_A,
    "aux_prime": AUX_PRIME,
    "base_R": str(BASE_R),
    "base_R_sqrt": str(53028360515521),
    "cells": cells,
}

out_path = Path(__file__).resolve().parent / "t2261_rows.json"
out_path.write_text(json.dumps(out, separators=(",", ":")))
print(f"Wrote {out_path} ({out_path.stat().st_size} bytes) in {time.time() - t0:.2f}s")
