#!/usr/bin/env python3
"""Fresh deterministic stdlib producer for T-2237.
Scans the root-GCD criterion for A in [2,180] over primes p in [201,2000],
certifies fields/roots/mu_A/close2/close3 pairs for all exception cells in
A in [161,180], and ships compact rows_t2237.json (no peer code executed).
"""
import json, math, os, time

HERE = os.path.dirname(os.path.abspath(__file__))
BLOCK_LO, BLOCK_HI = 161, 180
GLOBAL_HI = 180
P_LO, P_HI = 201, 2000


def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


PRIMES = [p for p in range(P_LO + 1, P_HI + 1) if is_prime(p)]


def distinct_prime_factors(n):
    out = []; d = 2; t = n
    while d * d <= t:
        if t % d == 0:
            out.append(d)
            while t % d == 0: t //= d
        d += 1
    if t > 1: out.append(t)
    return out


def poly_trim(a):
    while a and a[-1] == 0: a.pop()
    return a


def poly_sub(a, b, p):
    n = max(len(a), len(b)); c = [0] * n
    for i in range(n):
        c[i] = ((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p
    return poly_trim(c)


def poly_mul(a, b, p):
    if not a or not b: return []
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj: c[i + j] = (c[i + j] + ai * bj) % p
    return poly_trim(c)


def poly_divmod(a, b, p):
    a = [x % p for x in a]; b = [x % p for x in b]
    poly_trim(a); poly_trim(b)
    if not b: raise ZeroDivisionError
    if len(a) < len(b): return [], a
    inv = pow(b[-1], -1, p); db = len(b) - 1
    q = [0] * (len(a) - len(b) + 1); r = a[:]
    while len(r) - 1 >= db:
        c = r[-1] * inv % p
        sh = len(r) - 1 - db
        q[sh] = c
        if c:
            for j in range(db + 1):
                r[sh + j] = (r[sh + j] - c * b[j]) % p
        while r and r[-1] == 0: r.pop()
    return poly_trim(q), r


def poly_mod(a, b, p):
    return poly_divmod(a, b, p)[1]


def poly_gcd(a, b, p):
    a = poly_trim([x % p for x in a]); b = poly_trim([x % p for x in b])
    while b:
        a, b = b, poly_mod(a, b, p)
    if a:
        inv = pow(a[-1], -1, p)
        a = [(x * inv) % p for x in a]
    return a


def _poly_mod_fast(a, b, p):
    """Remainder of trimmed a divided by trimmed b over F_p (fast local loop)."""
    inv = pow(b[-1], -1, p); db = len(b) - 1
    r = a[:]
    while len(r) - 1 >= db:
        c = r[-1] * inv % p
        sh = len(r) - 1 - db
        if c:
            for j in range(db):
                r[sh + j] = (r[sh + j] - c * b[j]) % p
        r.pop()
        while r and r[-1] == 0: r.pop()
    return r


_BINOM_CACHE = {}
def gcd_degree_criterion(A, p):
    a = [p - 1] + [0] * (A - 1) + [1]
    bc = _BINOM_CACHE.get(A)
    if bc is None:
        bc = [math.comb(A, k) for k in range(A + 1)]
        _BINOM_CACHE[A] = bc
    b = [c % p for c in bc]
    b[0] = (b[0] - (1 if A % 2 == 0 else -1)) % p
    while b:
        a, b = b, _poly_mod_fast(a, b, p)
    return len(a) - 1


def is_exception(A, p):
    return gcd_degree_criterion(A, p) > (2 if A % 3 == 0 else 0)


def poly_pow_mod(base, e, modpoly, p):
    res = [1]; b = poly_mod(base, modpoly, p)
    while e:
        if e & 1: res = poly_mod(poly_mul(res, b, p), modpoly, p)
        e >>= 1
        if e: b = poly_mod(poly_mul(b, b, p), modpoly, p)
    return res


def is_irreducible(h, p):
    d = len(h) - 1
    if d <= 0: return False
    if d == 1: return True
    x = [0, 1]
    xp = x[:]
    for _ in range(d):
        xp = poly_pow_mod(xp, p, h, p)
    if poly_trim(xp[:]) != [0, 1]: return False
    for q in distinct_prime_factors(d):
        y = x[:]
        for _ in range(d // q):
            y = poly_pow_mod(y, p, h, p)
        g = poly_gcd(poly_sub(y, x, p), h, p)
        if len(g) - 1 != 0: return False
    return True


_MOD_CACHE = {}
def find_modulus(p, d):
    key = (p, d)
    if key in _MOD_CACHE: return _MOD_CACHE[key]
    if d == 1:
        _MOD_CACHE[key] = None; return None
    for c in range(1, p):
        h = [c] + [0] * (d - 1) + [1]
        if is_irreducible(h, p):
            _MOD_CACHE[key] = h; return h
    # general deterministic fallback
    for num in range(1, p ** d):
        t = num; h = []
        for _ in range(d):
            h.append(t % p); t //= p
        if h[0] == 0: continue
        h.append(1)
        if is_irreducible(h, p):
            _MOD_CACHE[key] = h; return h
    raise RuntimeError("no irreducible modulus")


class Fq:
    def __init__(self, p, d, h=None):
        self.p = p; self.d = d
        if d == 1:
            self.h = None
        else:
            assert h is not None and len(h) == d + 1 and h[-1] % p == 1
            self.h = [x % p for x in h]
        self.zero = tuple([0] * d)
        self.one = tuple([1] + [0] * (d - 1))
        self.neg_one = tuple([p - 1] + [0] * (d - 1))

    def add(self, a, b):
        p = self.p
        return tuple((a[i] + b[i]) % p for i in range(self.d))

    def sub(self, a, b):
        p = self.p
        return tuple((a[i] - b[i]) % p for i in range(self.d))

    def neg(self, a):
        p = self.p
        return tuple((-a[i]) % p for i in range(self.d))

    def mul(self, a, b):
        p = self.p; d = self.d
        if d == 1:
            return ((a[0] * b[0]) % p,)
        c = [0] * (2 * d - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj: c[i + j] += ai * bj
        h = self.h
        for k in range(2 * d - 2, d - 1, -1):
            ck = c[k] % p
            if ck:
                for j in range(d):
                    c[k - d + j] -= ck * h[j]
        return tuple(c[i] % p for i in range(d))

    def inv(self, a):
        p = self.p; d = self.d
        if all(x == 0 for x in a): raise ZeroDivisionError
        if d == 1: return (pow(a[0], -1, p),)
        r0 = self.h[:]; r1 = poly_trim([x % p for x in list(a)])
        t0 = []; t1 = [1]
        while r1:
            q, r2 = poly_divmod(r0, r1, p)
            r0, r1 = r1, r2
            t2 = poly_sub(t0, poly_mul(q, t1, p), p)
            t0, t1 = t1, t2
        if len(r0) != 1: raise ZeroDivisionError
        invc = pow(r0[0], -1, p)
        inv = poly_mod([(x * invc) % p for x in t0], self.h, p)
        inv = inv + [0] * (d - len(inv))
        return tuple(inv[:d])

    def pow(self, a, e):
        res = self.one; b = a
        while e:
            if e & 1: res = self.mul(res, b)
            e >>= 1
            if e: b = self.mul(b, b)
        return res

    def from_int(self, c):
        return tuple([c % self.p] + [0] * (self.d - 1))


def ord_mod(p, A):
    x = p % A; d = 1
    while x != 1:
        x = (x * p) % A; d += 1
    return d


def find_root(F, A):
    p = F.p; d = F.d; exp = (p ** d - 1) // A
    qs = distinct_prime_factors(A)
    if d == 1:
        for c in range(2, p):
            g = (pow(c, exp, p),)
            if g == F.one: continue
            if F.pow(g, A) == F.one and all(F.pow(g, A // q) != F.one for q in qs):
                return g
    else:
        for c in range(0, p):
            base = tuple([c] + [1] + [0] * (d - 2))
            g = F.pow(base, exp)
            if g == F.one: continue
            if F.pow(g, A) == F.one and all(F.pow(g, A // q) != F.one for q in qs):
                return g
        for num in range(1, p ** d):
            t = num; base = []
            for _ in range(d): base.append(t % p); t //= p
            if all(x == 0 for x in base): continue
            g = F.pow(tuple(base), exp)
            if g == F.one: continue
            if F.pow(g, A) == F.one and all(F.pow(g, A // q) != F.one for q in qs):
                return g
    raise RuntimeError("no root")


def certify_cell(A, p):
    d = ord_mod(p, A)
    if d == 1:
        h = None; F = Fq(p, 1)
    else:
        h = find_modulus(p, d); F = Fq(p, d, h)
    g = find_root(F, A)
    powers = []; cur = F.one
    for a in range(A):
        powers.append(cur); cur = F.mul(cur, g)
    assert cur == F.one and len(set(powers)) == A
    idx = {v: i for i, v in enumerate(powers)}
    # closure, inverse closure, and exhaustive close2 pairs over mu_A^2
    close2 = []
    for a, u in enumerate(powers):
        iu = F.inv(u)
        assert iu in idx and F.mul(u, iu) == F.one
        for b, v in enumerate(powers):
            prod = F.mul(u, v)
            if prod not in idx: raise AssertionError("mu not closed")
            if prod == F.one and v == F.neg_one:
                close2.append([a, b])
    assert (F.neg_one in powers) == (A % 2 == 0)
    # close3 pairs
    close3 = []
    for a, u1 in enumerate(powers):
        if u1 == F.neg_one: continue
        u2 = F.neg(F.inv(F.add(u1, F.one)))
        b = idx.get(u2)
        if b is not None:
            close3.append([a, b])
            assert F.add(F.mul(u2, F.add(u1, F.one)), F.one) == F.zero
    univ = [[A // 3, A // 3], [2 * A // 3, 2 * A // 3]] if A % 3 == 0 else []
    close3_set = {(a, b) for a, b in close3}
    for pair in univ:
        assert (pair[0], pair[1]) in close3_set
    univ_set = {(a, b) for a, b in univ}
    extra = [[a, b] for a, b in close3 if (a, b) not in univ_set]
    extra_set = {(a, b) for a, b in extra}
    for a, b in extra:
        assert ((a * p) % A, (b * p) % A) in extra_set
    return {
        "A": A, "p": p, "d": d,
        "modulus": (h if d > 1 else None),
        "root": list(g),
        "close2": close2, "c2": len(close2),
        "close3": close3, "c3": len(close3),
        "universal": univ, "extra": extra, "extra_count": len(extra),
        "frobenius_closed_extra": True,
    }


def main():
    t0 = time.time()
    global_exc = {A: [] for A in range(2, GLOBAL_HI + 1)}
    for A in range(2, GLOBAL_HI + 1):
        thr = 2 if A % 3 == 0 else 0
        # precompute for speed
        for p in PRIMES:
            if gcd_degree_criterion(A, p) > thr:
                global_exc[A].append(p)
    print("scan done", round(time.time() - t0, 2), "s", flush=True)
    block_sets = {str(A): global_exc[A] for A in range(BLOCK_LO, BLOCK_HI + 1)}
    global_sets = {str(A): v for A, v in global_exc.items() if v}
    block_primes = sorted({p for A in range(BLOCK_LO, BLOCK_HI + 1) for p in global_exc[A]})
    clean = [p for p in PRIMES if p not in set(block_primes)]
    block_cells = [(A, p) for A in range(BLOCK_LO, BLOCK_HI + 1) for p in global_exc[A]]
    cells = []
    for i, (A, p) in enumerate(block_cells):
        cells.append(certify_cell(A, p))
        if (i + 1) % 20 == 0:
            print("cells", i + 1, "/", len(block_cells), round(time.time() - t0, 2), "s", flush=True)
    print("fields done", round(time.time() - t0, 2), "s", flush=True)
    # split witness tables
    global_orders_by_p = {}
    for A in range(2, GLOBAL_HI + 1):
        for p in global_exc[A]:
            global_orders_by_p.setdefault(p, []).append(A)
    local_orders_by_p = {p: [] for p in block_primes}
    for A in range(BLOCK_LO, BLOCK_HI + 1):
        for p in global_exc[A]:
            local_orders_by_p[p].append(A)
    def table(orders_by_p, primes):
        out = {}
        for p in primes:
            orders = sorted(orders_by_p.get(p, []))
            ords = {str(A): ord_mod(p, A) for A in orders}
            split = [A for A in orders if (p - 1) % A == 0]
            out[str(p)] = {"orders": orders, "ords": ords, "split_orders": split, "holds": len(split) > 0}
        return out
    local_tbl = table(local_orders_by_p, block_primes)
    global_tbl = table(global_orders_by_p, block_primes)
    global_all_primes = sorted(global_orders_by_p)
    global_all_tbl = table(global_orders_by_p, global_all_primes)
    local_fail = [p for p in block_primes if not local_tbl[str(p)]["holds"]]
    global_fail_block = [p for p in block_primes if not global_tbl[str(p)]["holds"]]
    global_fail_all = [p for p in global_all_primes if not global_all_tbl[str(p)]["holds"]]
    resolved_below_161 = [p for p in block_primes if (not local_tbl[str(p)]["holds"]) and global_tbl[str(p)]["holds"]]
    rows = {
        "task": "T-2237",
        "primes": PRIMES,
        "block_orders": list(range(BLOCK_LO, BLOCK_HI + 1)),
        "global_max": GLOBAL_HI,
        "block_sets": block_sets,
        "global_sets": global_sets,
        "block_exception_primes": block_primes,
        "clean_primes": clean,
        "global_exception_primes": global_all_primes,
        "d_gt1_cells": [[c["A"], c["p"], c["d"]] for c in cells if c["d"] > 1],
        "cells": cells,
        "split": {
            "local": local_tbl,
            "global_block_primes": global_tbl,
            "global_all": global_all_tbl,
            "local_failures": local_fail,
            "resolved_below_161": resolved_below_161,
            "global_failures_block_primes": global_fail_block,
            "global_failures_all": global_fail_all,
        },
    }
    out = os.path.join(HERE, "rows_t2237.json")
    json.dump(rows, open(out, "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print("wrote", out, os.path.getsize(out), "bytes; elapsed", round(time.time() - t0, 2), "s")
    print("block cells", len(block_cells), "block primes", len(block_primes), "clean", len(clean),
          "global primes", len(global_all_primes), "dgt1", len(rows["d_gt1_cells"]),
          "local_fail", len(local_fail), "global_fail_block", len(global_fail_block), "global_fail_all", len(global_fail_all))


if __name__ == "__main__":
    main()
