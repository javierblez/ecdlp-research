#!/usr/bin/env python3
"""Fresh deterministic stdlib producer for T-2214.
1. Fresh root-GCD scan A in [2,120] x primes p in [201,2000] to recover the
   166 exception primes of A<=120.
2. For each of those primes, scan every divisor A>=2 of p-1 with the split
   root-GCD criterion (close3 pairs > 2*[3|A]) and record all split exception
   orders and the minimal one.
3. Certify the six new split cells for 263 (A=131,262) and 1181
   (A=236,295,590,1180): F_p root, mu_A, close2/close3, universal/extra and
   direct F_p polynomial gcd degrees for all 1,911 extra pairs.
Writes rows_t2214.json. No peer code executed.
"""
import json, math, os, time

HERE = os.path.dirname(os.path.abspath(__file__))
P_LO, P_HI = 201, 2000
SPECIAL = [(131, 263), (262, 263), (236, 1181), (295, 1181), (590, 1181), (1180, 1181)]
PRED = {
 (131, 263): {"c2": 0, "c3": 66, "gcd_hist": {1: 48, 3: 18}},
 (262, 263): {"c2": 1, "c3": 261, "gcd_hist": {1: 177, 2: 48, 3: 36}},
 (236, 1181): {"c2": 1, "c3": 39, "gcd_hist": {1: 39}},
 (295, 1181): {"c2": 0, "c3": 72, "gcd_hist": {1: 54, 3: 18}},
 (590, 1181): {"c2": 1, "c3": 294, "gcd_hist": {1: 252, 2: 24, 3: 18}},
 (1180, 1181): {"c2": 1, "c3": 1179, "gcd_hist": {1: 546, 2: 534, 3: 18, 4: 63, 6: 18}},
}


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


def poly_mul(a, b, p):
    if not a or not b: return []
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj: c[i + j] = (c[i + j] + ai * bj) % p
    return poly_trim(c)


def _poly_mod_fast(a, b, p):
    inv = pow(b[-1], -1, p); db = len(b) - 1; r = a[:]
    while len(r) - 1 >= db:
        c = r[-1] * inv % p; sh = len(r) - 1 - db
        if c:
            for j in range(db):
                r[sh + j] = (r[sh + j] - c * b[j]) % p
        r.pop()
        while r and r[-1] == 0: r.pop()
    return r


def _gcd_deg(a, b, p):
    a = poly_trim(a[:]); b = poly_trim(b[:])
    while b:
        a, b = b, _poly_mod_fast(a, b, p)
    return len(a) - 1


def gcd_degree_criterion(A, p):
    a = [p - 1] + [0] * (A - 1) + [1]
    b = [math.comb(A, k) % p for k in range(A + 1)]
    b[0] = (b[0] - (1 if A % 2 == 0 else -1)) % p
    while b:
        a, b = b, _poly_mod_fast(a, b, p)
    return len(a) - 1


def divisors_ge2(n):
    ds = set()
    d = 2
    while d * d <= n:
        if n % d == 0:
            ds.add(d); ds.add(n // d)
        d += 1
    if n >= 2: ds.add(n)
    return sorted(ds)


def primitive_root(p, cache):
    if p in cache: return cache[p]
    fac = distinct_prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            cache[p] = g; return g
    raise RuntimeError("no primitive root")


def inverse_table(p):
    inv = [0] * p
    if p > 1: inv[1] = 1
    for x in range(2, p):
        inv[x] = (p - (p // x) * inv[p % x] % p) % p
    return inv


def split_orders_power(g, A, p):
    powers = [1] * A
    for i in range(1, A):
        powers[i] = powers[i - 1] * g % p
    return powers


def close3_pairs(powers, p, inv, early_stop_thr=None):
    idx = {v: i for i, v in enumerate(powers)}
    out = []; neg1 = p - 1; thr = early_stop_thr
    for a, u1 in enumerate(powers):
        if u1 == neg1: continue
        u2 = (-inv[(u1 + 1) % p]) % p
        b = idx.get(u2)
        if b is not None:
            out.append([a, b])
            if thr is not None and len(out) > thr:
                return out
    return out


# --- exact cyclotomic polynomials mod p via integer recursion ---
_cyc_cache = {}
def _poly_div_exact_int(a, b):
    a = a[:]; q = [0] * (len(a) - len(b) + 1); db = len(b) - 1
    for k in range(len(a) - len(b), -1, -1):
        c = a[k + db] // b[db]; q[k] = c
        if c:
            for j in range(len(b)): a[k + j] -= c * b[j]
    assert all(x == 0 for x in a)
    while q and q[-1] == 0: q.pop()
    return q


def cyclotomic(n):
    if n in _cyc_cache: return _cyc_cache[n]
    pol = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            pol = _poly_div_exact_int(pol, cyclotomic(d))
    _cyc_cache[n] = pol
    return pol


def phi_mod_p(A, p):
    pol = [c % p for c in cyclotomic(A)]
    while pol and pol[-1] == 0: pol.pop()
    assert pol and pol[-1] == 1
    return pol


def pair_gcd_degree(phi, A, a, b, p):
    """Direct deg gcd(Phi_A mod p, X^(a+b)+X^b+1 mod p) over F_p."""
    f = [0] * (a + b + 1)
    f[0] = 1
    f[b] = (f[b] + 1) % p
    f[a + b] = (f[a + b] + 1) % p
    poly_trim(f)
    if len(f) - 1 >= len(phi) - 1:
        f = _poly_mod_fast(f, phi, p)
    if not f:
        return len(phi) - 1
    return _gcd_deg(phi, f, p)


def main():
    t0 = time.time()
    # 1. A<=120 fresh scan
    exc_sets = {}
    for A in range(2, 121):
        thr = 2 if A % 3 == 0 else 0
        lst = [p for p in PRIMES if gcd_degree_criterion(A, p) > thr]
        if lst: exc_sets[str(A)] = lst
    exc_primes = sorted({p for v in exc_sets.values() for p in v})
    print("A<=120 scan", round(time.time() - t0, 2), "s primes", len(exc_primes), flush=True)
    assert len(exc_primes) == 166
    # 2. divisor scan for all 166 primes
    gcache = {}; invcache = {}
    min_table = {}; nonzero_clean = {}
    for p in exc_primes:
        g0 = primitive_root(p, gcache); inv = invcache.get(p)
        if inv is None:
            inv = inverse_table(p); invcache[p] = inv
        divs = divisors_ge2(p - 1)
        split = []
        for A in divs:
            g = pow(g0, (p - 1) // A, p)
            powers = split_orders_power(g, A, p)
            thr = 2 if A % 3 == 0 else 0
            c3 = close3_pairs(powers, p, inv, early_stop_thr=thr)
            if len(c3) > thr:
                split.append(A)
        assert split, p
        min_table[str(p)] = {"min": split[0], "split_orders": split}
        if p in (263, 1181):
            nonzero_clean[str(p)] = {"divisors": divs, "split_orders": split,
                                     "non_exception_divisors": [A for A in divs if A not in split]}
    print("divisor scan done", round(time.time() - t0, 2), "s", flush=True)
    small = [p for p in exc_primes if min_table[str(p)]["min"] <= 120]
    max_min = max(min_table[str(p)]["min"] for p in exc_primes)
    assert len(small) == 164 and max_min == 236
    assert min_table["263"]["split_orders"] == [131, 262] and min_table["263"]["min"] == 131
    assert min_table["1181"]["split_orders"] == [236, 295, 590, 1180] and min_table["1181"]["min"] == 236
    assert nonzero_clean["263"]["non_exception_divisors"] == [2]
    assert nonzero_clean["1181"]["non_exception_divisors"] == [2, 4, 5, 10, 20, 59, 118]
    # 3. six new split cells
    cells = []
    for A, p in SPECIAL:
        g0 = primitive_root(p, gcache); inv = invcache[p]
        g = pow(g0, (p - 1) // A, p)
        powers = split_orders_power(g, A, p)
        assert powers[-1] * g % p == 1
        assert len(set(powers)) == A
        close2 = [[A // 2, A // 2]] if A % 2 == 0 else []
        close3 = close3_pairs(powers, p, inv)
        univ = [[A // 3, A // 3], [2 * A // 3, 2 * A // 3]] if A % 3 == 0 else []
        assert univ == []
        extra = close3
        assert len(close2) == PRED[(A, p)]["c2"]
        assert len(close3) == PRED[(A, p)]["c3"]
        phi = phi_mod_p(A, p)
        degs = []; hist = {}
        for a, b in close3:
            d = pair_gcd_degree(phi, A, a, b, p)
            degs.append(d)
            hist[str(d)] = hist.get(str(d), 0) + 1
        pred_hist = {str(k): v for k, v in PRED[(A, p)]["gcd_hist"].items()}
        assert hist == pred_hist, (A, p, hist, pred_hist)
        cells.append({"A": A, "p": p, "d": 1, "root": g, "close2": close2, "c2": len(close2),
                      "close3": close3, "c3": len(close3), "universal": univ, "extra": extra,
                      "extra_count": len(extra), "gcd_degrees": degs, "gcd_hist": hist})
        print("cell", A, p, "c3", len(close3), "hist", hist, round(time.time() - t0, 2), "s", flush=True)
    rows = {
        "task": "T-2214", "primes": PRIMES, "exception_primes_120": exc_primes,
        "exception_sets_120": exc_sets, "min_table": min_table,
        "special_clean_divisors": nonzero_clean, "six_cells": cells,
        "pred_summary": {"primes": 166, "small_le120": 164, "min_case_263": [131, 262],
                         "min_case_1181": [236, 295, 590, 1180], "max_min": 236},
    }
    out = os.path.join(HERE, "rows_t2214.json")
    json.dump(rows, open(out, "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print("wrote", out, os.path.getsize(out), "bytes; elapsed", round(time.time() - t0, 2), "s")
    print("table min hist", {str(k): sum(1 for p in exc_primes if min_table[str(p)]["min"] == k) for k in sorted(set(min_table[str(p)]["min"] for p in exc_primes))})


if __name__ == "__main__":
    main()
