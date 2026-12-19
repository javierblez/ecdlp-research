#!/usr/bin/env python3
"""Fresh stdlib verifier for T-2214 (reads only shipped rows_t2214.json).
Recomputes: A<=120 exception-prime scan (30,583 cells); divisor-of-(p-1)
split-exception scan for all 166 exception primes; minimal-order table and
global counterexample resolution; certification of the six new split cells
(131,263),(262,263),(236,1181),(295,1181),(590,1181),(1180,1181) in F_p
with exact roots, mu_A closure/inverses, close2/close3 pairs and direct
F_p polynomial gcd degrees for all 1,911 extra pairs. Prints compact JSON
(<6 KB) and writes results_t2214.json. No peer code executed.
"""
import json, math, os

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
    ds = set(); d = 2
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


def powers_of(g, A, p):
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
    rows = json.load(open(os.path.join(HERE, "rows_t2214.json"), encoding="ascii"))
    assert rows["task"] == "T-2214"
    # 1. fresh A<=120 scan
    exc_sets = {}
    for A in range(2, 121):
        thr = 2 if A % 3 == 0 else 0
        lst = [p for p in PRIMES if gcd_degree_criterion(A, p) > thr]
        if lst: exc_sets[str(A)] = lst
    exc_primes = sorted({p for v in exc_sets.values() for p in v})
    assert len(exc_primes) == 166
    assert exc_sets == rows["exception_sets_120"] and exc_primes == rows["exception_primes_120"]
    # 2. divisor scan for all 166 exception primes
    gcache = {}; invcache = {}
    min_table = {}; special_clean = {}
    for p in exc_primes:
        g0 = primitive_root(p, gcache); inv = inverse_table(p); invcache[p] = inv
        divs = divisors_ge2(p - 1)
        split = []
        for A in divs:
            g = pow(g0, (p - 1) // A, p)
            powers = powers_of(g, A, p)
            thr = 2 if A % 3 == 0 else 0
            c3 = close3_pairs(powers, p, inv, early_stop_thr=thr)
            if len(c3) > thr: split.append(A)
        assert split, p
        min_table[str(p)] = {"min": split[0], "split_orders": split}
        if p in (263, 1181):
            special_clean[str(p)] = {"divisors": divs, "split_orders": split,
                                     "non_exception_divisors": [A for A in divs if A not in split]}
    assert min_table == rows["min_table"]
    assert special_clean == rows["special_clean_divisors"]
    small = [p for p in exc_primes if min_table[str(p)]["min"] <= 120]
    assert len(small) == 164
    assert min_table["263"] == {"min": 131, "split_orders": [131, 262]}
    assert min_table["1181"] == {"min": 236, "split_orders": [236, 295, 590, 1180]}
    assert special_clean["263"]["divisors"] == [2, 131, 262]
    assert special_clean["263"]["non_exception_divisors"] == [2]
    assert special_clean["1181"]["divisors"] == [2, 4, 5, 10, 20, 59, 118, 236, 295, 590, 1180]
    assert special_clean["1181"]["non_exception_divisors"] == [2, 4, 5, 10, 20, 59, 118]
    max_min = max(min_table[str(p)]["min"] for p in exc_primes)
    assert max_min == 236
    assert all(min_table[str(p)]["split_orders"] for p in exc_primes)
    # 3. six special split cells
    rows_by_cell = {(c["A"], c["p"]): c for c in rows["six_cells"]}
    assert set(rows_by_cell) == set(SPECIAL) and len(rows["six_cells"]) == 6
    cell_summaries = []; total_extra = 0; total_gcd_pairs = 0
    for A, p in SPECIAL:
        c = rows_by_cell[(A, p)]
        assert c["d"] == 1 and (p - 1) % A == 0 and 1 <= c["root"] < p
        g0 = primitive_root(p, gcache); inv = invcache.get(p)
        if inv is None:
            inv = inverse_table(p); invcache[p] = inv
        g = pow(g0, (p - 1) // A, p)
        assert c["root"] == g
        qs = distinct_prime_factors(A)
        assert pow(g, A, p) == 1 and all(pow(g, A // q, p) != 1 for q in qs)
        powers = powers_of(g, A, p)
        assert len(set(powers)) == A and powers[-1] * g % p == 1
        assert (p - 1 in powers) == (A % 2 == 0)
        # full closure, inverse closure, close2
        close2 = []
        for a, u in enumerate(powers):
            assert powers[(-a) % A] == inv[u]
            for b, v in enumerate(powers):
                prod = u * v % p
                assert prod == powers[(a + b) % A]
                if prod == 1 and v == p - 1:
                    close2.append([a, b])
        assert len(close2) == c["c2"] == PRED[(A, p)]["c2"]
        assert c["close2"] == close2
        assert len(close2) == (1 if A % 2 == 0 else 0)
        if A % 2 == 0: assert close2 == [[A // 2, A // 2]]
        # close3 and universal/extra
        close3 = close3_pairs(powers, p, inv)
        assert c["close3"] == close3 and len(close3) == c["c3"] == PRED[(A, p)]["c3"]
        univ = [[A // 3, A // 3], [2 * A // 3, 2 * A // 3]] if A % 3 == 0 else []
        assert univ == [] and c["universal"] == [] and c["extra"] == close3
        assert c["extra_count"] == len(close3)
        # direct F_p polynomial gcd degrees for all extra pairs
        phi = phi_mod_p(A, p)
        degs = []; hist = {}
        for a, b in close3:
            d = pair_gcd_degree(phi, A, a, b, p)
            assert d >= 1
            degs.append(d)
            hist[str(d)] = hist.get(str(d), 0) + 1
        pred_hist = {str(k): v for k, v in PRED[(A, p)]["gcd_hist"].items()}
        assert c["gcd_degrees"] == degs and c["gcd_hist"] == hist == pred_hist
        total_extra += len(close3); total_gcd_pairs += len(degs)
        cell_summaries.append({"A": A, "p": p, "c2": len(close2), "c3": len(close3),
                               "gcd_hist": hist, "hist_matches": True})
    assert total_extra == 1911 and total_gcd_pairs == 1911
    summary = {
        "ok": True, "task": "T-2214",
        "exception_primes_120": len(exc_primes), "scan_A2_120_cells": 119 * 257,
        "divisor_scan": {"primes": 166, "all_have_split_order": True, "smallest_le_120": 164,
                         "max_min_order": 236, "permanent_counterexamples": 0,
                         "case_263": {"min": 131, "split_orders": [131, 262], "non_exception_divisors": [2]},
                         "case_1181": {"min": 236, "split_orders": [236, 295, 590, 1180],
                                       "non_exception_divisors": [2, 4, 5, 10, 20, 59, 118]}},
        "six_cells": cell_summaries,
        "totals": {"extra_pairs": total_extra, "gcd_pairs_rechecked": total_gcd_pairs,
                   "predicted_total_1911": True, "all_gcd_positive": True,
                   "all_histograms_match": True},
        "reconcile": {"T_2190_166_primes": True, "263_resolved_by": 131, "1181_resolved_by": 236,
                      "T_2209_A131_resolves_263": True},
        "verdict": {"outcome": "supports", "H_supported": True, "refute_reasons": [],
                    "reason": "all 166 A<=120 exception primes have a split exception order; 164 have min<=120; 263 split orders [131,262]; 1181 [236,295,590,1180]; six cells empty universal, extra=c3 total 1911 and all predicted gcd histograms match; no permanent counterexample",
                    "scope": "uniform independent-unit fold idealisation; finite-field/census only; no walk simulation; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2214.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
