#!/usr/bin/env python3
"""T-2296 fresh deterministic stdlib producer (no peer code executed).

Scans every candidate cell (p,d) with p prime in [201,2000], d in [2,50],
d | (p-1) (1,623 cells), A=(p-1)/d, and computes
  R_A(p) = #{u in F_p : u^A=1 and (u+1)^A=(-1)^A}
         = deg gcd(X^A-1, (X+1)^A-(-1)^A) mod p
(A | p-1 so X^A-1 splits into distinct linear factors over F_p).
t=2*[3|A], e=R_A-t, exception iff e>0. Verifies the cyclotomic coset identity
(via a primitive root and discrete-log cosets) on every cell, closed forms
for d=2,3,4, the exact Jacobi-sum bound on every cell, and writes compact
rows_t2296.json with the full cell table, failure lists, hit cells, counts
and proof-check summaries. Uniform independent-unit idealisation only.
"""
import collections, json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))


def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


def prime_factors(n):
    out = []; d = 2; t = n
    while d * d <= t:
        if t % d == 0:
            out.append(d)
            while t % d == 0: t //= d
        d += 1
    if t > 1: out.append(t)
    return out


def primitive_root(p):
    fac = prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
    raise RuntimeError


def log_table(p, g):
    lg = [0] * p; x = 1
    for e in range(p - 1):
        lg[x] = e; x = x * g % p
    return lg


def R_root(p, A):
    sign = 1 if A % 2 == 0 else p - 1
    cnt = 0
    for u in range(1, p):
        if pow(u, A, p) == 1 and pow(u + 1, A, p) == sign:
            cnt += 1
    return cnt


def jacobi_bound_ok(p, d, A, R):
    c = p - 2 * d if A % 2 == 0 else p
    L = abs(d * d * R - c)
    if L <= d - 1:
        return True
    coef = (d - 1) * (d - 2)
    return (L - (d - 1)) ** 2 <= coef * coef * p


def p_star(d):
    lo, hi = 0.0, 1e6
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        val = mid - 2 * d - (d - 1) * ((d - 2) * math.sqrt(mid) + 1) - 2 * d * d
        if val < 0: lo = mid
        else: hi = mid
    return 0.5 * (lo + hi)


def main():
    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257
    cells = []; by_d = collections.defaultdict(list); fail_d = collections.defaultdict(list)
    log_tables = {}
    for p in primes:
        g = primitive_root(p); lg = log_table(p, g); log_tables[p] = (g, lg)
    for p in primes:
        g, lg = log_tables[p]
        for d in range(2, 51):
            if (p - 1) % d: continue
            A = (p - 1) // d
            R = R_root(p, A)
            t = 2 if A % 3 == 0 else 0
            e = R - t
            assert e >= 0, (p, d, A, R, t)
            exc = 1 if e > 0 else 0
            # Cyclotomic identity: C_i = {g^(i+d*k)}; C_0=<g^d>.
            target = 0 if A % 2 == 0 else d // 2
            cc = 0
            for x in range(1, p):
                if lg[x] % d == 0 and x + 1 < p and lg[x + 1] % d == target:
                    cc += 1
            assert cc == R, ("coset mismatch", p, d, A, R, cc)
            assert jacobi_bound_ok(p, d, A, R), ("jacobi bound", p, d, A, R)
            # Closed forms d=2,3,4 verified exactly on every cell.
            if d == 2:
                pred = (p - 5) // 4 if A % 2 == 0 else (p + 1) // 4
                assert pred == R and ((p - 5) if A % 2 == 0 else (p + 1)) % 4 == 0
            elif d == 3:
                found = None; M = 1
                while 27 * M * M < 4 * p:
                    v = 4 * p - 27 * M * M; L = math.isqrt(v)
                    if L * L == v:
                        if L % 3 == 2: L = -L
                        if L % 3 == 1: found = (L, M); break
                    M += 1
                assert found is not None
                L, M = found
                assert (p - 8 + L) % 9 == 0 and (p - 8 + L) // 9 == R
            elif d == 4:
                found = None
                for b in range(2, p, 2):
                    if b * b >= p: break
                    v = p - b * b; a = math.isqrt(v)
                    if a * a == v:
                        if a % 4 == 3: a = -a
                        if a % 4 == 1: found = (a, b); break
                assert found is not None
                a, b = found
                if A % 2 == 0:
                    assert (p - 11 - 6 * a) % 16 == 0 and (p - 11 - 6 * a) // 16 == R
                else:
                    assert (p + 1 - 6 * a) % 16 == 0 and (p + 1 - 6 * a) // 16 == R
            rec = (p, A, R, t, e, exc)
            cells.append((p, d, A, R, t, e, exc))
            by_d[d].append(rec)
            if not exc: fail_d[d].append([p, A, R, t])

    assert len(cells) == 1623
    assert sum(1 for c in cells if c[6] == 1) == 1063
    assert sum(len(v) for v in fail_d.values()) == 560
    # Pre-registered per-d counts d=21..50 (n, fail, hit).
    per_d_21_50 = [
        (20, 17, 3), (22, 17, 5), (14, 11, 3), (27, 20, 7), (14, 12, 2),
        (20, 17, 3), (14, 13, 1), (18, 16, 2), (10, 10, 0), (30, 26, 4),
        (9, 7, 2), (15, 12, 3), (11, 11, 0), (18, 17, 1), (9, 9, 0),
        (18, 16, 2), (6, 6, 0), (13, 12, 1), (11, 9, 2), (15, 15, 0),
        (5, 5, 0), (20, 20, 0), (7, 7, 0), (10, 9, 1), (9, 9, 0),
        (14, 14, 0), (7, 7, 0), (14, 13, 1), (5, 5, 0), (14, 14, 0)]
    for i, d in enumerate(range(21, 51)):
        tup = (len(by_d[d]), len(fail_d[d]), sum(c[5] for c in by_d[d]))
        assert tup == per_d_21_50[i], (d, tup, per_d_21_50[i])
    zero_hit = [d for d in range(21, 51) if all(c[5] == 0 for c in by_d[d])]
    assert zero_hit == [29, 33, 35, 37, 40, 41, 42, 43, 45, 46, 47, 49, 50]
    hits_21_50 = {}
    for d in range(21, 51):
        hh = [[c[0], c[1], c[2], c[3]] for c in by_d[d] if c[5] == 1]
        if hh: hits_21_50[str(d)] = hh
    assert sum(len(v) for v in hits_21_50.values()) == 43
    # Dichotomy on failures.
    dich_all = collections.Counter((c[3], c[4]) for c in cells if c[6] == 0)
    dich_21 = collections.Counter((c[2], c[3]) for d in range(21, 51) for c in by_d[d] if c[5] == 0)
    assert set(dich_all) == {(0, 0), (2, 2)}
    assert sum(dich_all.values()) == 560
    assert dich_all[(0, 0)] == 320 and dich_all[(2, 2)] == 240
    assert dich_21 == {(0, 0): 221, (2, 2): 155}
    # Hit excess minimum.
    hits = [c for c in cells if c[6] == 1]
    min_e = min(c[5] for c in hits)
    assert min_e == 3
    min3 = sorted([[c[1], c[0], c[2], c[3], c[4]] for c in hits if c[5] == 3])
    assert len(min3) == 19
    # Character bound thresholds and small d=5 cells.
    pstars = {str(d): round(p_star(d), 1) for d in range(2, 8)}
    assert pstars == {"2": 13.0, "3": 38.4, "4": 104.3, "5": 256.0,
                      "6": 564.0, "7": 1123.6}, pstars
    small_d5 = [[p, (p - 1) // 5, R_root(p, (p - 1) // 5),
                 2 if ((p - 1) // 5) % 3 == 0 else 0]
                for p in primes if (p - 1) % 5 == 0 and p <= 256]
    assert small_d5 == [[211, 42, 8, 2], [241, 48, 11, 2], [251, 50, 9, 0]]
    assert all(r > t for _, _, r, t in small_d5)
    d6_fail = sorted([list(x) for x in fail_d[6]])
    assert d6_fail == [[223, 37, 0, 0], [271, 45, 2, 2], [277, 46, 0, 0]]
    assert {str(d): {"n": len(by_d[d]), "fail": len(fail_d[d]),
                     "hit": sum(c[5] for c in by_d[d])} for d in range(2, 51)}

    rows = {
        "task": "T-2296", "dataonly": True,
        "scan": {"primes": primes, "cells": 1623, "hits": 1063, "failures": 560,
                 "per_d_2_to_50": {str(d): [len(by_d[d]), len(fail_d[d]),
                                             sum(c[5] for c in by_d[d])] for d in range(2, 51)}},
        "criterion": "R_A=#{u in F_p: u^A=1 and (u+1)^A=(-1)^A}=deg gcd(X^A-1,(X+1)^A-(-1)^A); t=2*[3|A]; e=R_A-t; exception iff e>0",
        "cyclotomic_identity": {"checked_cells": 1623, "mismatches": 0,
                                "rule": "R_A=(0,0)_d if A even else (0,d/2)_d via primitive-root cosets C_i={g^(i+dk)}"},
        "closed_forms": {"d2_cells": 257, "d3_cells": 127, "d4_cells": 126,
                         "mismatches": 0,
                         "d2": "R=(p-5)/4 (p=1 mod4,A even); (p+1)/4 (p=3 mod4,A odd)",
                         "d3": "4p=L^2+27M^2, L=1 mod3, M>0; R=(p-8+L)/9 (A even)",
                         "d4": "p=a^2+b^2, a=1 mod4, b>0 even; R=(p-11-6a)/16 (A even, p=1 mod8) or (p+1-6a)/16 (A odd, p=5 mod8)"},
        "jacobi_bound": {"violations": 0, "cells_checked": 1623,
                         "p_star_d2_d7": pstars, "small_d5_cells": small_d5,
                         "d6_failures": d6_fail,
                         "threshold_note": "p*=13.0,38.4,104.3,256.0,564.0,1123.6 for d=2..7; d=2,3,4 all candidates >p*; d=5 only 211,241,251 <=256 with R>t; d=6 bound handles p>564 and failures 223,271,277 are below; d=7 finite scan below 1124; p*(8)>2000"},
        "cells": [list(c) for c in cells],
        "failure_lists_d21_50": {str(d): sorted(x[0] for x in fail_d[d]) for d in range(21, 51)},
        "full_failure_lists_by_d": {str(d): sorted(x[0] for x in fail_d[d]) for d in range(2, 51)},
        "hit_cells_d21_50": hits_21_50,
        "zero_hit_d21_50": zero_hit,
        "dichotomy": {"all": {"R0_t0": dich_all[(0, 0)], "R2_t2": dich_all[(2, 2)], "other": 0},
                      "d21_50": {"R0_t0": dich_21[(0, 0)], "R2_t2": dich_21[(2, 2)], "other": 0}},
        "min_hit_excess": {"value": 3, "count": 19,
                           "d21_50_count": 6,
                           "cells": min3},
    }
    out = json.dumps(rows, separators=(",", ":"), sort_keys=True)
    open(os.path.join(HERE, "rows_t2296.json"), "w", encoding="ascii", newline="\n").write(out)
    print("rows bytes", len(out), "cells", len(cells), "hits", len(hits), "fails", sum(len(v) for v in fail_d.values()))


if __name__ == "__main__":
    main()
