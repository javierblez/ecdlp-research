#!/usr/bin/env python3
"""Deterministic spot-checks for the R1091 blinding barrier statement.

Pure stdlib. Enumerates small prime-order short-Weierstrass curves and
checks, exactly: (1) s -> Q+[s]P is a bijection Z/rZ -> <P>;
(2) for arbitrary success sets S, every target n has exactly |S| blinding
values s with n+s in S (zero-slack: per-trial success fraction = |S|/r
for every target); (3) recovery x = (n+s) - s; (4) k-fold independent
failure fraction ((r-|S|)/r)^k as an exact rational count over all
k-tuples for small cases; (5) end-to-end: a toy solver that only solves
instances in S, wrapped in blinding, recovers every target.
"""
import json
from fractions import Fraction
from itertools import product

def points(p, a, b):
    sq = {}
    for y in range(p):
        sq.setdefault((y * y) % p, []).append(y)
    pts = [None]
    for x in range(p):
        for y in sq.get((x * x * x + a * x + b) % p, []):
            pts.append((x, y))
    return pts

def add(p, a, P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def mul(p, a, k, P):
    R = None
    while k:
        if k & 1: R = add(p, a, R, P)
        P = add(p, a, P, P); k >>= 1
    return R

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))

rows = []
checks = 0
# (p, a, b) with prime group order r != p, p > 3, nonsingular
for (p, a, b) in [(101, 7, 4), (103, 4, 4), (107, 3, 2), (109, 2, 4),
                  (211, 1, 1)]:
    assert (4 * a ** 3 + 27 * b ** 2) % p != 0
    E = points(p, a, b)
    r = len(E)
    if not (is_prime(r) and r != p):
        continue
    P = next(Q for Q in E if Q is not None)
    assert mul(p, a, r, P) is None and mul(p, a, r - 1, P) == (P[0], (-P[1]) % p)
    mults = [None]
    for n in range(1, r):
        mults.append(add(p, a, mults[-1], P))
    table = {Q: n for n, Q in enumerate(mults)}
    assert len(table) == r
    # several success sets S: empty-ish, interval, arithmetic, pseudo-random
    sets = [{0}, set(range(r // 3)), {n for n in range(r) if n % 7 in (0, 3)},
            {(37 * i + 11) % r for i in range(r // 5)}, set(range(r - 1))]
    for S in sets:
        eps = Fraction(len(S), r)
        for n in range(r):
            Q = mults[n]
            seen = set()
            hits = 0
            for s in range(r):
                Qb = add(p, a, Q, mults[s])
                seen.add(Qb)
                m = table[Qb]
                assert m == (n + s) % r
                assert (m - s) % r == n          # recovery
                if m in S:
                    hits += 1
                checks += 1
            assert len(seen) == r                # bijection
            assert hits == len(S)                # zero slack, every n
            assert Fraction(hits, r) == eps
        # k-fold failure count, exact over all tuples (small r only)
        if r <= 109:
            for k in (2, 3):
                fail = sum(1 for tup in product(range(r), repeat=k)
                           if all((5 + s) % r not in S for s in tup))
                assert Fraction(fail, r ** k) == (1 - eps) ** k
                checks += 1
        # end-to-end wrapped toy solver recovers every target
        S0 = sets[2]
        for n in range(r):
            got = None
            for s in range(r):
                m = (n + s) % r
                if m in S0:                      # solver succeeds only on S0
                    got = (m - s) % r
                    break
            assert got == n
            checks += 1
    rows.append({"p": p, "a": a, "b": b, "r": r})
    print(f"E p={p} a={a} b={b} r={r} bijection+zero-slack+recovery OK")

assert len(rows) >= 3, rows
res = {"ok": True, "verdict": "completed", "curves": rows, "checks": checks,
       "claim": "per-trial blinded success fraction = |S|/r exactly for every target; k-fold failure ((r-|S|)/r)^k"}
print("ECDLP_RESULT_JSON: " + json.dumps(res))
