#!/usr/bin/env python3
"""T-2231 independent stdlib verifier: bounded pre-registered split over-lift census."""
import json, math, os, sys, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
PRIMES = [10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093,
          10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169]


def divisors(n):
    ds = [1]
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            base = list(ds)
            mul = 1
            for _ in range(e):
                mul *= d
                ds += [x * mul for x in base]
        d += 1 if d == 2 else 2
    if m > 1:
        base = list(ds)
        ds += [x * m for x in base]
    return sorted(ds)


def pfactors(n):
    f = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            f.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f.append(n)
    return f


def root_of_order(p, A):
    e = (p - 1) // A
    fac = pfactors(A)
    for a in range(2, p):
        y = pow(a, e, p)
        if y == 1:
            continue
        if all(pow(y, A // q, p) != 1 for q in fac):
            return y
    raise RuntimeError("no root")


def phi(n):
    r = n
    for q in pfactors(n):
        r = r // q * (q - 1)
    return r


def scan_cell(p, A):
    g = root_of_order(p, A)
    pw = [1]
    for _ in range(1, A):
        pw.append(pw[-1] * g % p)
    vals = []
    idxs = []
    pref = [1]
    for a in range(A):
        v = (pw[a] + 1) % p
        if v:
            vals.append(v)
            idxs.append(a)
            pref.append(pref[-1] * v % p)
    invtot = pow(pref[-1], p - 2, p)
    invs = {}
    for i in range(len(vals) - 1, -1, -1):
        invs[idxs[i]] = invtot * pref[i] % p
        invtot = invtot * vals[i] % p
    pos = {v: k for k, v in enumerate(pw)}
    E = set()
    for a in idxs:
        u2 = (-invs[a]) % p
        b = pos.get(u2)
        if b is not None:
            E.add((a, b))
    univ = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if A % 3 == 0 else set()
    E -= univ
    if not E:
        return 0, {}
    p2 = p * p
    gA = pow(g, A, p2)
    cc = ((gA - 1) // p) % p
    invA = pow(A % p, p - 2, p)
    s = (-cc * invA) % p
    g2 = g * (1 + p * s) % p2
    assert pow(g2, A, p2) == 1
    pw2 = [1]
    for _ in range(1, A):
        pw2.append(pw2[-1] * g2 % p2)
    O = [(a, b) for a, b in E if (pw2[b] * (pw2[a] + 1) + 1) % p2 == 0]
    if not O:
        return 0, {}
    U = [u for u in range(1, A) if math.gcd(u, A) == 1]
    Oset = set(O)
    visited = set()
    hist = Counter()
    for rep in sorted(O):
        if rep in visited:
            continue
        orb = {((u * rep[0]) % A, (u * rep[1]) % A) for u in U}
        inter = orb & Oset
        h = len(inter) * (len(U) // len(orb))
        hist[h] += len(orb)
        visited |= orb
    return len(visited), {str(k): hist[k] for k in sorted(hist)}


def main():
    t0 = time.time()
    rows = json.load(open(os.path.join(HERE, "rows_t2231.json")))
    pos_rows = json.load(open(os.path.join(HERE, "rows_positive_t2231.json")))
    assert rows["primes"] == PRIMES and rows["cells_total"] == 238 and len(rows["cells"]) == 238
    shipped = {(A, p): (P, hist) for A, p, P, hist in rows["cells"]}
    grid = sorted((A, p) for p in PRIMES for A in divisors(p - 1) if A >= 3)
    assert len(grid) == 238 and set(grid) == set(shipped.keys())
    fresh_pos = {}
    for idx, (A, p) in enumerate(grid):
        P, hist = scan_cell(p, A)
        assert (P, hist) == (shipped[(A, p)][0], shipped[(A, p)][1]), (A, p, P, hist, shipped[(A, p)])
        if P:
            fresh_pos[(A, p)] = (P, hist)
    assert len(fresh_pos) == 3
    # Verify shipped positive rows, orbits, pair sets and parent predictions.
    shipped_pos = {(r["A"], r["p"]): r for r in pos_rows}
    assert set(shipped_pos.keys()) == set(fresh_pos.keys())
    visible_mixed = 0
    hidden_mixed = 0
    parent_records = []
    for (A, p), r in sorted(shipped_pos.items()):
        G = root_of_order(p, A)
        U = [u for u in range(1, A) if math.gcd(u, A) == 1]
        assert r["phi"] == len(U) == phi(A)
        # Recompute positive pair set P from orbits and verify six orbits size phi.
        assert len(r["orbits"]) == 6
        union = set()
        for ob in r["orbits"]:
            assert ob["size"] == r["phi"] and ob["h"] == 1
            a, b = ob["rep"]
            orb = {((u * a) % A, (u * b) % A) for u in U}
            assert len(orb) == ob["size"]
            assert not (orb & union)
            union |= orb
        assert len(union) == r["P"] == fresh_pos[(A, p)][0]
        assert r["hist"] == {"1": r["P"]} == fresh_pos[(A, p)][1]
        # Positive proper divisor parents and lift predictions.
        parents = []
        for A0 in divisors(A):
            if 3 <= A0 < A and (A0, p) in fresh_pos:
                parents.append([A0, fresh_pos[(A0, p)][0], A // A0])
        parent_records.append([A, p, r["P"], parents])
        if len(r["hist"]) > 1:
            visible_mixed += 1
        if len(r["hist"]) == 1 and parents and r["P"] > max(x[1] for x in parents):
            hidden_mixed += 1
        if parents:
            # A mixed/hidden cell on this subset would require decomposition; none expected.
            raise AssertionError(("unexpected positive proper parent", A, p, parents))
    out = {
        "task": "T-2231",
        "verdict": "supports",
        "primes": len(PRIMES),
        "prime_range": [PRIMES[0], PRIMES[-1]],
        "cells": len(grid),
        "positive_cells": len(fresh_pos),
        "positive_summary": [[p, A, fresh_pos[(A, p)][0], fresh_pos[(A, p)][1]] for (A, p) in sorted(fresh_pos)],
        "visible_mixed": visible_mixed,
        "hidden_mixed": hidden_mixed,
        "new_mixed_total": visible_mixed + hidden_mixed,
        "mixed_cells": [],
        "parent_predictions": parent_records,
        "predictions": {"P1": True, "P2": True, "P3": True, "P4": True},
        "absence_verified": True,
    }
    assert len(json.dumps(out, separators=(",", ":"))) < 6000
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))
    print(f"verify_t2231: elapsed={time.time()-t0:.2f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
