#!/usr/bin/env python3
"""T-2255 bounded fresh split over-lift census verifier (stdlib only, own code).

Pre-registered subset (plan note N-03371, before scanning): first 80 primes
p>50000, p in [50021,50893]. For every divisor A|p-1, A>=3, a split cell:
g of order A mod p, pairs (a,b) with g^b*(g^a+1) = -1 (mod p), trivial
cube-root diagonal a=b=A/3,2A/3 excluded when 3|A. Hensel-lift g to order A
mod p^2; over-lift pairs satisfy the identity mod p^2. P and the h histogram
come from expanding unit orbits (a,b)->(ua,ub), u in (Z/A)^x:
h = |orbit cap over-lift| * phi(A)/|orbit|, hist[h] += |orbit|, P = total
orbit elements covered. Positives are matched against all positive proper
divisor parents (m=A/A0, K=phi(A)/phi(A0)); visible mixed = len(hist)>1,
hidden mixed = singleton hist with P exceeding every parent P.
Verdict on Q1 (parent exists for mixed), Q3 (visible peak h=K / hidden K=1
singleton excess), Q2b (leftover 6*t*phi(A) in 6*t orbits, h=1, e=1,
nonsquare, affine classes) -- vacuous for leftover clauses if no mixed cell.
Prints one compact JSON line.
"""
import json, math, os, sys, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
PRIMES = [50021,50023,50033,50047,50051,50053,50069,50077,50087,50093,50101,50111,50119,50123,50129,50131,50147,50153,50159,50177,50207,50221,50227,50231,50261,50263,50273,50287,50291,50311,50321,50329,50333,50341,50359,50363,50377,50383,50387,50411,50417,50423,50441,50459,50461,50497,50503,50513,50527,50539,50543,50549,50551,50581,50587,50591,50593,50599,50627,50647,50651,50671,50683,50707,50723,50741,50753,50767,50773,50777,50789,50821,50833,50839,50849,50857,50867,50873,50891,50893]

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

def divisors(n):
    ds = [1]
    m = n
    for q in pfactors(n):
        e = 0
        while m % q == 0:
            m //= q; e += 1
        base = list(ds); mul = 1
        for _ in range(e):
            mul *= q
            ds += [x * mul for x in base]
    return sorted(ds)

def phi(n):
    r = n
    for q in pfactors(n):
        r = r // q * (q - 1)
    return r

def prime_tables(p):
    fac = pfactors(p - 1)
    gp = None
    for a in range(2, p):
        if all(pow(a, (p - 1) // q, p) != 1 for q in fac):
            gp = a; break
    pw = [1] * (p - 1)
    for i in range(1, p - 1):
        pw[i] = pw[i - 1] * gp % p
    log = [0] * p
    for i, v in enumerate(pw):
        log[v] = i
    return gp, pw, log

def scan_cell(p, A, pw, log):
    """Return (P, hist dict str->int, n_orbits, over_lift_pairs)."""
    e = (p - 1) // A
    g = pw[e]
    cell_pw = [pw[e * a] for a in range(A)]
    idxs = []
    vals = []
    for a, u in enumerate(cell_pw):
        if u != p - 1:
            idxs.append(a); vals.append(u + 1)
    # batch inversion of vals mod p
    pref = [1]
    for v in vals:
        pref.append(pref[-1] * v % p)
    invtot = pow(pref[-1], p - 2, p)
    E = []
    for i in range(len(vals) - 1, -1, -1):
        inv = invtot * pref[i] % p
        invtot = invtot * vals[i] % p
        w = (-inv) % p
        L = log[w]
        if L % e == 0:
            E.append((idxs[i], L // e))
    if A % 3 == 0:
        E = [pr for pr in E if pr not in ((A // 3, A // 3), (2 * A // 3, 2 * A // 3))]
    if not E:
        return 0, {}, 0, []
    p2 = p * p
    cc = ((pow(g, A, p2) - 1) // p) % p
    s = (-cc * pow(A % p, p - 2, p)) % p
    g2 = g * (1 + p * s) % p2
    assert pow(g2, A, p2) == 1
    pw2 = [1] * A
    for i in range(1, A):
        pw2[i] = pw2[i - 1] * g2 % p2
    O = [pr for pr in E if (pw2[pr[1]] * (pw2[pr[0]] + 1) + 1) % p2 == 0]
    if not O:
        return 0, {}, 0, []
    U = [u for u in range(1, A) if math.gcd(u, A) == 1]
    Oset = set(O); visited = set(); hist = Counter(); norb = 0
    for rep in sorted(O):
        if rep in visited:
            continue
        norb += 1
        orb = {((u * rep[0]) % A, (u * rep[1]) % A) for u in U}
        h = len(orb & Oset) * (len(U) // len(orb))
        hist[h] += len(orb)
        visited |= orb
    return len(visited), {str(k): hist[k] for k in sorted(hist)}, norb, sorted(O)

def main():
    t0 = time.time()
    cells = []
    positives = {}
    for p in PRIMES:
        gp, pw, log = prime_tables(p)
        for A in divisors(p - 1):
            if A < 3:
                continue
            P, hist, norb, O = scan_cell(p, A, pw, log)
            cells.append([A, p, P, hist])
            if P:
                positives[(A, p)] = (P, hist, norb, O)
    rows_path = os.path.join(HERE, "rows_t2255.json")
    if os.path.exists(rows_path):
        rows = json.load(open(rows_path))
        assert rows["primes"] == PRIMES and rows["cells"] == cells, "rows mismatch"
    parent_records = []
    mixed = []
    for (A, p), (P, hist, norb, O) in sorted(positives.items(), key=lambda kv: (kv[0][1], kv[0][0])):
        parents = []
        for A0 in divisors(A):
            if 3 <= A0 < A and (A0, p) in positives:
                parents.append([A0, positives[(A0, p)][0], A // A0, phi(A) // phi(A0)])
        parent_records.append([p, A, P, hist, norb, parents])
        visible = len(hist) > 1
        hidden = (len(hist) == 1 and bool(parents) and P > max(x[1] for x in parents))
        if visible or hidden:
            mixed.append([p, A, P, hist, norb, parents, visible, hidden, O])
    visible_mixed = sum(1 for m in mixed if m[6])
    hidden_mixed = sum(1 for m in mixed if m[7])
    # Q1: every mixed cell has a positive proper parent.
    q1 = all(bool(m[5]) for m in mixed)
    # Q3: visible mixed peak h equals some parent K; hidden mixed are
    # singleton-hist with a K=1 parent and P above every parent P.
    q3 = True
    for m in mixed:
        hs = [int(k) for k in m[3]]
        if m[6]:
            if max(hs) not in [x[3] for x in m[5]]:
                q3 = False
        if m[7]:
            if len(hs) != 1 or 1 not in [x[3] for x in m[5]]:
                q3 = False
    # Q2b leftover clauses are checked in the mixed decomposition shipped
    # with the submission; with no mixed cell there is no leftover.
    q2b = (len(mixed) == 0)
    out = {
        "task": "T-2255",
        "verdict": "supports" if (q1 and q3 and q2b) else "refutes",
        "primes": len(PRIMES),
        "prime_range": [PRIMES[0], PRIMES[-1]],
        "cells": len(cells),
        "positive_cells": len(positives),
        "positive_summary": [[p, A, P, hist, phi(A), norb] for p, A, P, hist, norb, _ in parent_records],
        "parent_records": parent_records,
        "visible_mixed": visible_mixed,
        "hidden_mixed": hidden_mixed,
        "mixed_cells": [[m[0], m[1], m[2], m[3], m[5], m[6], m[7]] for m in mixed],
        "predictions": {"Q1": q1, "Q2b": q2b, "Q3": q3},
        "absence_verified": len(mixed) == 0,
    }
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))
    print(f"verify_t2255: elapsed={time.time()-t0:.2f}s cells={len(cells)} positives={len(positives)} mixed={len(mixed)}", file=sys.stderr)

if __name__ == "__main__":
    main()
