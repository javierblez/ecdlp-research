#!/usr/bin/env python3
"""T-2270 bounded pre-registered split over-lift census verifier (stdlib)."""
import collections
import itertools
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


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
    for q in pfactors(n):
        m = n
        e = 0
        while m % q == 0:
            m //= q
            e += 1
        base = list(ds)
        mul = 1
        for _ in range(e):
            mul *= q
            ds += [x * mul for x in base]
    return sorted(ds)


def phi(n):
    r = n
    for q in pfactors(n):
        r = r // q * (q - 1)
    return r


def primes_upto(n):
    s = bytearray(b"\x01") * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = b"\x00" * len(s[i * i::i])
    return [i for i, v in enumerate(s) if v]


def root_order(p, A):
    e = (p - 1) // A
    fac = pfactors(A)
    for a in range(2, p):
        y = pow(a, e, p)
        if y == 1:
            continue
        if all(pow(y, A // q, p) != 1 for q in fac):
            return y
    raise RuntimeError(("root_order", p, A))


def scan_cell(p, A):
    g = root_order(p, A)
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
        b = pos.get((-invs[a]) % p)
        if b is not None:
            E.add((a, b))
    if A % 3 == 0:
        E -= {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)}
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
    O = [pr for pr in E if (pw2[pr[1]] * (pw2[pr[0]] + 1) + 1) % p2 == 0]
    if not O:
        return 0, {}
    U = [u for u in range(1, A) if math.gcd(u, A) == 1]
    Oset = set(O)
    visited = set()
    hist = {}
    for rep in sorted(O):
        if rep in visited:
            continue
        orb = {((u * rep[0]) % A, (u * rep[1]) % A) for u in U}
        h = len(orb & Oset) * (len(U) // len(orb))
        hist[h] = hist.get(h, 0) + len(orb)
        visited |= orb
    return len(visited), {str(k): hist[k] for k in sorted(hist)}


def scan_sets(p, A):
    g = root_order(p, A)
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
        b = pos.get((-invs[a]) % p)
        if b is not None:
            E.add((a, b))
    if A % 3 == 0:
        E -= {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)}
    if not E:
        return set(), set(), [], {}, g
    p2 = p * p
    gA = pow(g, A, p2)
    cc = ((gA - 1) // p) % p
    invA = pow(A % p, p - 2, p)
    s = (-cc * invA) % p
    g2 = g * (1 + p * s) % p2
    pw2 = [1]
    for _ in range(1, A):
        pw2.append(pw2[-1] * g2 % p2)
    O = [pr for pr in E if (pw2[pr[1]] * (pw2[pr[0]] + 1) + 1) % p2 == 0]
    U = [u for u in range(1, A) if math.gcd(u, A) == 1]
    Oset = set(O)
    visited = set()
    orbits = []
    hist = collections.Counter()
    for rep in sorted(O):
        if rep in visited:
            continue
        orb = {((u * rep[0]) % A, (u * rep[1]) % A) for u in U}
        inter = orb & Oset
        h = len(inter) * (len(U) // len(orb))
        orbits.append({"rep": list(rep), "size": len(orb), "h": h, "inter": len(inter)})
        hist[h] += len(orb)
        visited |= orb
    return visited, set(O), orbits, {str(k): hist[k] for k in sorted(hist)}, g


def local_val(p, A, rep, g):
    p3 = p ** 3
    invA = pow(A % p, p - 2, p)
    x = g
    for k in (1, 2):
        pk = p ** k
        xA = pow(x, A, p3)
        q = ((xA - 1) // pk) % p
        tf = (invA * (-q % p) * (x % p)) % p
        x = (x + pk * tf) % (pk * p)
        assert pow(x, A, pk * p) == 1
    pw = [1]
    for _ in range(1, A):
        pw.append(pw[-1] * x % p3)
    a, b = rep
    val = (pw[b] * (pw[a] + 1) + 1) % p3
    if val % p:
        return 0
    if val % (p * p):
        return 1
    if val % (p ** 3):
        return 2
    return 3


def triple(pr, A):
    a, b = pr
    return frozenset({0, b % A, (a + b) % A})


def aff_exact(E1, E2, A):
    E1 = list(E1)
    E2 = set(E2)
    if set(E1) == E2:
        return True
    if len(E1) != len(E2):
        return False
    for p0, q in itertools.permutations(E1, 2):
        a = (q - p0) % A
        g = math.gcd(a, A)
        m = A // g
        inv = pow((a // g) % m, -1, m)
        for r, s in itertools.permutations(list(E2), 2):
            b = (s - r) % A
            if b % g:
                continue
            u0 = ((b // g) * inv) % m
            for k in range(g):
                u = u0 + k * m
                if math.gcd(u, A) != 1:
                    continue
                c = (r - u * p0) % A
                if all((u * x + c) % A in E2 for x in E1):
                    return True
    return False


def affine_classes(reps, A):
    cls = []
    for pr in reps:
        E = triple(pr, A)
        placed = False
        for c in cls:
            if aff_exact(triple(c[0], A), E, A):
                c.append(pr)
                placed = True
                break
        if not placed:
            cls.append([pr])
    return cls


def is_prime64(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def find_g(q, A, fac):
    e = (q - 1) // A
    for a in range(2, q):
        g = pow(a, e, q)
        if g != 1 and pow(g, A, q) == 1 and all(pow(g, A // c, q) != 1 for c in fac):
            return g
    raise RuntimeError(("find_g", q, A))


def res_mod(A, rep, q, g, pw):
    a, b = rep
    prod = 1
    for u in range(1, A):
        if math.gcd(u, A) != 1:
            continue
        prod = prod * (pw[(u * b) % A] * (pw[(u * a) % A] + 1) + 1) % q
        if prod == 0:
            return 0
    return prod


def verify_cert(A, reps, q, leg_expected, p):
    assert is_prime64(q) and q % A == 1 and q != p
    fac = pfactors(A)
    g = find_g(q, A, fac)
    pw = [1]
    for _ in range(1, A):
        pw.append(pw[-1] * g % q)
    rs = [res_mod(A, r, q, g, pw) for r in reps]
    assert len(set(rs)) == 1, ("residue inequality in affine class", A, q)
    r = rs[0]
    leg = 0 if r == 0 else (1 if pow(r, (q - 1) // 2, q) == 1 else -1)
    assert leg == leg_expected, (A, q, leg, leg_expected)
    return {"q": q, "residue": r, "leg": leg, "reps": len(reps)}


def main():
    t0 = time.time()
    rows = json.load(open(os.path.join(HERE, "rows_t2270.json"), encoding="ascii"))
    analysis = json.load(open(os.path.join(HERE, "analysis_t2270.json"), encoding="ascii"))
    primes = [p for p in primes_upto(70000) if p > 60000][:400]
    assert rows["primes"] == primes and rows["primes_count"] == 400
    assert rows["scope"].startswith("first400 primes")
    shipped = {(A, p): (P, hist) for A, p, P, hist in rows["cells"]}
    grid = sorted((A, p) for p in primes for A in divisors(p - 1) if A >= 3)
    assert len(grid) == 7691 and set(grid) == set(shipped.keys())
    fresh_pos = {}
    for A, p in grid:
        P, hist = scan_cell(p, A)
        assert (P, hist) == (shipped[(A, p)][0], shipped[(A, p)][1]), (p, A, P, hist, shipped[(A, p)])
        if P:
            fresh_pos[(A, p)] = (P, hist)
    assert len(fresh_pos) == 68 and rows["positive_count"] == 68
    mixed = []
    for (A, p), (P, hist) in sorted(fresh_pos.items()):
        parents = []
        for A0 in divisors(A):
            if 3 <= A0 < A and (A0, p) in fresh_pos:
                parents.append([A0, fresh_pos[(A0, p)][0], A // A0, phi(A) // phi(A0)])
        visible = len(hist) > 1
        hidden = len(hist) == 1 and bool(parents) and P > max(x[1] for x in parents)
        if visible or hidden:
            mixed.append({"p": p, "A": A, "P": P, "hist": hist, "parents": parents, "visible": visible, "hidden": hidden})
    assert len(mixed) == 1 and mixed[0]["p"] == 63823 and mixed[0]["A"] == 63822
    assert rows["mixed_cells"] == mixed
    mc = mixed[0]
    p, A = mc["p"], mc["A"]
    assert A == p - 1 and mc["visible"] and not mc["hidden"]
    assert mc["P"] == 69552 and mc["hist"] == {"2": 57960, "10": 11592}
    par_info = {x[0]: (x[1], x[2], x[3]) for x in mc["parents"]}
    assert par_info == {5802: (11592, 11, 10), 21274: (57960, 3, 2)}
    assert analysis["p"] == p and analysis["A"] == A and analysis["P"] == mc["P"]
    # Mixed cell decomposition: union of two independent inherited parent components.
    Pset, Oset, orbits, hist, g = scan_sets(p, A)
    assert len(Pset) == 69552 and hist == mc["hist"]
    assert collections.Counter((o["size"], o["h"], o["inter"]) for o in orbits) == {(9660, 2, 1): 6, (1932, 10, 1): 6}
    union = set()
    parent_records = []
    expected_parent_certs = {5802: 23209, 21274: 382933}
    parent_images = {}
    for A0, m, K in ((5802, 11, 10), (21274, 3, 2)):
        P0, O0, orb0, h0, g0 = scan_sets(p, A0)
        assert len(P0) == par_info[A0][0] and h0 == {"1": len(P0)}
        assert len(orb0) == 6 and all(o["size"] == phi(A0) and o["h"] == 1 and o["inter"] == 1 for o in orb0)
        reps0 = [tuple(o["rep"]) for o in orb0]
        assert local_val(p, A0, reps0[0], g0) == 2
        cls0 = affine_classes(reps0, A0)
        assert [len(c) for c in cls0] == [6]
        cert = verify_cert(A0, reps0, expected_parent_certs[A0], -1, p)
        mapped = {((m * a) % A, (m * b) % A) for a, b in P0}
        assert len(mapped) == len(P0) and mapped.issubset(Pset) and not (union & mapped)
        union |= mapped
        parent_images[A0] = mapped
        parent_records.append({"A0": A0, "P0": len(P0), "m": m, "K": K, "orbits": 6, "orbit_size": phi(A0), "classes": [6], "cert": cert})
    assert union == Pset and len(union) == 69552
    leftover = len(Pset - union)
    assert leftover == 0
    # Check each child inherited component against orbit breakdown and square mod evaluation.
    breakdown = {}
    for A0, img in parent_images.items():
        bd = collections.Counter()
        for o in orbits:
            orb = {((u * o["rep"][0]) % A, (u * o["rep"][1]) % A) for u in range(1, A) if math.gcd(u, A) == 1}
            if img & orb:
                bd[(o["size"], o["h"])] += 1
        breakdown[str(A0)] = {f"{k[0]}/{k[1]}": v for k, v in sorted(bd.items())}
    assert breakdown == {"5802": {"1932/10": 6}, "21274": {"9660/2": 6}}
    repsA = sorted(Oset)
    clsA = affine_classes(repsA, A)
    assert sorted(len(c) for c in clsA) == [6, 6]
    valsA = {str(list(r)): local_val(p, A, r, g) for r in repsA}
    assert set(valsA.values()) == {2}
    # Child inherited class resultants evaluate square (+1) at q=191467; no primitive leftover.
    child_square = [verify_cert(A, c, 191467, 1, p) for c in clsA]
    assert child_square[0]["q"] == 191467 and child_square[1]["q"] == 191467
    # H1 holds (only mixed cell has A=p-1); H2 literal leftover packet law is refuted.
    H1 = all(m["A"] == m["p"] - 1 for m in mixed)
    H2 = False  # counterexample: leftover 0 after two inherited parents, not 6*t*phi(A) with t>=1
    assert H1 and not H2
    out = {
        "task": "T-2270",
        "verdict": "refutes",
        "outcome": "refutes",
        "primes": 400,
        "prime_range": [primes[0], primes[-1]],
        "cells": len(grid),
        "positive_cells": 68,
        "mixed_cells": 1,
        "hidden_mixed": 0,
        "H1_all_mixed_maximal_order": True,
        "H2_leftover_packet_law": False,
        "counterexample": {
            "p": 63823,
            "A": 63822,
            "P": 69552,
            "hist": {"10": 11592, "2": 57960},
            "parents": parent_records,
            "union_equals_P": True,
            "leftover_after_all_parents": 0,
            "child_orbits": {"size1932_h10": 6, "size9660_h2": 6},
            "child_affine_classes": [6, 6],
            "child_local_val_set": [2],
            "child_square_mod_certs": child_square,
        },
    }
    s = json.dumps(out, separators=(",", ":"), sort_keys=True)
    assert len(s) < 6000, len(s)
    print(s)
    print(f"verify_t2270 elapsed={time.time()-t0:.2f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
