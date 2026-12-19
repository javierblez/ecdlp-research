#!/usr/bin/env python3
"""T-2049 stdlib verifier: re-checks fields, roots, mu_A structure, close2/close3
counts, deviation cells, resultant norm scalars and hypothesis H from shipped
rows_t2049.json.  Deterministic, under 120 s.  Last stdout line:
ECDLP_RESULT_JSON: {...} matching reproduce.expected.
"""
import json
import os
import sys
import time

OMS = (8, 12)
P_MIN, P_MAX = 5, 200
PHI = {8: [1, 0, 0, 0, 1], 12: [1, 0, -1, 0, 1]}
UNIVERSAL = {8: [], 12: [(4, 4), (8, 8)]}


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def prime_factors(n):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fs.append(n)
    return fs


def mul_mod(x, y, p, nr):
    a, b = x
    c, d = y
    if nr is None:
        return ((a * c) % p, 0)
    return ((a * c + nr * b * d) % p, (a * d + b * c) % p)


def add_mod(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def pow_mod(x, e, p, nr):
    r = (1, 0)
    b = (x[0] % p, x[1] % p)
    while e > 0:
        if e & 1:
            r = mul_mod(r, b, p, nr)
        b = mul_mod(b, b, p, nr)
        e >>= 1
    return r


def inv_mod(x, p, nr):
    a, b = x
    if nr is None:
        if a % p == 0:
            raise ZeroDivisionError
        return (pow(a, p - 2, p), 0)
    den = (a * a - nr * b * b) % p
    if den == 0:
        raise ZeroDivisionError
    idn = pow(den, p - 2, p)
    return ((a * idn) % p, (-b * idn) % p)


def exact_order(g, A, p, nr):
    if pow_mod(g, A, p, nr) != (1, 0):
        return False
    for q in prime_factors(A):
        if pow_mod(g, A // q, p, nr) == (1, 0):
            return False
    return True


def as_pair(v):
    return (int(v[0]), int(v[1]))


# ---- independent Sylvester-matrix resultant (Bareiss) ----
def poly_mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def poly_rem(a, m):
    a = list(a)
    dm = len(m) - 1
    while len(a) - 1 >= dm:
        c = a[-1]
        sh = len(a) - 1 - dm
        if c:
            for k in range(dm + 1):
                a[sh + k] -= c * m[k]
        a.pop()
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def det_bareiss(M):
    M = [row[:] for row in M]
    n = len(M)
    if n == 0:
        return 1
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = None
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    sw = r
                    break
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) // prev
        prev = piv
    return sign * M[n - 1][n - 1]


def sylvester_resultant(A, a, b):
    """Res(Phi_A, f) via the Sylvester matrix of Phi_A and f=X^b*(X^a+1)+1."""
    m = PHI[A][:]
    n = [0] * (a + b + 1)
    n[0] = 1
    n[b] += 1
    n[a + b] += 1
    dm = len(m) - 1
    dn = len(n) - 1
    size = dm + dn
    S = [[0] * size for _ in range(size)]
    for i in range(dn):
        for k, c in enumerate(m):
            S[i][i + k] += c
    for i in range(dm):
        for k, c in enumerate(n):
            S[dn + i][i + k] += c
    return det_bareiss(S)


def main():
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "rows_t2049.json"), "r", encoding="utf-8") as f:
        shipped = json.load(f)
    primes_ref = [n for n in range(P_MIN, P_MAX + 1) if is_prime(n)]
    assert shipped.get("p_min") == P_MIN and shipped.get("p_max") == P_MAX
    assert shipped.get("A_values") == list(OMS)
    assert shipped.get("primes") == len(primes_ref) == 44
    rows = shipped["rows"]
    assert len(rows) == 44 * 2 == 88
    assert shipped["cols"] == ["p", "A", "field", "nr", "g", "i", "w", "c2", "c3"]

    # independent resultant tables for every ordered exponent pair
    R = {}
    for A in OMS:
        R[A] = {}
        for a in range(A):
            for b in range(A):
                R[A][(a, b)] = sylvester_resultant(A, a, b)
    norm_primes_all = {}
    for A in OMS:
        s = set()
        for v in R[A].values():
            if v != 0:
                s.update(prime_factors(v))
        norm_primes_all[A] = sorted(s)
    assert norm_primes_all == {8: [3, 5, 17], 12: [2, 3, 5, 7, 13]}
    # universal (zero-resultant) pairs must be exactly those listed
    for A in OMS:
        z = sorted(k for k, v in R[A].items() if v == 0)
        assert z == sorted(UNIVERSAL[A]), (A, z)

    seen = set()
    for row in rows:
        assert len(row) == 9
        p, A, ftype, nr, g, iv, wv, c2s, c3s = row
        assert p in primes_ref and A in OMS and (p, A) not in seen
        seen.add((p, A))
        if ftype == "Fp":
            assert nr == 0 and (p - 1) % A == 0
            nr_val = None
        else:
            assert ftype == "Fp2" and 1 <= nr < p
            # Legendre certification of a nonresidue
            assert pow(nr, (p - 1) // 2, p) == p - 1
            nr_val = nr
            if A == 8:
                # prescribed rule: -1 if p=3 mod 4, 2 if p=5 mod 8
                if p % 4 == 3:
                    assert nr == p - 1
                else:
                    assert p % 8 == 5 and nr == 2
            else:
                if p % 3 == 2:
                    assert nr == p - 3
                elif p % 4 == 3:
                    assert nr == p - 1
        g = as_pair(g)
        assert exact_order(g, A, p, nr_val), (p, A, "g not primitive")
        if A == 12:
            assert iv is not None and wv is not None
            i = as_pair(iv)
            w = as_pair(wv)
            assert exact_order(i, 4, p, nr_val) and exact_order(w, 3, p, nr_val)
            # g must equal i*w (product of coprime-order roots 4 and 3)
            assert mul_mod(i, w, p, nr_val) == g
        else:
            assert iv is None and wv is None
        # build mu_A and re-check structure
        mu = []
        cur = (1, 0)
        for _ in range(A):
            mu.append(cur)
            cur = mul_mod(cur, g, p, nr_val)
        assert cur == (1, 0)
        mset = set(mu)
        assert len(mset) == A and (1, 0) in mset
        assert ((p - 1, 0) in mset) == (A % 2 == 0)
        closed_mul = all(mul_mod(x, y, p, nr_val) in mset for x in mu for y in mu)
        closed_inv = True
        for x in mu:
            try:
                xi = inv_mod(x, p, nr_val)
            except ZeroDivisionError:
                closed_inv = False
                break
            if xi not in mset or mul_mod(x, xi, p, nr_val) != (1, 0):
                closed_inv = False
                break
        assert closed_mul and closed_inv
        assert all(pow_mod(x, A, p, nr_val) == (1, 0) for x in mu)
        # exact ordered-pair counts
        c2 = []
        c3 = []
        for a in range(A):
            u = mu[a]
            for b in range(A):
                v = mu[b]
                if mul_mod(v, u, p, nr_val) == (1, 0) and add_mod((1, 0), v, p) == (0, 0):
                    c2.append((a, b))
                if add_mod(mul_mod(v, add_mod(u, (1, 0), p), p, nr_val), (1, 0), p) == (0, 0):
                    c3.append((a, b))
        assert len(c2) == c2s and len(c3) == c3s, (p, A, len(c2), c2s, len(c3), c3s)
        # norm-scalar consistency: each actual close3 pair has resultant 0 or divisible by p
        for (a, b) in c3:
            rv = R[A][(a, b)]
            assert rv == 0 or rv % p == 0, (p, A, a, b, rv)
        # universal pairs must always be actual
        for pr in UNIVERSAL[A]:
            assert pr in c3
        # saturation by (Z/A)^*: {p | resultant} equals unit-orbit saturation of actual pairs
        units = [k for k in range(1, A) if __import__("math").gcd(k, A) == 1]
        sat = set()
        for (a, b) in c3:
            for k in units:
                sat.add(((k * a) % A, (k * b) % A))
        res_div = set(k for k, v in R[A].items() if v == 0 or v % p == 0)
        assert sat == res_div, (p, A, len(sat), len(res_div))
        # close2 must always be the single universal pair (-1,-1)
        assert len(c2) == (1 if A % 2 == 0 else 0)

    # deviations and char-0 predictions
    deviations = []
    c2_dev = []
    for row in rows:
        p, A, ftype, nr, g, iv, wv, c2s, c3s = row
        pred2 = 1 if A % 2 == 0 else 0
        pred3 = 2 if A % 3 == 0 else 0
        if c2s != pred2:
            c2_dev.append([p, A, pred2, c2s])
        if c3s != pred3:
            # recover actual close3 exponent pairs for the deviation record
            nr_val = None if nr == 0 else nr
            gg = as_pair(g)
            mu = []
            cur = (1, 0)
            for _ in range(A):
                mu.append(cur)
                cur = mul_mod(cur, gg, p, nr_val)
            pairs = []
            for a in range(A):
                for b in range(A):
                    if add_mod(mul_mod(mu[b], add_mod(mu[a], (1, 0), p), p, nr_val), (1, 0), p) == (0, 0):
                        pairs.append([a, b, R[A][(a, b)]])
            deviations.append([p, A, pred3, c3s, pairs])

    deviations.sort(key=lambda e: (e[0], e[1]))
    counter = [[e[0], e[1], e[2], e[3]] for e in deviations if e[0] >= 11]
    verdict = "refutes" if counter else "supports"
    p_ge_11_all = all(
        (row[8] == (0 if row[1] == 8 else 2)) for row in rows if row[0] >= 11)
    p_ge_19_all = all(
        (row[8] == (0 if row[1] == 8 else 2)) for row in rows if row[0] >= 19)
    assert p_ge_11_all is False and p_ge_19_all is True
    assert len(deviations) == 5 and len(c2_dev) == 0
    assert all(e[0] <= 17 for e in deviations)

    result = {
        "ok": True,
        "p_min": P_MIN,
        "p_max": P_MAX,
        "primes_tested": len(primes_ref),
        "A_values": list(OMS),
        "cells": len(rows),
        "Fp_cells": sum(1 for r in rows if r[2] == "Fp"),
        "Fp2_cells": sum(1 for r in rows if r[2] == "Fp2"),
        "root_and_closure_ok": len(rows),
        "c2_matches_char0": len(rows) - len(c2_dev),
        "c3_matches_char0": len(rows) - len(deviations),
        "deviation_cells": len(deviations),
        "deviation_primes": sorted(set(e[0] for e in deviations)),
        "H_verdict": verdict,
        "H_counterexamples": counter,
        "p_ge_11_all_match": p_ge_11_all,
        "p_ge_19_all_match": p_ge_19_all,
        "norm_primes_all": {str(A): norm_primes_all[A] for A in OMS},
        "norm_primes_in_5_200": {str(A): [q for q in norm_primes_all[A] if P_MIN <= q <= P_MAX] for A in OMS},
        "resultant_zero_pairs": {str(A): [list(x) for x in UNIVERSAL[A]] for A in OMS},
        "c3_deviations": deviations,
        "c2_deviations": c2_dev,
        "no_sub_sqrt_claim": True,
    }
    elapsed = time.time() - t0
    print("T-2049 verifier OK: 88 cells, 208 resultants, 5 c3 deviations, H refuted by p=13 (A=12) and p=17 (A=8); %.3f s" % elapsed)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
