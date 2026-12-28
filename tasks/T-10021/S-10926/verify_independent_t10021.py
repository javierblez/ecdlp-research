#!/usr/bin/env python3
"""Independent from-scratch audit of the T-10021 instance table.

This script does NOT import or execute the submitted verifier.  It reads the
20 rows from instances.csv and re-derives, with separate pure-Python code:

  * exact #E and #E' by O(p) Legendre-symbol summation;
  * primality of p, r, and r' and the twist identity r + r' = 2p+2;
  * nonsingular short-Weierstrass coefficients;
  * affine base points P, P' and the full orders r, r' (prime order);
  * Q = [n]P and Q' = [n']P' by independent double-and-add;
  * independent BSGS recovery of n and n';
  * the E-side candidate family C = {n, -n, n+t, n-t, p+1-n, p+1+n}
    (t = p+1-r) reduced mod r' and its intersections with Q'.

The last stdout line is a flat JSON object.  `ok` is derived from the checks.
"""

import csv
import json
import math
import time

CSV_PATH = "instances.csv"


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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


def legendre(v, p):
    v %= p
    if v == 0:
        return 0
    r = pow(v, (p - 1) // 2, p)
    return -1 if r == p - 1 else 1


def sqrt_mod(n, p):
    """Tonelli-Shanks, independent implementation."""
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        raise ValueError("non-residue")
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        assert r * r % p == n
        return r
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    assert r * r % p == n
    return r


def count_points(a, b, p):
    """Pure-Python O(p) exact point count."""
    total = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            total += 1
        elif legendre(rhs, p) == 1:
            total += 2
    return total


def add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = add(R, Q, a, p)
        Q = add(Q, Q, a, p)
        k >>= 1
    return R


def find_point(a, b, p):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) == 1:
            return (x, sqrt_mod(rhs, p))
    raise RuntimeError("no point")


def bsgs_x(P, Q, r, a, p):
    """BSGS using an x-coordinate baby table and full-point certification."""
    if Q is None:
        return 0
    m = math.isqrt(r - 1) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur is not None:
            table[cur[0]] = j
        cur = add(cur, P, a, p)
    mP = mul(m, P, a, p)
    neg_mP = neg(mP, p)
    gamma = Q
    for i in range(m + 1):
        if gamma is not None and gamma[0] in table:
            j = table[gamma[0]]
            for cand in (i * m + j, i * m - j):
                cand %= r
                if mul(cand, P, a, p) == Q:
                    return cand
        gamma = add(gamma, neg_mP, a, p)
    raise RuntimeError("BSGS failed")


def main():
    t0 = time.perf_counter()
    with open(CSV_PATH, newline="") as fh:
        rows = list(csv.DictReader(fh))
    assert len(rows) == 20, len(rows)

    e_solves = 0
    twist_fresh_solves = 0
    crossover_solves = 0
    all_ok = True

    for row in rows:
        idx = int(row["index"])
        p = int(row["p"])
        a = int(row["a"]) % p
        b = int(row["b"]) % p
        a2 = int(row["a_twist"]) % p
        b2 = int(row["b_twist"]) % p
        r = int(row["r"])
        r_prime = int(row["r_prime"])
        n = int(row["n"])
        n_prime = int(row["n_prime"])

        ok = True
        ok &= is_prime(p) and is_prime(r) and is_prime(r_prime)
        ok &= r != p and r_prime != p
        ok &= (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0
        ok &= (4 * pow(a2, 3, p) + 27 * pow(b2, 2, p)) % p != 0
        ok &= count_points(a, b, p) == r
        ok &= count_points(a2, b2, p) == r_prime
        ok &= r + r_prime == 2 * p + 2
        ok &= 1 <= n < r and 1 <= n_prime < r_prime

        P = find_point(a, b, p)
        P2 = find_point(a2, b2, p)
        ok &= P is not None and P2 is not None
        ok &= mul(r, P, a, p) is None
        ok &= mul(r_prime, P2, a2, p) is None

        Q = mul(n, P, a, p)
        Q2 = mul(n_prime, P2, a2, p)
        ok &= Q is not None and Q2 is not None
        ok &= mul(n, P, a, p) == Q
        ok &= mul(n_prime, P2, a2, p) == Q2

        n_rec = bsgs_x(P, Q, r, a, p)
        n_prime_rec = bsgs_x(P2, Q2, r_prime, a2, p)
        ok &= n_rec == n
        ok &= n_prime_rec == n_prime
        e_solves += int(n_rec == n)
        twist_fresh_solves += int(n_prime_rec == n_prime)

        # Crossover candidates from E-side data only.
        t = p + 1 - r
        hits = 0
        for c in (n, -n, n + t, n - t, p + 1 - n, p + 1 + n):
            if mul(c % r_prime, P2, a2, p) == Q2:
                hits += 1
        crossover_solves += int(hits > 0)
        ok &= hits == 0
        all_ok = all_ok and ok

    runtime_s = time.perf_counter() - t0
    result = {
        "ok": bool(all_ok and e_solves == 20 and twist_fresh_solves == 20
                  and crossover_solves == 0 and runtime_s < 90),
        "n_instances": len(rows),
        "crossover_solves": crossover_solves,
        "e_solves": e_solves,
        "twist_fresh_solves": twist_fresh_solves,
        "all_verified": bool(all_ok),
        "runtime_s": runtime_s,
        "method": "independent pure-Python point counts, BSGS, and candidate search",
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()