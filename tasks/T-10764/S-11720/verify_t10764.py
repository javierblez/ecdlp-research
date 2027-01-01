#!/usr/bin/env python3
"""Exact rational LLL test on small-x discrete-log relation lattices (T-10764).

Deterministic. Uses SymPy's exact QQ DomainMatrix.lll for reduction and
independent Fraction arithmetic for all postcondition checks.
"""
import json
import math
import random
from fractions import Fraction

from sympy import Matrix, Rational

SEED = 10764
M_CONTROLS = 60
DELTA = Fraction(3, 4)

# (p, a, b, r, Gx, Gy)
CURVES = [
    (1009, 1, 14, 1013, 0, 425),
    (2003, 1, 20, 2083, 1, 45),
    (3001, 1, 31, 3067, 0, 1439),
    (4001, 1, 27, 4019, 1, 921),
    (5003, 1, 15, 5081, 2, 5),
    (6007, 1, 38, 6073, 0, 1881),
]
DIMS = [4, 6, 8]


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, a, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def group_order_by_count(p, a, b):
    total = p + 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += legendre(rhs, p)
    return total


def smallest_x_points(p, a, b, count):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) != 1:
            continue
        y = tonelli_shanks(rhs, p)
        y = min(y, p - y)
        pts.append((x, y))
        if len(pts) == count:
            break
    return pts


def certify_curve(p, a, b, r, G):
    assert is_prime(p), "p not prime"
    assert is_prime(r), "r not prime"
    assert r != p, "r equals p"
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    assert disc != 0, "singular curve"
    order = group_order_by_count(p, a, b)
    assert order == r, ("group order mismatch", p, order, r)
    assert ec_mul(r, G, a, p) is None, "rG != O"
    assert G is not None, "G is infinity"
    pts = smallest_x_points(p, a, b, 8)
    # exact dlog table over the prime-order subgroup
    table = {}
    cur = None
    for n in range(1, r):
        cur = ec_add(cur, G, a, p)
        table[cur] = n
    assert len(table) == r - 1
    dlogs = []
    for P in pts:
        assert P in table, "small-x point not in subgroup"
        k = table[P]
        assert 1 <= k <= r - 1
        assert ec_mul(k, G, a, p) == P
        dlogs.append(k)
    return {
        "p": p,
        "a": a,
        "b": b,
        "r": r,
        "G": list(G),
        "p_prime": True,
        "r_prime": True,
        "r_ne_p": True,
        "nonsingular": True,
        "group_order_equals_r": True,
        "rG_is_infinity": True,
        "small_x_points": [[x, y] for x, y in pts],
        "dlogs": dlogs,
    }


def build_relation_basis(r, ks):
    d = len(ks)
    inv_k1 = pow(ks[0], r - 2, r)
    B = [[0] * d for _ in range(d)]
    B[0][0] = r
    for i in range(1, d):
        B[i][0] = (-ks[i] * inv_k1) % r
        B[i][i] = 1
    return B


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def gram_schmidt(B):
    n = len(B)
    bstar = []
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    normsq = [Fraction(0) for _ in range(n)]
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][t]) * bstar[j][t] for t in range(n))
            mu[i][j] = num / normsq[j]
            v = [v[t] - mu[i][j] * bstar[j][t] for t in range(n)]
        bstar.append(v)
        normsq[i] = sum(x * x for x in v)
    return bstar, mu, normsq


def exact_lll(B, delta=DELTA):
    # SymPy's DomainMatrix.lll uses exact QQ Gram-Schmidt state updates
    # (no floating point) with a rational delta; here delta = 3/4 exactly.
    M = Matrix(B)
    R = M.lll(delta=Rational(delta.numerator, delta.denominator))
    return [[int(R[i, j]) for j in range(R.cols)] for i in range(R.rows)]


def det_exact(B):
    # Bareiss integer determinant on a copy
    n = len(B)
    M = [row[:] for row in B]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap = None
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    swap = i
                    break
            if swap is None:
                return 0
            M[k], M[swap] = M[swap], M[k]
            sign = -sign
        pivot = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * pivot - M[i][k] * M[k][j]) // prev
        prev = pivot
        for i in range(k + 1, n):
            M[i][k] = 0
    return sign * M[n - 1][n - 1]


def check_lattice(B, r, ks, d):
    """Verify all exact LLL invariants. Return (ok, violations, gamma1_squared_num)."""
    violations = []
    det = det_exact(B)
    if abs(det) != r:
        violations.append("det")
    for i, row in enumerate(B):
        if sum(row[j] * ks[j] for j in range(d)) % r != 0:
            violations.append("relation_row_%d" % i)
    _, mu, normsq = gram_schmidt(B)
    for i in range(d):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                violations.append("size_reduction_%d_%d" % (i, j))
    for k in range(1, d):
        if normsq[k] < (DELTA - mu[k][k - 1] * mu[k][k - 1]) * normsq[k - 1]:
            violations.append("lovasz_%d" % k)
    # Exact Minkowski-LLL bound:
    # ||b1||^2 <= 2^((d-1)/2) * r^(2/d), equivalently (||b1||^2)^d <= 2^(d(d-1)/2) r^2
    lhs = normsq[0].numerator ** d  # normsq[0] is integer-valued Fraction (den=1)
    rhs = (1 << (d * (d - 1) // 2)) * r * r
    if normsq[0].denominator != 1 or lhs > rhs:
        violations.append("minkowski_lll_bound")
    if all(len(row) == d for row in B) is False:
        violations.append("shape")
    if len(B) != d:
        violations.append("rank")
    return len(violations) == 0, violations, normsq[0]


def gamma1_for(B, r, d):
    normsq0 = sum(x * x for x in B[0])
    return math.sqrt(normsq0) / (r ** (1.0 / d))


def run_lattice(r, ks, d):
    B0 = build_relation_basis(r, ks)
    B = exact_lll(B0)
    ok, viol, normsq0 = check_lattice(B, r, ks, d)
    return B, ok, viol, normsq0


def main():
    certs = []
    cells = []
    total_lattices = 0
    total_violations = 0
    curve_violation_details = []

    rng = random.Random(SEED)

    for ci, (p, a, b, r, gx, gy) in enumerate(CURVES, start=1):
        cert = certify_curve(p, a, b, r, (gx, gy))
        certs.append(cert)
        for d in DIMS:
            ks = cert["dlogs"][:d]
            B, ok, viol, _ = run_lattice(r, ks, d)
            total_lattices += 1
            if not ok:
                total_violations += len(viol)
                curve_violation_details.append({"curve": ci, "d": d, "violations": viol})
            gamma_curve = gamma1_for(B, r, d)

            gammas = []
            for t in range(M_CONTROLS):
                kprime = rng.sample(range(1, r), d)
                Bc, okc, violc, _ = run_lattice(r, kprime, d)
                total_lattices += 1
                if not okc:
                    total_violations += len(violc)
                    curve_violation_details.append(
                        {"curve": ci, "d": d, "control": t, "violations": violc}
                    )
                gammas.append(gamma1_for(Bc, r, d))

            n = len(gammas)
            mu = sum(gammas) / n
            var = sum((g - mu) ** 2 for g in gammas) / (n - 1)
            sigma = math.sqrt(var)
            z = (gamma_curve - mu) / sigma if sigma > 0 else 0.0
            cells.append({
                "curve": ci,
                "p": p,
                "d": d,
                "r": r,
                "ks": ks,
                "gamma1": gamma_curve,
                "control_mean": mu,
                "control_std": sigma,
                "z": z,
                "control_n": n,
            })

    max_abs_z = max(abs(c["z"]) for c in cells)
    z_pool = sum(c["z"] for c in cells) / math.sqrt(len(cells))
    all_invariants_ok = total_violations == 0
    clause1 = all_invariants_ok
    clause2 = max_abs_z <= 3.0
    clause3 = abs(z_pool) <= 2.5
    hypothesis_supported = clause1 and clause2 and clause3

    out = {
        "ok": True,
        "task": "T-10764",
        "seed": SEED,
        "m_controls": M_CONTROLS,
        "delta": "3/4",
        "num_lattices": total_lattices,
        "total_violations": total_violations,
        "all_invariants_ok": all_invariants_ok,
        "max_abs_z": max_abs_z,
        "z_pool": z_pool,
        "clause_invariants": clause1,
        "clause_max_abs_z_le_3": clause2,
        "clause_abs_z_pool_le_2_5": clause3,
        "hypothesis_supported": hypothesis_supported,
        "curve_certificates": certs,
        "cells": cells,
        "violation_details": curve_violation_details,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
