#!/usr/bin/env python3
"""T-10379: Exact modular orthogonal-lattice LLL pseudorandomness test.

Pure standard-library deterministic verifier. For p in {1009, 2003, 3001, 4001,
5003, 6007}, d in {4, 6, 8}, m in {1, ..., 100}:
  - deterministically select prime-order curve y^2 = x^3 + x + b (smallest b)
  - deterministic minimal-x generator G
  - v_m = (x([m]G), ..., x([m+d-1]G)) mod p
  - exact integer basis of Lambda_p^perp(v_m) = {u in Z^d : u.v = 0 mod p}
  - exact-integer LLL (delta = 3/4, Fraction Gram-Schmidt)
  - verify det = p, orthogonality, and ||b1||_2 <= 2^((d-1)/4) p^(1/d)
  - compare rho_m = ||b1||_2 / p^(1/d) with 100 seeded uniform nonzero controls
    per cell: Welch z, Stouffer pooled Z, Pearson r(m, rho).
"""
import json
import math
import random
from fractions import Fraction

PRIMES = [1009, 2003, 3001, 4001, 5003, 6007]
DIMS = [4, 6, 8]
SHIFTS = 100
SEED = 10379


# ---------- number theory helpers ----------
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


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    c = pow(z, q, p)
    x = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        x = (x * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i
    return x


def curve_order(p, a, b):
    # #E(F_p) = p + 1 + sum_x legendre(x^3 + a x + b)
    s = 0
    for x in range(p):
        val = (x * x * x + a * x + b) % p
        if val == 0:
            continue
        leg = pow(val, (p - 1) // 2, p)
        s += 1 if leg == 1 else -1
    return p + 1 + s


# ---------- elliptic curve arithmetic (affine) ----------
def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def select_curve(p):
    a = 1
    b = 1
    while True:
        if (4 * a * a * a + 27 * b * b) % p != 0:
            r = curve_order(p, a, b)
            if is_prime(r):
                break
        b += 1
    # minimal x generator with 0 <= y <= (p-1)/2
    G = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            y = 0
        else:
            if pow(rhs, (p - 1) // 2, p) != 1:
                continue
            y = tonelli_shanks(rhs, p)
            y = min(y, p - y)
        G = (x, y)
        break
    assert G is not None
    assert (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0
    assert ec_mul(r, G, a, p) is None
    assert ec_mul(r - 1, G, a, p) == (G[0], (-G[1]) % p)
    return b, r, G


# ---------- lattice helpers ----------
def det_bareiss(M):
    n = len(M)
    A = [list(map(int, row)) for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    swap = i
                    break
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev
        prev = piv
        for i in range(k + 1, n):
            A[i][k] = 0
    return sign * A[n - 1][n - 1]


def orthogonal_basis(v, p):
    d = len(v)
    k = next(i for i in range(d) if v[i] % p != 0)
    inv_vk = pow(v[k] % p, p - 2, p)
    B = []
    for i in range(d):
        row = [0] * d
        if i == k:
            row[k] = p
        else:
            c = (-v[i] * inv_vk) % p
            row[i] = 1
            row[k] = c
        B.append(row)
    return B


def gs(B):
    n = len(B)
    dim = len(B[0])
    Bstar = []
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    Bnorm = []
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            dot = sum(Fraction(B[i][t]) * Bstar[j][t] for t in range(dim))
            m = dot / Bnorm[j]
            mu[i][j] = m
            v = [v[t] - m * Bstar[j][t] for t in range(dim)]
        Bstar.append(v)
        Bnorm.append(sum(x * x for x in v))
    return Bstar, mu, Bnorm


def nearest_int(x):
    # floor(x + 1/2), exact for Fraction
    return (2 * x.numerator + x.denominator) // (2 * x.denominator)


def lll(B, delta=Fraction(3, 4)):
    """Exact LLL with incremental Fraction Gram-Schmidt updates."""
    n = len(B)
    dim = len(B[0])
    B = [list(map(int, row)) for row in B]
    Bstar, mu, Bnorm = gs(B)
    k = 1
    iters = 0
    half = Fraction(1, 2)
    while k < n:
        iters += 1
        assert iters < 100000, "LLL nontermination"
        # size-reduce b_k against b_{k-1}, ..., b_0
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > half:
                q = nearest_int(mu[k][j])
                if q != 0:
                    B[k] = [B[k][t] - q * B[j][t] for t in range(dim)]
                    # Bstar unchanged; update mu row k for l <= j
                    for l in range(j):
                        mu[k][l] -= q * mu[j][l]
                    mu[k][j] -= q
        # Lovasz condition
        if Bnorm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * Bnorm[k - 1]:
            k += 1
        else:
            # swap b_{k-1} and b_k and update GS data incrementally
            muk = mu[k][k - 1]
            Bk = Bnorm[k]
            Bkm1 = Bnorm[k - 1]
            Bnew = Bk + muk * muk * Bkm1
            # rows i < k-1 unchanged; swap projections for rows k-1 and k
            for i in range(k - 1):
                a = mu[k - 1][i]
                mu[k - 1][i] = mu[k][i]
                mu[k][i] = a
            mu[k][k - 1] = muk * Bkm1 / Bnew
            # rows i > k: update coefficients for the two swapped GS vectors
            for i in range(k + 1, n):
                old_a = mu[i][k - 1]
                old_b = mu[i][k]
                mu[i][k - 1] = (old_a * muk * Bkm1 + old_b * Bk) / Bnew
                mu[i][k] = old_a - old_b * muk
            Bnorm[k - 1] = Bnew
            Bnorm[k] = Bk * Bkm1 / Bnew
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
    return B


def lattice_rho(v, p, d):
    B = orthogonal_basis(v, p)
    det0 = abs(det_bareiss(B))
    Bred = lll(B)
    det1 = abs(det_bareiss(Bred))
    orth = all(sum(row[t] * v[t] for t in range(d)) % p == 0 for row in Bred)
    norm2 = sum(x * x for x in Bred[0])
    # exact Hermite bound: (||b1||^2)^d <= 2^(d(d-1)/2) * p^2
    bound_ok = (norm2 ** d) <= (1 << (d * (d - 1) // 2)) * (p * p)
    rho = math.sqrt(norm2) / (p ** (1.0 / d))
    return rho, det0, det1, orth, bound_ok


def mean_std(xs):
    n = len(xs)
    m = sum(xs) / n
    var = sum((x - m) ** 2 for x in xs) / (n - 1)
    return m, math.sqrt(var)


def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxy = sum((xs[i] - mx) * (ys[i] - my) for i in range(n))
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    return sxy / math.sqrt(sxx * syy)


def main():
    violations = 0
    total_lattices = 0
    total_controls = 0
    cells = []
    curves_out = {}
    zs = []
    all_ok = True

    for p in PRIMES:
        b, r, G = select_curve(p)
        curves_out[str(p)] = {
            "p": p, "a": 1, "b": b, "r": r,
            "G": [G[0], G[1]],
            "r_is_prime": is_prime(r),
            "rG_is_O": ec_mul(r, G, 1, p) is None,
        }
        # x-coordinates of [k]G for k = 1 .. SHIFTS + max(DIMS) - 1
        max_k = SHIFTS + max(DIMS) - 1
        X = {}
        P = G
        for k in range(1, max_k + 1):
            assert P is not None
            X[k] = P[0]
            P = ec_add(P, G, 1, p)
        for d in DIMS:
            curve_rhos = []
            ctrl_rhos = []
            cell_viol = 0
            for m in range(1, SHIFTS + 1):
                v = [X[m + j] for j in range(d)]
                rho, det0, det1, orth, bound_ok = lattice_rho(v, p, d)
                total_lattices += 1
                if not (det0 == p and det1 == p and orth and bound_ok):
                    cell_viol += 1
                    violations += 1
                curve_rhos.append(rho)

            rng = random.Random(SEED + 100003 * p + 101 * d)
            for _ in range(SHIFTS):
                while True:
                    w = [rng.randrange(p) for _ in range(d)]
                    if any(x != 0 for x in w):
                        break
                rho, det0, det1, orth, bound_ok = lattice_rho(w, p, d)
                total_controls += 1
                if not (det0 == p and det1 == p and orth and bound_ok):
                    cell_viol += 1
                    violations += 1
                ctrl_rhos.append(rho)

            mc, sc = mean_std(curve_rhos)
            mr, sr = mean_std(ctrl_rhos)
            z = (mc - mr) / math.sqrt(sc * sc / SHIFTS + sr * sr / SHIFTS)
            zs.append(z)
            rcorr = pearson(list(range(1, SHIFTS + 1)), curve_rhos)
            ok_cell = (abs(z) <= 3.5) and (abs(rcorr) <= 0.35)
            if not ok_cell:
                all_ok = False
            cells.append({
                "p": p, "d": d,
                "curve_mean": mc, "curve_std": sc,
                "ctrl_mean": mr, "ctrl_std": sr,
                "welch_z": z, "pearson_r": rcorr,
                "violations": cell_viol,
                "passes_stat_criteria": ok_cell,
            })

    stouffer_z = sum(zs) / math.sqrt(len(zs))
    if abs(stouffer_z) > 2.5:
        all_ok = False
    if violations != 0:
        all_ok = False
    max_abs_z = max(abs(z) for z in zs)
    max_abs_r = max(abs(c["pearson_r"]) for c in cells)
    supported = all_ok and violations == 0 and len(cells) == 18
    result = {
        "ok": True,
        "task": "T-10379",
        "supported": supported,
        "total_curve_lattices": total_lattices,
        "total_control_lattices": total_controls,
        "violations": violations,
        "max_abs_welch_z": max_abs_z,
        "stouffer_Z": stouffer_z,
        "max_abs_pearson_r": max_abs_r,
        "curves": curves_out,
        "cells": cells,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
