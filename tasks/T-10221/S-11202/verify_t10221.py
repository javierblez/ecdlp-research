#!/usr/bin/env python3
"""T-10221: Short-relation lattice uniformity of smallest-x points on prime-order curves.

Pure-stdlib exact experiment:
  * deterministic certification of 6 prime-order short-Weierstrass curves E/F_p,
    p in [1009, 8009], r = |E(F_p)| prime;
  * d in {4,6,8} smallest-x affine points with canonical y <= (p-1)/2;
  * exact discrete logs a_i = log_{P_1}(P_i) mod r by BSGS;
  * exact integer basis of Lambda(r; a_1,...,a_d), det = r;
  * exact-rational LLL (delta = 3/4) with round() size reduction;
  * verify group relation sum b_{1,i} P_i = O and exact LLL Hermite bound;
  * compare normalized shortest length gamma = ||b_1|| / GH(d,r) against 50
    seeded uniformly random nonzero d-tuples in (Z/rZ)^d per (E,d) cell.
"""

import json
import math
import random
from fractions import Fraction

SEED = 20261230
DELTA = Fraction(3, 4)
DIMS = (4, 6, 8)
N_RANDOM = 50
P_MIN = 1009
P_MAX = 8009


# ---------------------------- basic number theory ----------------------------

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


def next_prime(n):
    while not is_prime(n):
        n += 1
    return n


def legendre_symbol(a, p):
    """Return 0, 1, or p-1 (i.e. -1) for a mod p."""
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else p - 1


def mod_sqrt(a, p):
    """Tonelli-Shanks square root of a quadratic residue mod odd prime p."""
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre_symbol(z, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


# ---------------------------- elliptic curve group ----------------------------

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
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def count_points(p, a, b):
    """Exact #E(F_p) = p + 1 + sum_x legendre(x^3 + a x + b)."""
    total = p + 1
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        ls = legendre_symbol(f, p)
        if ls == 1:
            total += 1
        elif ls == p - 1:
            total -= 1
    return total


def smallest_x_points(p, a, b, count):
    """First `count` affine points sorted by x, with canonical 0 <= y <= (p-1)/2."""
    pts = []
    half = (p - 1) // 2
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if f == 0:
            continue
        if legendre_symbol(f, p) == 1:
            y = mod_sqrt(f, p)
            if y > half:
                y = p - y
            if y <= half:
                pts.append((x, y))
                if len(pts) == count:
                    break
    return pts


def certifying_curves(n_curves=6):
    """Deterministically find n_curves prime-order curves p in [P_MIN, P_MAX]."""
    curves = []
    p = P_MIN
    while len(curves) < n_curves and p <= P_MAX:
        p = next_prime(p)
        if p > P_MAX:
            break
        a = 1
        b = 1
        while b <= 60:
            disc = (4 * a * a * a + 27 * b * b) % p
            if disc != 0:
                r = count_points(p, a, b)
                if r > 3 and is_prime(r):
                    curves.append((p, a, b, r))
                    break
            b += 1
        p += 1
    return curves


# ---------------------------- exact LLL / lattices ----------------------------

def gram_schmidt(B):
    n = len(B)
    d = len(B[0])
    Bstar = [[Fraction(0)] * d for _ in range(n)]
    mu = [[Fraction(0)] * n for _ in range(n)]
    norm2 = [Fraction(0)] * n
    for i in range(n):
        vi = [Fraction(x) for x in B[i]]
        for j in range(i):
            dot = sum(Fraction(B[i][k]) * Bstar[j][k] for k in range(d))
            mu[i][j] = dot / norm2[j]
            m = mu[i][j]
            if m:
                vi = [vi[k] - m * Bstar[j][k] for k in range(d)]
        mu[i][i] = Fraction(1)
        Bstar[i] = vi
        norm2[i] = sum(v * v for v in vi)
    return Bstar, mu, norm2


def nearest_int(x):
    """Nearest integer to Fraction x (banker's rounding on exact ties)."""
    return round(x)


def lll_exact(B, delta=DELTA):
    """Exact-rational LLL on rows of integer matrix B.

    Both size reductions and swaps update the exact Gram-Schmidt data
    incrementally (no floating point anywhere), so every operation is a
    unimodular integer row operation and the LLL invariants hold exactly.
    """
    B = [list(row) for row in B]
    n = len(B)
    d = len(B[0])
    Bstar, mu, norm2 = gram_schmidt(B)
    k = 1
    swaps = 0
    while k < n:
        # size reduction of b_k against b_{k-1}, ..., b_0
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = nearest_int(mu[k][j])
                if q != 0:
                    B[k] = [B[k][i] - q * B[j][i] for i in range(d)]
                    # Bstar unchanged; update only mu[k][l] for l <= j
                    for l in range(j + 1):
                        mu[k][l] -= q * mu[j][l]
        # Lovasz condition
        if norm2[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norm2[k - 1]:
            k += 1
        else:
            # exact incremental swap of rows k-1 and k (Cohen LLL update)
            m = mu[k][k - 1]
            Bn = norm2[k - 1]
            Cn = norm2[k]
            Dn = Cn + m * m * Bn
            B[k], B[k - 1] = B[k - 1], B[k]
            # update coefficient rows i > k before overwriting mu[k]
            for i in range(k + 1, n):
                a = mu[i][k - 1]
                b = mu[i][k]
                mu[i][k - 1] = (m * Bn * a + Cn * b) / Dn
                mu[i][k] = a - m * b
            for j in range(k - 1):
                mu[k - 1][j], mu[k][j] = mu[k][j], mu[k - 1][j]
            mu[k][k - 1] = m * Bn / Dn
            # update Bstar rows k-1 and k
            old_u = Bstar[k - 1]
            old_w = Bstar[k]
            Bstar[k - 1] = [m * old_u[c] + old_w[c] for c in range(d)]
            Bstar[k] = [(Cn * old_u[c] - m * Bn * old_w[c]) / Dn
                        for c in range(d)]
            norm2[k - 1] = Dn
            norm2[k] = Bn * Cn / Dn
            swaps += 1
            if swaps > 200000:
                raise RuntimeError("LLL swap limit exceeded")
            k = max(k - 1, 1)
    return B


def det_exact(M):
    """Exact determinant using Fraction Gaussian elimination."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                factor = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= factor * A[col][c]
    return det


def relation_basis(r, avec):
    """Basis with first row (r,0,...,0), row i has (-a_i*a_1^-1 mod r) in col 1
    and 1 in column i (i = 2..d).  Row convention: d rows, d columns."""
    d = len(avec)
    a1_inv = pow(avec[0] % r, r - 2, r)
    B = [[0] * d for _ in range(d)]
    B[0][0] = r
    for i in range(1, d):
        B[i][0] = (-avec[i] * a1_inv) % r
        B[i][i] = 1
    return B


def shortest_norm2(B):
    return sum(x * x for x in B[0])


def gh(d, r):
    return (math.pi ** -0.5) * (math.gamma(d / 2.0 + 1.0) ** (1.0 / d)) * (r ** (1.0 / d))


# ---------------------------- discrete log (BSGS) ----------------------------

def bsgs_prepare(P, r, a, p):
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    for j in range(m):
        table.setdefault(cur, j)
        cur = ec_add(cur, P, a, p)
    step = ec_neg(ec_mul(m, P, a, p), p)
    return m, table, step


def bsgs_log(Q, r, a, p, prep):
    m, table, step = prep
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % r
        gamma = ec_add(gamma, step, a, p)
    raise RuntimeError("BSGS failed")


# ---------------------------- main experiment ----------------------------

def main():
    curves = certifying_curves(6)
    assert len(curves) == 6, "failed to find 6 prime-order curves"

    rng = random.Random(SEED)
    records = []
    cell_zs = []
    violations = []
    certified = []

    for (p, a, b, r) in curves:
        pts = smallest_x_points(p, a, b, max(DIMS))
        P1 = pts[0]
        # certify P1 has order r (r prime and P1 != O)
        assert ec_mul(r, P1, a, p) is None
        certified.append({"p": p, "a": a, "b": b, "r": r, "P1": list(P1),
                          "p_prime": is_prime(p), "r_prime": is_prime(r)})

        prep = bsgs_prepare(P1, r, a, p)
        dlogs = []
        for P in pts:
            ai = bsgs_log(P, r, a, p, prep)
            dlogs.append(ai)
        # sanity: dlogs[0] == 1
        if dlogs[0] != 1:
            violations.append("P1 dlog != 1")
        for i, P in enumerate(pts):
            if ec_mul(dlogs[i], P1, a, p) != P:
                violations.append("dlog check failed")

        for d in DIMS:
            pts_d = pts[:d]
            avec = dlogs[:d]
            B = relation_basis(r, avec)
            detB = det_exact(B)
            if abs(detB) != r:
                violations.append("det != r for curve %d d=%d" % (p, d))
            Bred = lll_exact(B)
            detBred = det_exact(Bred)
            if abs(detBred) != r:
                violations.append("reduced det != r for curve %d d=%d" % (p, d))
            b1 = Bred[0]
            # exact group relation sum b1_i P_i = O
            R = None
            for coef, P in zip(b1, pts_d):
                R = ec_add(R, ec_mul(coef % r, P, a, p), a, p)
            if R is not None:
                violations.append("group relation failed curve %d d=%d" % (p, d))
            norm2 = shortest_norm2(Bred)
            # exact Hermite bound: ||b1||_2^2 <= 2^((d-1)/2) r^(2/d)
            # raise positive sides to power d: norm2^d <= 2^(d(d-1)/2) r^2
            hermite_ok = (norm2 ** d) <= (1 << (d * (d - 1) // 2)) * (r * r)
            if not hermite_ok:
                violations.append("Hermite bound failed curve %d d=%d" % (p, d))
            gamma_act = math.sqrt(norm2) / gh(d, r)

            # null model: 50 seeded uniformly random nonzero d-tuples
            rand_gammas = []
            for _ in range(N_RANDOM):
                ra = [rng.randrange(1, r) for _ in range(d)]
                Br = relation_basis(r, ra)
                Brred = lll_exact(Br)
                rand_gammas.append(math.sqrt(shortest_norm2(Brred)) / gh(d, r))
            mean_r = sum(rand_gammas) / N_RANDOM
            var_r = sum((g - mean_r) ** 2 for g in rand_gammas) / (N_RANDOM - 1)
            sd_r = math.sqrt(var_r)
            z = (gamma_act - mean_r) / sd_r if sd_r > 0 else 0.0
            cell_zs.append(z)
            records.append({
                "p": p, "a": a, "b": b, "r": r, "d": d,
                "avec": avec,
                "b1": b1,
                "det": int(detBred),
                "det_original": int(detB),
                "group_relation_ok": R is None,
                "hermite_ok": hermite_ok,
                "norm": math.sqrt(norm2),
                "gamma_actual": gamma_act,
                "gh": gh(d, r),
                "rand_mean": mean_r,
                "rand_sd": sd_r,
                "z": z,
            })

    n_cells = len(cell_zs)
    pooled_z = sum(cell_zs) / math.sqrt(n_cells)
    max_abs_z = max(abs(z) for z in cell_zs)
    # support uniformity if pooled two-sided |Z| <= 2.5 and zero violations
    supports = (abs(pooled_z) <= 2.5) and (len(violations) == 0)

    out = {
        "ok": True,
        "seed": SEED,
        "n_curves": len(curves),
        "n_cells": n_cells,
        "n_random": N_RANDOM,
        "violations": violations,
        "certified_curves": certified,
        "pooled_z_stouffer": pooled_z,
        "max_abs_cell_z": max_abs_z,
        "pooled_threshold": 2.5,
        "uniformity_supported": supports,
        "cells": records,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
