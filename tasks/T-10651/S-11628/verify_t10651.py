#!/usr/bin/env python3
"""Verifier for T-10651: orthogonal-lattice LLL shortest-vector pseudorandomness
of x([j]Q) progressions on prime-order E(F_p) = y^2 = x^3 + x + b.

Pure standard library. Exact rational LLL (delta = 3/4), exact integer
determinants and exact orthogonality checks. Deterministic.
"""
import json
import math
import random
import sys
import time
from fractions import Fraction

PRIMES = [5003, 7001, 10007, 15013, 20011, 25013]
DIMS = [4, 6, 8]
M_TARGETS = 20
C_CONTROLS = 40
DELTA = Fraction(3, 4)


# ---------- number theory / elliptic curve ----------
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
    return 1 if r == 1 else -1


def tonelli_shanks(n, p):
    """Return one square root of n mod odd prime p, or None."""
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
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    c = pow(z, q, p)
    x = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        x = (x * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return x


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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    if k == 0 or P is None:
        return None
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def curve_point_count(p, a, b):
    s = 0
    for x in range(p):
        s += legendre((x * x * x + a * x + b) % p, p)
    return p + 1 + s


def certify_curve(p):
    """Minimal b>=1 with nonsingular E: y^2=x^3+x+b of prime order r != p;
    deterministic generator P with minimal x and minimal y."""
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = curve_point_count(p, 1, b)
            if is_prime(r) and r != p:
                break
        b += 1
    # minimal x with nonzero QR rhs; minimal y root
    for xP in range(p):
        rhs = (xP ** 3 + xP + b) % p
        if rhs == 0:
            continue
        if legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            yP = min(y, p - y)
            P = (xP, yP)
            break
    # sanity: r*P = O, P != O
    assert ec_mul(r, P, 1, p) is None
    assert not (4 + 27 * b * b) % p == 0
    return b, r, P


# ---------- lattice construction ----------
def build_basis(xs, p):
    d = len(xs)
    x1_inv = pow(xs[0] % p, -1, p)
    B = [[0] * d for _ in range(d)]
    B[0][0] = p
    for j in range(1, d):
        c = (-xs[j] * x1_inv) % p
        B[j][0] = c
        B[j][j] = 1
    return B


def det_int(M):
    """Exact integer determinant via Fraction Gaussian elimination."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                f = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= f * A[col][c]
    assert det.denominator == 1
    return det.numerator


def nearest_int(fr):
    """Deterministic nearest integer, ties away from zero."""
    if fr >= 0:
        return (fr + Fraction(1, 2)).__floor__()
    return -((-fr + Fraction(1, 2)).__floor__())


def gram_schmidt(B):
    n = len(B)
    m = len(B[0])
    bstar = []
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][k]) * bstar[j][k] for k in range(m))
            den = sum(bstar[j][k] * bstar[j][k] for k in range(m))
            mu[i][j] = num / den
            for k in range(m):
                v[k] -= mu[i][j] * bstar[j][k]
        bstar.append(v)
    return bstar, mu


def gram_schmidt_state(B):
    """Exact Gram-Schmidt state (bstar, mu, norm-squares)."""
    n = len(B)
    m = len(B[0])
    bstar = []
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    Bn = []
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][k]) * bstar[j][k] for k in range(m))
            mu[i][j] = num / Bn[j]
            for k in range(m):
                v[k] -= mu[i][j] * bstar[j][k]
        bstar.append(v)
        Bn.append(sum(x * x for x in v))
    return bstar, mu, Bn


def lll_reduce(B, delta=DELTA):
    """Exact rational LLL with incremental size-reduction / swap updates."""
    B = [row[:] for row in B]
    n = len(B)
    half = Fraction(1, 2)
    bstar, mu, Bn = gram_schmidt_state(B)
    k = 1
    while k < n:
        # Size reduction of b_k against b_{k-1}, ..., b_0.
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > half:
                q = nearest_int(mu[k][j])
                B[k] = [B[k][i] - q * B[j][i] for i in range(n)]
                for l in range(j):
                    mu[k][l] -= q * mu[j][l]
                mu[k][j] -= q
        # Lovasz condition.
        if Bn[k] >= (delta - mu[k][k - 1] ** 2) * Bn[k - 1]:
            k += 1
        else:
            # Swap rows k and k-1 and update exact Gram-Schmidt state.
            B[k], B[k - 1] = B[k - 1], B[k]
            mu0 = mu[k][k - 1]
            Bkm1 = Bn[k - 1]
            Bk = Bn[k]
            Bp = Bk + mu0 * mu0 * Bkm1
            mu_k_km1 = mu0 * Bkm1 / Bp
            Bn[k] = Bk * Bkm1 / Bp
            Bn[k - 1] = Bp
            for i in range(k + 1, n):
                t = mu[i][k]
                s = mu[i][k - 1]
                new_t = s - mu0 * t
                mu[i][k] = new_t
                mu[i][k - 1] = t + mu_k_km1 * new_t
            for j in range(k - 1):
                mu[k][j], mu[k - 1][j] = mu[k - 1][j], mu[k][j]
            mu[k][k - 1] = mu_k_km1
            k = max(k - 1, 1)
    return B


def verify_lll(Bred, xs, p, delta=DELTA):
    """Return (ok, violations list)."""
    d = len(Bred)
    v = []
    # orthogonality
    for i, row in enumerate(Bred):
        if sum(row[j] * xs[j] for j in range(d)) % p != 0:
            v.append(f"orthogonality_row_{i}")
    # determinant
    if abs(det_int(Bred)) != p:
        v.append("determinant")
    bstar, mu = gram_schmidt(Bred)
    # size reduction
    for i in range(d):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                v.append(f"size_reduction_{i}_{j}")
    # Lovasz
    for i in range(1, d):
        ni = sum(x * x for x in bstar[i])
        nim1 = sum(x * x for x in bstar[i - 1])
        if ni < (delta - mu[i][i - 1] ** 2) * nim1:
            v.append(f"lovasz_{i}")
    return (len(v) == 0), v


def norm_ratio(Bred, p, d):
    n2 = sum(x * x for x in Bred[0])
    return math.sqrt(n2) / (p ** (1.0 / d)), n2


# ---------- statistics ----------
def mean(v):
    return sum(v) / len(v)


def var_samp(v):
    m = mean(v)
    return sum((x - m) ** 2 for x in v) / (len(v) - 1)


def welch_z(a, b):
    ma, mb = mean(a), mean(b)
    va, vb = var_samp(a), var_samp(b)
    den = math.sqrt(va / len(a) + vb / len(b))
    return (ma - mb) / den if den != 0 else 0.0


def main():
    t0 = time.time()
    curves = {}
    for p in PRIMES:
        b, r, P = certify_curve(p)
        curves[p] = {"p": p, "a": 1, "b": b, "r": r, "P": list(P)}
        print(f"curve p={p} b={b} r={r} P={P}", flush=True)

    violations = 0
    violation_details = []
    total_curve_lattices = 0
    total_control_lattices = 0
    cells = []
    all_z = []

    for p in PRIMES:
        b = curves[p]["b"]
        r = curves[p]["r"]
        P = tuple(curves[p]["P"])
        for d in DIMS:
            curve_rhos = []
            curve_details = []
            for m in range(1, M_TARGETS + 1):
                k = 1 + ((1009 * m + 17) % (r - 2))
                # increment until x(Q) != 0 (and [j]Q != O for all j<=d)
                while True:
                    Q = ec_mul(k, P, 1, p)
                    ok_cond = Q is not None and Q[0] % p != 0
                    if ok_cond:
                        pts = [Q]
                        cur = Q
                        for j in range(2, d + 1):
                            cur = ec_add(cur, Q, 1, p)
                            if cur is None:
                                ok_cond = False
                                break
                            pts.append(cur)
                        if ok_cond:
                            xs = [pt[0] % p for pt in pts]
                            break
                    k += 1
                B = build_basis(xs, p)
                Bred = lll_reduce(B, DELTA)
                ok, v = verify_lll(Bred, xs, p, DELTA)
                total_curve_lattices += 1
                if not ok:
                    violations += 1
                    violation_details.append({"p": p, "d": d, "m": m, "type": "curve", "v": v})
                rho, n2 = norm_ratio(Bred, p, d)
                curve_rhos.append(rho)
                curve_details.append({"m": m, "k": k, "x": xs, "rho": rho, "n2": n2})

            # controls
            seed = 1000003 * p + 101 * d
            rng = random.Random(seed)
            ctrl_rhos = []
            for c in range(C_CONTROLS):
                xs = [rng.randrange(1, p)] + [rng.randrange(0, p) for _ in range(d - 1)]
                B = build_basis(xs, p)
                Bred = lll_reduce(B, DELTA)
                ok, v = verify_lll(Bred, xs, p, DELTA)
                total_control_lattices += 1
                if not ok:
                    violations += 1
                    violation_details.append({"p": p, "d": d, "c": c, "type": "control", "v": v})
                rho, _ = norm_ratio(Bred, p, d)
                ctrl_rhos.append(rho)

            mc = mean(curve_rhos)
            mr = mean(ctrl_rhos)
            z = welch_z(curve_rhos, ctrl_rhos)
            gh = math.sqrt(d / (2 * math.pi * math.e))
            ratio_gh = mc / gh
            all_z.append(z)
            cell = {
                "p": p,
                "d": d,
                "curve_mean": mc,
                "curve_std": math.sqrt(var_samp(curve_rhos)),
                "control_mean": mr,
                "control_std": math.sqrt(var_samp(ctrl_rhos)),
                "z": z,
                "GH": gh,
                "gh_ratio": ratio_gh,
                "curve_rhos": curve_rhos,
                "control_rhos": ctrl_rhos,
            }
            cells.append(cell)
            print(f"p={p} d={d} curve={mc:.4f} ctrl={mr:.4f} z={z:+.4f} "
                  f"GH_d={gh:.4f} ratio={ratio_gh:.4f}", flush=True)

    Z_pool = sum(all_z) / math.sqrt(len(all_z))
    max_abs_z = max(abs(z) for z in all_z)
    clause1 = violations == 0
    clause2 = max_abs_z <= 3.0
    clause3 = abs(Z_pool) <= 2.5
    clause4_cells = []
    for cell in cells:
        d = cell["d"]
        gh = math.sqrt(d / (2 * math.pi * math.e))
        lo, hi = 0.75 * gh, 1.35 * gh
        if not (lo <= cell["curve_mean"] <= hi):
            clause4_cells.append({"p": cell["p"], "d": d, "mean": cell["curve_mean"],
                                  "lo": lo, "hi": hi, "ratio": cell["curve_mean"] / gh})
    clause4 = len(clause4_cells) == 0
    clauses = {
        "clause1_zero_violations": clause1,
        "clause2_max_abs_z_le_3": clause2,
        "clause3_abs_Zpool_le_2.5": clause3,
        "clause4_all_cell_means_in_GH_band": clause4,
    }
    outcome = "supports" if all(clauses.values()) else "refutes"

    summary = {
        "task": "T-10651",
        "deterministic": True,
        "curves": {str(p): curves[p] for p in PRIMES},
        "n_curve_lattices": total_curve_lattices,
        "n_control_lattices": total_control_lattices,
        "violations": violations,
        "violation_details": violation_details[:20],
        "max_abs_z": max_abs_z,
        "Z_pool": Z_pool,
        "cells": cells,
        "clause4_failures": clause4_cells,
        "clauses": clauses,
        "outcome": outcome,
        "elapsed_sec": round(time.time() - t0, 3),
        "ok": True,
    }
    with open("results_t10651.json", "w") as f:
        json.dump(summary, f, indent=2)
    print("=== SUMMARY ===")
    print(json.dumps({k: v for k, v in summary.items() if k not in ("cells",)}, indent=2))
    print(json.dumps({"ok": True, "outcome": outcome, "violations": violations,
                      "max_abs_z": max_abs_z, "Z_pool": Z_pool,
                      "clauses": clauses}))


if __name__ == "__main__":
    main()
