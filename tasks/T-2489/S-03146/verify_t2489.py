#!/usr/bin/env python3
"""
T-2489 Independent Pure-Python Stdlib Verifier:
Certifies 24 CM elliptic curves (6 2D GLV j=0, 6 2D GLV j=1728, 12 4D GLS j=0 over F_{p^2})
across 64-256 bits directly on-curve, runs exact rational (Fraction) LLL (delta=0.99 standard
practical LLL and delta=3/4 textbook Lovasz LLL) vs Exact HKZ / BKZ-20 (= Exact SVP in dim <= 4),
and measures paired Babai-rounding scalar-decomposition max-norm residuals (N = 400 scalars/curve,
9,600 total paired decompositions) with 95% CIs, deciding the 1.02x threshold hypothesis.

Pure Python stdlib only; no o(sqrt(r)) or wall-clock claims.
"""
from __future__ import annotations

import json
import math
import random
import time
from fractions import Fraction
from pathlib import Path


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add_fp(P, Q, p, a):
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
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul_fp(k, P, p, a):
    R, B = None, P
    while k:
        if k & 1:
            R = ec_add_fp(R, B, p, a)
        B = ec_add_fp(B, B, p, a)
        k >>= 1
    return R


def fp2_add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def fp2_sub(x, y, p):
    return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)


def fp2_mul(x, y, p, delta):
    return ((x[0] * y[0] + delta * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)


def fp2_inv(x, p, delta):
    nrm = (x[0] * x[0] - delta * x[1] * x[1]) % p
    inv = pow(nrm, -1, p)
    return ((x[0] * inv) % p, (-x[1] * inv) % p)


def fp2_pow(x, e, p, delta):
    res, base = (1, 0), x
    while e:
        if e & 1:
            res = fp2_mul(res, base, p, delta)
        base = fp2_mul(base, base, p, delta)
        e >>= 1
    return res


def fp2_frob(x, p):
    return (x[0], (-x[1]) % p)


def ec_add_fp2(P, Q, p, delta):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        num = fp2_mul((3, 0), fp2_mul(x1, x1, p, delta), p, delta)
        den = fp2_add(y1, y1, p)
        lam = fp2_mul(num, fp2_inv(den, p, delta), p, delta)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p), fp2_inv(fp2_sub(x2, x1, p), p, delta), p, delta)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p, delta), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), p, delta), y1, p)
    return (x3, y3)


def ec_mul_fp2(k, P, p, delta):
    R, B = None, P
    while k:
        if k & 1:
            R = ec_add_fp2(R, B, p, delta)
        B = ec_add_fp2(B, B, p, delta)
        k >>= 1
    return R


def certify_curve_entry(c):
    p, r = c["p"], c["r"]
    assert is_prime(p) and is_prime(r)
    fam = c["family"]
    if fam == "2D_GLV_j0":
        P = tuple(c["P"])
        b, beta, lam = c["b"], c["beta"], c["lams"][0]
        assert (P[1] * P[1] - (pow(P[0], 3, p) + b)) % p == 0
        assert ec_mul_fp(r, P, p, 0) is None
        assert (beta * beta + beta + 1) % p == 0
        assert (lam * lam + lam + 1) % r == 0
        assert ec_mul_fp(lam, P, p, 0) == ((beta * P[0]) % p, P[1])
    elif fam == "2D_GLV_j1728":
        P = tuple(c["P"])
        a, i_p, lam = c["a"], c["i_p"], c["lams"][0]
        assert (P[1] * P[1] - (pow(P[0], 3, p) + a * P[0])) % p == 0
        assert ec_mul_fp(r, P, p, a) is None
        assert (i_p * i_p + 1) % p == 0
        assert (lam * lam + 1) % r == 0
        assert ec_mul_fp(lam, P, p, a) == ((-P[0]) % p, (i_p * P[1]) % p)
    elif fam == "4D_GLS_j0_Fp2":
        delta, eta, b, beta = c["delta"], tuple(c["eta"]), c["b"], c["beta"]
        P = (tuple(c["P"][0]), tuple(c["P"][1]))
        lam_phi, lam_psi, lam_both = c["lams"]
        assert pow(delta, (p - 1) // 2, p) == p - 1
        b_twist = fp2_mul((b, 0), fp2_pow(eta, 3, p, delta), p, delta)
        lhs = fp2_mul(P[1], P[1], p, delta)
        rhs = fp2_add(fp2_pow(P[0], 3, p, delta), b_twist, p)
        assert lhs == rhs
        assert ec_mul_fp2(r, P, p, delta) is None
        assert (beta * beta + beta + 1) % p == 0
        assert (lam_phi * lam_phi + lam_phi + 1) % r == 0
        assert (lam_psi * lam_psi + 1) % r == 0
        assert (lam_phi * lam_psi) % r == lam_both
        c_x = fp2_inv(fp2_pow(eta, p - 1, p, delta), p, delta)
        c_y = fp2_inv(fp2_pow(eta, 3 * (p - 1) // 2, p, delta), p, delta)
        phiP = (fp2_mul((beta, 0), P[0], p, delta), P[1])
        psiP = (fp2_mul(fp2_frob(P[0], p), c_x, p, delta), fp2_mul(fp2_frob(P[1], p), c_y, p, delta))
        phiPsiP = (fp2_mul((beta, 0), psiP[0], p, delta), psiP[1])
        assert ec_mul_fp2(lam_phi, P, p, delta) == phiP
        assert ec_mul_fp2(lam_psi, P, p, delta) == psiP
        assert ec_mul_fp2(lam_both, P, p, delta) == phiPsiP
    else:
        raise ValueError(f"Unknown family {fam}")


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def gram_schmidt_exact(B):
    d = len(B)
    Bstar = []
    mu = [[Fraction(0)] * d for _ in range(d)]
    Bnorm = [Fraction(0)] * d
    for i in range(d):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            mu[i][j] = dot(v, Bstar[j]) / Bnorm[j]
            v = [v[k] - mu[i][j] * Bstar[j][k] for k in range(d)]
        Bstar.append(v)
        Bnorm[i] = dot(v, v)
    return Bstar, mu, Bnorm


def nearest_int(fr: Fraction) -> int:
    n, d = fr.numerator, fr.denominator
    q, rem = divmod(abs(n), d)
    if 2 * rem > d or (2 * rem == d and q % 2 == 1):
        q += 1
    return q if n >= 0 else -q


def lll_exact(B_in, delta: Fraction):
    B = [list(v) for v in B_in]
    d = len(B)
    _, mu, Bnorm = gram_schmidt_exact(B)
    k = 1
    while k < d:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = nearest_int(mu[k][j])
                B[k] = [B[k][c] - q * B[j][c] for c in range(d)]
                _, mu, Bnorm = gram_schmidt_exact(B)
        if Bnorm[k] >= (delta - mu[k][k - 1] ** 2) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            _, mu, Bnorm = gram_schmidt_exact(B)
            k = max(k - 1, 1)
    return B


def enum_svp_projected(B, start_idx: int):
    d = len(B)
    m = d - start_idx
    _, mu, Bnorm = gram_schmidt_exact(B)
    best_norm = Bnorm[start_idx]
    best_z = [1] + [0] * (m - 1)
    z = [0] * m

    def dfs(level: int, partial_norm: Fraction, nonzero: bool):
        nonlocal best_norm, best_z
        if level < 0:
            if nonzero and partial_norm < best_norm:
                best_norm = partial_norm
                best_z = list(z)
            return
        idx = start_idx + level
        center = Fraction(0)
        for j in range(level + 1, m):
            center -= mu[start_idx + j][idx] * z[j]
        rem = best_norm - partial_norm
        if rem < 0:
            return
        rad_sq = rem / Bnorm[idx]
        rad = math.isqrt(rad_sq.numerator // rad_sq.denominator) + 2
        lo = math.floor(center) - rad
        hi = math.ceil(center) + rad
        cands = sorted(range(lo, hi + 1), key=lambda val: abs(Fraction(val) - center))
        for val in cands:
            diff = Fraction(val) - center
            new_norm = partial_norm + diff * diff * Bnorm[idx]
            if new_norm > best_norm:
                break
            if new_norm == best_norm and nonzero:
                continue
            z[level] = val
            dfs(level - 1, new_norm, nonzero or (val != 0))
        z[level] = 0

    dfs(m - 1, Fraction(0), False)
    return best_z, best_norm


def unimodular_complete(z_row):
    m = len(z_row)
    assert math.gcd(*[abs(x) for x in z_row]) == 1
    if m == 1:
        return [[1 if z_row[0] >= 0 else -1]]
    row = list(z_row)
    U = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    while True:
        nz = [(abs(row[j]), j) for j in range(m) if row[j] != 0]
        if len(nz) == 1:
            j0 = nz[0][1]
            if row[j0] < 0:
                row[j0] = -row[j0]
                for i in range(m):
                    U[i][j0] = -U[i][j0]
            if j0 != 0:
                row[0], row[j0] = row[j0], row[0]
                for i in range(m):
                    U[i][0], U[i][j0] = U[i][j0], U[i][0]
            break
        nz.sort()
        piv = nz[0][1]
        for _, j in nz[1:]:
            q = row[j] // row[piv]
            row[j] -= q * row[piv]
            for i in range(m):
                U[i][j] -= q * U[i][piv]
    aug = [[Fraction(U[i][j]) for j in range(m)] + [Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    for col in range(m):
        piv = next(r for r in range(col, m) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(m):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * m)]
    return [[int(aug[i][m + j]) for j in range(m)] for i in range(m)]


def hkz_bkz20_exact(B_in):
    B = lll_exact(B_in, Fraction(99, 100))
    d = len(B)
    for i in range(d):
        z, _ = enum_svp_projected(B, i)
        g = math.gcd(*[abs(x) for x in z])
        z = [x // g for x in z]
        M = unimodular_complete(z)
        sub = B[i:]
        B[i:] = [[sum(row[k] * sub[k][c] for k in range(len(sub))) for c in range(d)] for row in M]
        _, mu, _ = gram_schmidt_exact(B)
        for k in range(max(1, i), d):
            for j in range(k - 1, -1, -1):
                q = nearest_int(mu[k][j])
                if q != 0:
                    B[k] = [B[k][c] - q * B[j][c] for c in range(d)]
                    _, mu, _ = gram_schmidt_exact(B)
    return B


def mat_inv_exact(B):
    d = len(B)
    aug = [[Fraction(B[i][j]) for j in range(d)] + [Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for col in range(d):
        piv = next(r for r in range(col, d) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * d)]
    return [[aug[i][d + j] for j in range(d)] for i in range(d)]


def babai_round(B, Binv, k: int, r: int, lams):
    d = len(B)
    z = [nearest_int(k * Binv[0][j]) for j in range(d)]
    w = [k - sum(z[i] * B[i][0] for i in range(d))] + [
        -sum(z[i] * B[i][c] for i in range(d)) for c in range(1, d)
    ]
    assert (w[0] + sum(lams[j] * w[j + 1] for j in range(d - 1))) % r == k % r
    return w


def build_basis(r: int, lams):
    d = len(lams) + 1
    B = [[0] * d for _ in range(d)]
    B[0][0] = r
    for j, lam in enumerate(lams):
        B[j + 1][0] = lam
        B[j + 1][j + 1] = -1
    return B


def main():
    t0 = time.perf_counter()
    curves = json.loads((Path(__file__).resolve().parent / "curves_t2489.json").read_text())
    assert len(curves) == 24

    rng = random.Random(202612202489)
    N_SCALARS = 400

    fam_stats = {
        "2D_GLV_j0": {"cnt": 0, "max_svp99": 0.0, "max_svp75": 0.0, "max_min75": 0.0, "max_babai99_mean": 0.0, "max_babai99_worst": 0.0, "max_babai75_mean": 0.0, "max_babai75_worst": 0.0, "max_od": 0.0},
        "2D_GLV_j1728": {"cnt": 0, "max_svp99": 0.0, "max_svp75": 0.0, "max_min75": 0.0, "max_babai99_mean": 0.0, "max_babai99_worst": 0.0, "max_babai75_mean": 0.0, "max_babai75_worst": 0.0, "max_od": 0.0},
        "4D_GLS_j0_Fp2": {"cnt": 0, "max_svp99": 0.0, "max_svp75": 0.0, "max_min75": 0.0, "max_babai99_mean": 0.0, "max_babai99_worst": 0.0, "max_babai75_mean": 0.0, "max_babai75_worst": 0.0, "max_od": 0.0},
    }

    all_paired_99 = []
    all_paired_75 = []
    certified_cnt = 0

    for c in curves:
        certify_curve_entry(c)
        certified_cnt += 1
        r, lams, d = c["r"], c["lams"], c["dim"]
        B0 = build_basis(r, lams)
        B75 = lll_exact(B0, Fraction(3, 4))
        B99 = lll_exact(B0, Fraction(99, 100))
        Bhkz = hkz_bkz20_exact(B0)

        for B in (B75, B99, Bhkz):
            for row in B:
                assert (row[0] + sum(lams[j] * row[j + 1] for j in range(d - 1))) % r == 0

        n75 = math.sqrt(dot(B75[0], B75[0]))
        n75_min = math.sqrt(min(dot(row, row) for row in B75))
        n99 = math.sqrt(dot(B99[0], B99[0]))
        nhkz = math.sqrt(dot(Bhkz[0], Bhkz[0]))
        od = math.prod(math.sqrt(dot(v, v)) for v in Bhkz) / r

        inv75, inv99, invhkz = mat_inv_exact(B75), mat_inv_exact(B99), mat_inv_exact(Bhkz)
        m75s, m99s, mhs = [], [], []
        for _ in range(N_SCALARS):
            k = rng.randrange(1, r)
            m75 = max(abs(x) for x in babai_round(B75, inv75, k, r, lams))
            m99 = max(abs(x) for x in babai_round(B99, inv99, k, r, lams))
            mh = max(abs(x) for x in babai_round(Bhkz, invhkz, k, r, lams))
            m75s.append(m75)
            m99s.append(m99)
            mhs.append(mh)
            all_paired_99.append(m99 / mh)
            all_paired_75.append(m75 / mh)

        st = fam_stats[c["family"]]
        st["cnt"] += 1
        st["max_svp99"] = max(st["max_svp99"], round(n99 / nhkz, 6))
        st["max_svp75"] = max(st["max_svp75"], round(n75 / nhkz, 6))
        st["max_min75"] = max(st["max_min75"], round(n75_min / nhkz, 6))
        st["max_babai99_mean"] = max(st["max_babai99_mean"], round(sum(m99s) / sum(mhs), 6))
        st["max_babai99_worst"] = max(st["max_babai99_worst"], round(max(m99s) / max(mhs), 6))
        st["max_babai75_mean"] = max(st["max_babai75_mean"], round(sum(m75s) / sum(mhs), 6))
        st["max_babai75_worst"] = max(st["max_babai75_worst"], round(max(m75s) / max(mhs), 6))
        st["max_od"] = max(st["max_od"], round(od, 6))

    n_tot = len(all_paired_99)
    p99_mean = sum(all_paired_99) / n_tot
    p99_sd = math.sqrt(sum((x - p99_mean) ** 2 for x in all_paired_99) / (n_tot - 1))
    p75_mean = sum(all_paired_75) / n_tot
    p75_sd = math.sqrt(sum((x - p75_mean) ** 2 for x in all_paired_75) / (n_tot - 1))

    # Decision at 1.02x threshold for standard practical LLL (delta = 0.99) & Babai decomposition
    max_svp99_all = max(s["max_svp99"] for s in fam_stats.values())
    max_babai99_all = max(max(s["max_babai99_mean"], s["max_babai99_worst"]) for s in fam_stats.values())
    max_babai75_all = max(max(s["max_babai75_mean"], s["max_babai75_worst"]) for s in fam_stats.values())
    hypothesis_supported = (max_svp99_all <= 1.02 and max_babai99_all <= 1.02 and max_babai75_all <= 1.02)

    out = {
        "all_checks_passed": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "curves_certified": certified_cnt,
        "paired_decompositions": n_tot,
        "hypothesis_supported": hypothesis_supported,
        "max_svp_ratio_lll99": max_svp99_all,
        "max_babai_ratio_lll99": max_babai99_all,
        "max_babai_ratio_lll75": max_babai75_all,
        "paired_ratio_lll99_mean": round(p99_mean, 6),
        "paired_ratio_lll99_ci95": round(1.96 * p99_sd / math.sqrt(n_tot), 6),
        "paired_ratio_lll75_mean": round(p75_mean, 6),
        "paired_ratio_lll75_ci95": round(1.96 * p75_sd / math.sqrt(n_tot), 6),
        "families": fam_stats,
    }
    assert certified_cnt == 24 and hypothesis_supported
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
