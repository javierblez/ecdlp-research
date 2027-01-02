#!/usr/bin/env python3
"""T-11156: Kannan-embedding LLL Hidden Number Problem phase transition under
elliptic-curve x-coordinate multipliers.

Pure stdlib deterministic verifier on three certified 20-bit prime-order curves:
  E1/F_1048583: y^2=x^3+2x+22, r=1048799, P=(1,1048578)
  E2/F_1200007: y^2=x^3+x+29,  r=1201141, P=(3,536536)
  E3/F_1500007: y^2=x^3+x+3,   r=1501481, P=(3,1478339)
l=4, d in {5,6,7,8}, N=100 paired trials (EC-x vs SHA-256 control):
exact integer Kannan matrix M, target membership & det checks, exact rational
LLL (delta=3/4), recovery counts, two-proportion z, Stouffer Z_pool, mean
Hermite gamma ratios and Welch SE differences.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
from fractions import Fraction

CURVES = [
    ("E1", 1048583, 2, 22, 1048799, (1, 1048578)),
    ("E2", 1200007, 1, 29, 1201141, (3, 536536)),
    ("E3", 1500007, 1, 3, 1501481, (3, 1478339)),
]
ELL = 4
DS = (5, 6, 7, 8)
N_TRIALS = 100
DELTA = Fraction(3, 4)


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


def sha_int(s):
    return int.from_bytes(hashlib.sha256(s.encode("ascii")).digest(), "big")


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, p, a)
        A = ec_add(A, A, p, a)
        k >>= 1
    return R


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return p + 1 + sum(chi[(x * x % p * x + a * x + b) % p]
                       for x in range(p))


def build_xvals(P, p, a, n):
    xv = [0] * (n + 1)
    cur = P
    for k in range(1, n + 1):
        xv[k] = cur[0]
        cur = ec_add(cur, P, p, a)
    return xv


def nearest_int(x):
    q = x.numerator // x.denominator
    if x - q >= Fraction(1, 2):
        q += 1
    return q


def gram_schmidt(b):
    n = len(b)
    m = len(b[0])
    bstar = []
    mu = [[Fraction(0)] * n for _ in range(n)]
    norms = []
    for i in range(n):
        bi = [Fraction(x) for x in b[i]]
        for j in range(i):
            dot = sum(Fraction(b[i][k]) * bstar[j][k] for k in range(m))
            muij = dot / norms[j]
            mu[i][j] = muij
            bi = [bi[k] - muij * bstar[j][k] for k in range(m)]
        bstar.append(bi)
        norms.append(sum(x * x for x in bi))
    return bstar, mu, norms


def lll_reduce(original):
    b = [row[:] for row in original]
    n = len(b)
    _, mu, norms = gram_schmidt(b)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = nearest_int(mu[k][j])
            if q:
                b[k] = [b[k][t] - q * b[j][t] for t in range(n)]
                for l in range(j):
                    mu[k][l] -= q * mu[j][l]
                mu[k][j] -= q
        if norms[k] >= (DELTA - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            mu0 = mu[k][k - 1]
            Bp = norms[k - 1]
            Bk = norms[k]
            newB = Bk + mu0 * mu0 * Bp
            newmu = mu0 * Bp / newB
            ratio = Bk / newB
            b[k], b[k - 1] = b[k - 1], b[k]
            for i in range(k - 1):
                mu[k][i], mu[k - 1][i] = mu[k - 1][i], mu[k][i]
            for i in range(k + 1, n):
                oa = mu[i][k - 1]
                ob = mu[i][k]
                mu[i][k - 1] = oa * newmu + ob * ratio
                mu[i][k] = oa - ob * mu0
            mu[k][k - 1] = newmu
            norms[k - 1] = newB
            norms[k] = Bp * Bk / newB
            k = max(k - 1, 1)
    return b


def check_lll(B):
    _, mu, norms = gram_schmidt(B)
    n = len(B)
    size_bad = sum(1 for i in range(n) for j in range(i)
                   if abs(mu[i][j]) > Fraction(1, 2))
    lov_bad = sum(1 for i in range(1, n)
                  if norms[i] < (DELTA - mu[i][i - 1] ** 2) * norms[i - 1])
    return size_bad, lov_bad


def det_exact(M):
    """Exact integer determinant via Bareiss fraction-free elimination."""
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        akk = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * akk - A[i][k] * A[k][j]) // prev
        prev = akk
    return sign * A[n - 1][n - 1]


def alpha_of(p, d, k):
    return (sha_int(f"sec:{p}:{d}:{ELL}:{k}") % (r_global - 1)) + 1 if False else None


def make_instance(cname, p, a, r, d, family, k, xvals):
    scale = 1 << (ELL + 1)
    alpha = (sha_int(f"sec:{p}:{d}:{ELL}:{k}") % (r - 1)) + 1
    if family == "EC":
        s = 1 + k * d
        ts = []
        idx = s
        advances = 0
        for _ in range(d):
            while True:
                t = xvals[idx] % r
                if t != 0:
                    break
                idx += 1
                advances += 1
            ts.append(t)
            idx += 1
    else:
        advances = 0
        ts = [((sha_int(f"ctrl:{p}:{d}:{ELL}:{k}:{i}") % (r - 1)) + 1)
              for i in range(1, d + 1)]
    ws = []
    es = []
    for t in ts:
        y = (alpha * t) % r
        q = ((1 << ELL) * y) // r
        w = ((2 * q + 1) * r) // (1 << (ELL + 1))
        ws.append(w)
        es.append(y - w)
    M = [[0] * (d + 2) for _ in range(d + 2)]
    for i in range(d):
        M[i][i] = scale * r
    for j in range(d):
        M[d][j] = scale * ts[j]
    M[d][d] = 1
    for j in range(d):
        M[d + 1][j] = scale * ws[j]
    M[d + 1][d + 1] = r
    return alpha, ts, ws, es, M, advances


def mean_sd(vals):
    n = len(vals)
    m = sum(vals) / n
    var = sum((x - m) ** 2 for x in vals) / (n - 1)
    return m, math.sqrt(var)


def main():
    out = {
        "task": "T-11156",
        "curves_checked": len(CURVES),
        "ell": ELL,
        "d_values": ",".join(str(d) for d in DS),
        "N_trials": N_TRIALS,
        "cells": 0,
        "trials_total": 0,
        "all_curves_certified": True,
        "all_bounds_verified": True,
        "all_target_membership_verified": True,
        "all_determinants_verified": True,
        "bounds_violations": 0,
        "membership_violations": 0,
        "det_violations": 0,
        "lll_size_violations": 0,
        "lll_lovasz_violations": 0,
        "x_index_advances": 0,
        "cells_abs_z_lt_3": 0,
        "cells_gamma_diff_abs_z_lt_3": 0,
        "d5_rates_le_025_all": True,
        "d8_rates_ge_090_all": True,
    }
    all_t_vals = []
    all_zprop = []
    all_cert = True
    for (cname, p, a, b, r, P) in CURVES:
        cert = (is_prime(p) and is_prime(r) and p > 3 and r != p
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
                and ec_mul(r, P, p, a) is None
                and abs(p + 1 - r) <= 2 * math.isqrt(p) + 1
                and point_count(p, a, b) == r)
        out[f"{cname}_p"] = p
        out[f"{cname}_a"] = a
        out[f"{cname}_b"] = b
        out[f"{cname}_r"] = r
        out[f"{cname}_Px"] = P[0]
        out[f"{cname}_Py"] = P[1]
        out[f"{cname}_certified"] = bool(cert)
        if not cert:
            out["all_curves_certified"] = False
        xvals = build_xvals(P, p, a, 1500)
        for d in DS:
            pref = f"{cname}_d{d}"
            rec = {"EC": [0, []], "ctrl": [0, []]}
            det_ok = True
            for family in ("EC", "ctrl"):
                for k in range(N_TRIALS):
                    alpha, ts, ws, es, M, adv = make_instance(
                        cname, p, a, r, d, family, k, xvals)
                    out["x_index_advances"] += adv
                    scale = 1 << (ELL + 1)
                    for ei in es:
                        if abs(scale * ei) > r:
                            out["bounds_violations"] += 1
                            out["all_bounds_verified"] = False
                    # Verify target vector membership v* = sum coeff*row
                    qs = [(alpha * t) // r for t in ts]
                    # coefficients: row_i -q_i, row_d+1 alpha, row_d+2 -1
                    recon = [0] * (d + 2)
                    for i in range(d):
                        ci = -qs[i]
                        for j in range(d + 2):
                            recon[j] += ci * M[i][j]
                    for j in range(d + 2):
                        recon[j] += alpha * M[d][j] - M[d + 1][j]
                    target = [scale * e for e in es] + [alpha, -r]
                    if recon != target:
                        out["membership_violations"] += 1
                        out["all_target_membership_verified"] = False
                    # Determinant exact (formula and exact Bareiss)
                    got_det = det_exact(M)
                    exp_det = (scale ** d) * (r ** (d + 1))
                    if got_det != exp_det:
                        out["det_violations"] += 1
                        out["all_determinants_verified"] = False
                    # Exact LLL and verification
                    R = lll_reduce(M)
                    sb, lb = check_lll(R)
                    out["lll_size_violations"] += sb
                    out["lll_lovasz_violations"] += lb
                    recovered = False
                    for row in R:
                        if abs(row[-1]) == r:
                            sgn = 1 if row[-1] > 0 else -1
                            if (-sgn * row[-2]) % r == alpha:
                                recovered = True
                                break
                    if recovered:
                        rec[family][0] += 1
                    det_root = exp_det ** (1.0 / (d + 2))
                    gamma = math.sqrt(sum(x * x for x in R[0])) / det_root
                    rec[family][1].append(gamma)
                    out["trials_total"] += 1
            p_ec = rec["EC"][0] / N_TRIALS
            p_ct = rec["ctrl"][0] / N_TRIALS
            out[f"{pref}_p_EC"] = round(p_ec, 6)
            out[f"{pref}_p_ctrl"] = round(p_ct, 6)
            out[f"{pref}_rec_EC"] = rec["EC"][0]
            out[f"{pref}_rec_ctrl"] = rec["ctrl"][0]
            # two-proportion z
            pp = (rec["EC"][0] + rec["ctrl"][0]) / (2 * N_TRIALS)
            se_prop = math.sqrt(pp * (1 - pp) * (2.0 / N_TRIALS))
            zprop = 0.0 if se_prop == 0 else (p_ec - p_ct) / se_prop
            out[f"{pref}_z_prop"] = round(zprop, 6)
            all_zprop.append(zprop)
            if abs(zprop) < 3.0:
                out["cells_abs_z_lt_3"] += 1
            # Hermite ratios
            mec, sdec = mean_sd(rec["EC"][1])
            mct, sdct = mean_sd(rec["ctrl"][1])
            se_diff = math.sqrt(sdec ** 2 / N_TRIALS + sdct ** 2 / N_TRIALS)
            zgamma = 0.0 if se_diff == 0 else (mec - mct) / se_diff
            out[f"{pref}_gamma_mean_EC"] = round(mec, 6)
            out[f"{pref}_gamma_se_EC"] = round(sdec / math.sqrt(N_TRIALS), 6)
            out[f"{pref}_gamma_mean_ctrl"] = round(mct, 6)
            out[f"{pref}_gamma_se_ctrl"] = round(sdct / math.sqrt(N_TRIALS), 6)
            out[f"{pref}_z_gamma_diff"] = round(zgamma, 6)
            if abs(zgamma) < 3.0:
                out["cells_gamma_diff_abs_z_lt_3"] += 1
            # thresholds d5<=0.25, d8>=0.90 both families every curve
            if d == 5:
                if not (p_ec <= 0.25 and p_ct <= 0.25):
                    out["d5_rates_le_025_all"] = False
            if d == 8:
                if not (p_ec >= 0.90 and p_ct >= 0.90):
                    out["d8_rates_ge_090_all"] = False
            out["cells"] += 1
    Zp = sum(all_zprop) / math.sqrt(len(all_zprop))
    out["Z_pool_prop"] = round(Zp, 6)
    out["abs_Z_pool_lt_2_5"] = abs(Zp) < 2.5
    out["all_cells_z_prop_lt_3"] = (out["cells_abs_z_lt_3"] == 12)
    out["all_cells_gamma_diff_lt_3"] = (
        out["cells_gamma_diff_abs_z_lt_3"] == 12)
    out["hypothesis_supported"] = bool(
        out["all_curves_certified"]
        and out["all_bounds_verified"]
        and out["all_target_membership_verified"]
        and out["all_determinants_verified"]
        and out["all_cells_z_prop_lt_3"]
        and out["abs_Z_pool_lt_2_5"]
        and out["d5_rates_le_025_all"]
        and out["d8_rates_ge_090_all"]
        and out["all_cells_gamma_diff_lt_3"])
    out["verdict"] = "supports" if out["hypothesis_supported"] else "refutes"
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["trials_total"] == 12 * 2 * N_TRIALS
        and out["cells"] == 12
        and out["bounds_violations"] == 0
        and out["membership_violations"] == 0
        and out["det_violations"] == 0
        and out["lll_size_violations"] == 0
        and out["lll_lovasz_violations"] == 0)
    print("T-11156 Kannan-embedding LLL HNP EC-x vs SHA-256 control census")
    print(f"certified={out['all_curves_certified']} trials={out['trials_total']} "
          f"bounds={out['bounds_violations']} membership={out['membership_violations']} "
          f"det={out['det_violations']} lll=({out['lll_size_violations']},"
          f"{out['lll_lovasz_violations']}) cells_z={out['cells_abs_z_lt_3']}/12 "
          f"gamma_z={out['cells_gamma_diff_abs_z_lt_3']}/12 "
          f"Zpool={out['Z_pool_prop']:+.3f} verdict={out['verdict']}")
    for cname, *_ in CURVES:
        for d in DS:
            pref = f"{cname}_d{d}"
            print(f"{pref}: pEC={out[pref+'_p_EC']:.2f} "
                  f"pctrl={out[pref+'_p_ctrl']:.2f} "
                  f"z={out[pref+'_z_prop']:+.3f} "
                  f"gamma_diff_z={out[pref+'_z_gamma_diff']:+.3f}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
