#!/usr/bin/env python3
"""T-11164: LLL shortest-vector Hermite factor and orthogonality defect of
consecutive x-coordinate modular lattices on prime-order E(F_p).

Pure stdlib deterministic verifier on four certified prime-order curves:
  E1/F_10007 : y^2=x^3+x+28, r=9851,  P=(2,5425)
  E2/F_15013 : y^2=x^3+x+35, r=15073, P=(1,1123)
  E3/F_20011 : y^2=x^3+x+36, r=19927, P=(1,5325)
  E4/F_25013 : y^2=x^3+x+9,  r=24793, P=(2,1937)

For d in {3,4,5} and N=250 windows starting at
s_k = 1 + k * floor((r-d-1)/N), k=0..N-1, skipping windows containing x=0,
build determinant-p modular linear-relation lattice basis, run exact rational
LLL (delta=3/4), verify congruence / determinant / size-reduction / Lovasz
conditions, and compare gamma_1=||b1||/p^(1/d) and orthogonality defect
Delta=prod||bi||/p against M=250 SHA-256-seeded uniform random controls.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
from fractions import Fraction

CURVES = [
    ("E1", 10007, 1, 28, 9851, (2, 5425)),
    ("E2", 15013, 1, 35, 15073, (1, 1123)),
    ("E3", 20011, 1, 36, 19927, (1, 5325)),
    ("E4", 25013, 1, 9, 24793, (2, 1937)),
]
DIMS = (3, 4, 5)
N_WINDOWS = 250
M_CONTROLS = 250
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


def sha_int(tag):
    return int.from_bytes(hashlib.sha256(tag.encode("ascii")).digest(), "big")


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0 or y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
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


def build_xvals(P, p, a, r):
    xvals = [None] * r
    cur = P
    for k in range(1, r):
        xvals[k] = cur[0]
        cur = ec_add(cur, P, p, a)
    assert cur is None
    return xvals


def build_basis(v, p):
    d = len(v)
    inv = pow(v[0] % p, p - 2, p)
    B = [[p] + [0] * (d - 1)]
    for i in range(1, d):
        row = [0] * d
        row[0] = (-v[i] * inv) % p
        row[i] = 1
        B.append(row)
    return B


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


def lll_exact(original):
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
            Bprev = norms[k - 1]
            Bk = norms[k]
            newB = Bk + mu0 * mu0 * Bprev
            newmu = mu0 * Bprev / newB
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
            norms[k] = Bprev * Bk / newB
            k = max(k - 1, 1)
    return b


def det_exact(M):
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


def verify_basis(R, v, p):
    d = len(R)
    b1_nonzero_viol = 1 if all(x == 0 for x in R[0]) else 0
    cong_viol = 0
    for row in R:
        if sum(row[j] * v[j] for j in range(d)) % p != 0:
            cong_viol += 1
    det_viol = 0 if abs(det_exact(R)) == p else 1
    _, mu, norms = gram_schmidt(R)
    size_viol = sum(1 for i in range(d) for j in range(i)
                    if abs(mu[i][j]) > Fraction(1, 2))
    lov_viol = sum(1 for i in range(1, d)
                   if norms[i] < (DELTA - mu[i][i - 1] ** 2) * norms[i - 1])
    return (b1_nonzero_viol, cong_viol, det_viol, size_viol, lov_viol)


def metrics(R, p):
    d = len(R)
    norms = []
    for row in R:
        norms.append(math.sqrt(sum(x * x for x in row)))
    gamma = norms[0] / (p ** (1.0 / d))
    prod = 1.0
    for nv in norms:
        prod *= nv
    defect = prod / p
    return gamma, defect


def mean_sd(xs):
    n = len(xs)
    m = sum(xs) / n
    var = sum((x - m) ** 2 for x in xs) / (n - 1)
    return m, math.sqrt(var)


def welch_t(a, b):
    ma, sa = mean_sd(a)
    mb, sb = mean_sd(b)
    se = math.sqrt(sa * sa / len(a) + sb * sb / len(b))
    return 0.0 if se == 0 else (ma - mb) / se


def sample_controls(cname, p, d):
    out = []
    for ci in range(M_CONTROLS):
        v = []
        for j in range(d):
            raw = sha_int(f"T-11164|ctrl|{cname}|d{d}|{ci}|{j}")
            v.append(1 + raw % (p - 1))
        out.append(v)
    return out


def main():
    out = {
        "task": "T-11164",
        "curves_checked": len(CURVES),
        "dims": ",".join(str(d) for d in DIMS),
        "N_windows": N_WINDOWS,
        "M_controls": M_CONTROLS,
        "cells": 0,
        "all_curves_certified": True,
        "total_bases_checked": 0,
        "structured_windows_total": 0,
        "control_bases_total": 0,
        "b1_nonzero_violations": 0,
        "congruence_violations": 0,
        "det_violations": 0,
        "size_reduction_violations": 0,
        "lovasz_violations": 0,
        "skipped_windows_x0": 0,
    }
    all_t_gamma = []
    all_t_defect = []
    for ci, (cname, p, a, b, r, P) in enumerate(CURVES, 1):
        cert = (is_prime(p) and is_prime(r) and p > 3 and r != p
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
                and point_count(p, a, b) == r
                and ec_mul(r, P, p, a) is None)
        out[f"{cname}_p"] = p
        out[f"{cname}_a"] = a
        out[f"{cname}_b"] = b
        out[f"{cname}_r"] = r
        out[f"{cname}_Px"] = P[0]
        out[f"{cname}_Py"] = P[1]
        out[f"{cname}_certified"] = bool(cert)
        if not cert:
            out["all_curves_certified"] = False
        xvals = build_xvals(P, p, a, r)
        for d in DIMS:
            pref = f"{cname}_d{d}"
            step = (r - d - 1) // N_WINDOWS
            vectors = []
            skipped = 0
            for k in range(N_WINDOWS):
                s = 1 + k * step
                idxs = [(s + j) % r for j in range(d)]
                vec = [xvals[idx] for idx in idxs]
                if any(x == 0 for x in vec):
                    skipped += 1
                    continue
                vectors.append(vec)
            out["skipped_windows_x0"] += skipped
            out[f"{pref}_n_struct"] = len(vectors)
            out[f"{pref}_n_controls"] = M_CONTROLS
            out[f"{pref}_skipped_x0"] = skipped
            ctrls = sample_controls(cname, p, d)
            g_struct = []
            d_struct = []
            g_ctrl = []
            d_ctrl = []
            for vec in vectors:
                B = build_basis(vec, p)
                R = lll_exact(B)
                z, cg, dt, sz, lv = verify_basis(R, vec, p)
                out["b1_nonzero_violations"] += z
                out["congruence_violations"] += cg
                out["det_violations"] += dt
                out["size_reduction_violations"] += sz
                out["lovasz_violations"] += lv
                out["total_bases_checked"] += 1
                out["structured_windows_total"] += 1
                gg, dd = metrics(R, p)
                g_struct.append(gg)
                d_struct.append(dd)
            for vec in ctrls:
                B = build_basis(vec, p)
                R = lll_exact(B)
                z, cg, dt, sz, lv = verify_basis(R, vec, p)
                out["b1_nonzero_violations"] += z
                out["congruence_violations"] += cg
                out["det_violations"] += dt
                out["size_reduction_violations"] += sz
                out["lovasz_violations"] += lv
                out["total_bases_checked"] += 1
                out["control_bases_total"] += 1
                gg, dd = metrics(R, p)
                g_ctrl.append(gg)
                d_ctrl.append(dd)
            mgs, sgs = mean_sd(g_struct)
            mgc, sgc = mean_sd(g_ctrl)
            t_g = welch_t(g_struct, g_ctrl)
            all_t_gamma.append(t_g)
            mds, sds = mean_sd(d_struct)
            mdc, sdc = mean_sd(d_ctrl)
            t_d = welch_t(d_struct, d_ctrl)
            all_t_defect.append(t_d)
            out[f"{pref}_gamma_mean_struct"] = round(mgs, 6)
            out[f"{pref}_gamma_sd_struct"] = round(sgs, 6)
            out[f"{pref}_gamma_mean_ctrl"] = round(mgc, 6)
            out[f"{pref}_gamma_sd_ctrl"] = round(sgc, 6)
            out[f"{pref}_gamma_t"] = round(t_g, 6)
            out[f"{pref}_gamma_abs_t_lt_3"] = abs(t_g) < 3.0
            out[f"{pref}_defect_mean_struct"] = round(mds, 6)
            out[f"{pref}_defect_sd_struct"] = round(sds, 6)
            out[f"{pref}_defect_mean_ctrl"] = round(mdc, 6)
            out[f"{pref}_defect_sd_ctrl"] = round(sdc, 6)
            out[f"{pref}_defect_t"] = round(t_d, 6)
            out[f"{pref}_defect_abs_t_lt_3"] = abs(t_d) < 3.0
            out["cells"] += 1
    for d in DIMS:
        tg = [out[f"{cname}_d{d}_gamma_t"] for cname, *_ in CURVES]
        td = [out[f"{cname}_d{d}_defect_t"] for cname, *_ in CURVES]
        zg = sum(tg) / math.sqrt(len(tg))
        zd = sum(td) / math.sqrt(len(td))
        out[f"Zpool_gamma_d{d}"] = round(zg, 6)
        out[f"Zpool_defect_d{d}"] = round(zd, 6)
    out["all_per_curve_abs_t_lt_3"] = all(
        abs(t) < 3.0 for t in all_t_gamma + all_t_defect)
    pooled = ([out[f"Zpool_gamma_d{d}"] for d in DIMS] +
              [out[f"Zpool_defect_d{d}"] for d in DIMS])
    out["all_pooled_abs_Z_lt_2_5"] = all(abs(z) < 2.5 for z in pooled)
    out["max_abs_t"] = round(max(abs(t) for t in all_t_gamma + all_t_defect), 6)
    out["max_abs_pooled_Z"] = round(max(abs(z) for z in pooled), 6)
    out["hypothesis_supported"] = bool(
        out["all_curves_certified"]
        and out["all_per_curve_abs_t_lt_3"]
        and out["all_pooled_abs_Z_lt_2_5"]
        and out["b1_nonzero_violations"] == 0
        and out["congruence_violations"] == 0
        and out["det_violations"] == 0
        and out["size_reduction_violations"] == 0
        and out["lovasz_violations"] == 0)
    out["verdict"] = "supports" if out["hypothesis_supported"] else "refutes"
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["cells"] == 12
        and out["total_bases_checked"] ==
            12 * (N_WINDOWS + M_CONTROLS)
        and out["b1_nonzero_violations"] == 0
        and out["congruence_violations"] == 0
        and out["det_violations"] == 0
        and out["size_reduction_violations"] == 0
        and out["lovasz_violations"] == 0)
    print("T-11164 consecutive x-coordinate modular lattice LLL census")
    print(f"certified={out['all_curves_certified']} "
          f"bases={out['total_bases_checked']} "
          f"viol=({out['b1_nonzero_violations']},"
          f"{out['congruence_violations']},{out['det_violations']},"
          f"{out['size_reduction_violations']},{out['lovasz_violations']}) "
          f"max|t|={out['max_abs_t']:.3f} "
          f"max|Zpool|={out['max_abs_pooled_Z']:.3f} "
          f"verdict={out['verdict']}")
    for cname, *_ in CURVES:
        for d in DIMS:
            pref = f"{cname}_d{d}"
            print(f"{pref}: gamma {out[pref+'_gamma_mean_struct']:.6f} "
                  f"vs {out[pref+'_gamma_mean_ctrl']:.6f} "
                  f"t={out[pref+'_gamma_t']:+.3f}; defect "
                  f"{out[pref+'_defect_mean_struct']:.6f} vs "
                  f"{out[pref+'_defect_mean_ctrl']:.6f} "
                  f"t={out[pref+'_defect_t']:+.3f}")
    for d in DIMS:
        print(f"d={d}: Zpool_gamma={out[f'Zpool_gamma_d{d}']:+.3f} "
              f"Zpool_defect={out[f'Zpool_defect_d{d}']:+.3f}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
