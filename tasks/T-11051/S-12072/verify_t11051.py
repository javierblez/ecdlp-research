#!/usr/bin/env python3
"""T-11051: LLL shortest-vector pseudorandomness of modular x-coordinate
linear-relation lattices on prime-order E(F_p).

Pure stdlib deterministic verifier. For four certified prime-order curves:
  E1/F_100271: y^2=x^3+3x+5, r=100103, P=(1,3)
  E2/F_100279: y^2=x^3+x+1, r=100483, P=(9,68747)
  E3/F_100003: y^2=x^3+2,   r=99667,  P=(2,53144)
  E4/F_100207: y^2=x^3+3,   r=99787,  P=(1,2)
and dimensions d in {4,6}, samples M=200 valid starting scalars k0 for:
  seq: X=(x([k0+1]P),...,x([k0+d]P))  (no O, x1 != 0)
  dbl: X=(x([k0]P),x([2k0]P),...,x([2^(d-1)k0]P)) (no O, x1 != 0)
and M=200 uniform controls X_rand in F_p^* x F_p^(d-1).

For each X builds the determinant-p q-ary lattice basis B(X) (row 1 = (p,0,...),
row i = (-x_i x_1^{-1} mod p, e_i)), runs exact rational LLL (delta=3/4),
verifies b1 != 0, b1 . X == 0 mod p, Lovasz and size-reduction conditions,
computes gamma(X)=||b1||_2 / p^(1/d), and reports per-cell means, sample SDs,
Welch t-statistics, and Stouffer pooled Z = (1/sqrt(16)) sum t.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
from fractions import Fraction

CURVES = [
    ("E1", 100271, 3, 5, 100103, (1, 3)),
    ("E2", 100279, 1, 1, 100483, (9, 68747)),
    ("E3", 100003, 0, 2, 99667, (2, 53144)),
    ("E4", 100207, 0, 3, 99787, (1, 2)),
]
DIMS = (4, 6)
FAMILIES = ("seq", "dbl")
M_SAMPLES = 200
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
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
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
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def sha_int(tag):
    return int.from_bytes(hashlib.sha256(tag.encode("ascii")).digest(), "big")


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
                old_a = mu[i][k - 1]
                old_b = mu[i][k]
                mu[i][k - 1] = old_a * newmu + old_b * ratio
                mu[i][k] = old_a - old_b * mu0
            mu[k][k - 1] = newmu
            norms[k - 1] = newB
            norms[k] = Bprev * Bk / newB
            k = max(k - 1, 1)
    return b


def check_reduced(Bred, v, p):
    """Return counts of b1-zero, kernel, size-reduction, Lovasz violations."""
    b1_zero = 1 if all(x == 0 for x in Bred[0]) else 0
    kernel_bad = 1 if sum(Bred[0][j] * v[j] for j in range(len(v))) % p != 0 else 0
    _, mu, norms = gram_schmidt(Bred)
    n = len(Bred)
    size_bad = sum(1 for i in range(n) for j in range(i)
                   if abs(mu[i][j]) > Fraction(1, 2))
    lov_bad = sum(1 for i in range(1, n)
                  if norms[i] < (DELTA - mu[i][i - 1] ** 2) * norms[i - 1])
    return b1_zero, kernel_bad, size_bad, lov_bad


def sample_structured(r, d, family, d_idx, curve_idx):
    out = []
    ctr = 0
    used = set()
    while len(out) < M_SAMPLES:
        k0 = 1 + (sha_int(f"T-11051|{curve_idx}|d{d}|{family}|k0|{ctr}")
                  % (r - 1))
        ctr += 1
        if k0 in used:
            continue
        if family == "seq":
            idxs = [((k0 + i) % r) for i in range(1, d + 1)]
        else:
            idxs = [(k0 * pow(2, i, r)) % r for i in range(d)]
        if any(k == 0 for k in idxs):
            continue
        if idxs[0] == 0:
            continue
        used.add(k0)
        out.append((k0, idxs))
    return out, ctr


def sample_controls(p, d, curve_idx):
    out = []
    ctr = 0
    while len(out) < M_SAMPLES:
        v = []
        for j in range(d):
            raw = sha_int(f"T-11051|{curve_idx}|d{d}|ctrl|{ctr}|{j}")
            if j == 0:
                v.append(1 + raw % (p - 1))
            else:
                v.append(raw % p)
        ctr += 1
        out.append(v)
    return out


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


def main():
    out = {
        "task": "T-11051",
        "curves_checked": len(CURVES),
        "dims": ",".join(str(d) for d in DIMS),
        "families": ",".join(FAMILIES),
        "M_samples": M_SAMPLES,
        "cells": 0,
        "all_curves_certified": True,
        "total_bases_checked": 0,
        "structured_samples_total": 0,
        "control_samples_total": 0,
        "b1_nonzero_violations": 0,
        "kernel_violations": 0,
        "size_reduction_violations": 0,
        "lovasz_violations": 0,
    }
    all_t = []
    for ci, (cname, p, a, b, r, P) in enumerate(CURVES, 1):
        cert = (is_prime(p) and is_prime(r) and p > 3 and r != p
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and (P[1] ** 2 - (P[0] ** 3 + a * P[0] + b)) % p == 0
                and point_count(p, a, b) == r
                and ec_mul(r, P, p, a) is None)
        out[f"{cname}_p"] = p
        out[f"{cname}_a"] = a
        out[f"{cname}_b"] = b
        out[f"{cname}_r"] = r
        out[f"{cname}_Px"] = P[0]
        out[f"{cname}_Py"] = P[1]
        out[f"{cname}_certified"] = cert
        if not cert:
            out["all_curves_certified"] = False
        # Precompute x([k]P) for k=1..r-1.
        xvals = [None] * r
        cur = P
        for k in range(1, r):
            xvals[k] = cur[0]
            cur = ec_add(cur, P, p, a)
        assert cur is None
        for d in DIMS:
            for family in FAMILIES:
                pref = f"{cname}_d{d}_{family}"
                out["cells"] += 1
                samples, ctr = sample_structured(r, d, family, d, ci)
                # Verify validity of all sampled vectors.
                vecs = []
                for k0, idxs in samples:
                    vec = [xvals[k] for k in idxs]
                    assert all(v is not None for v in vec)
                    assert vec[0] % p != 0
                    vecs.append([v % p for v in vec])
                ctrls = sample_controls(p, d, ci)
                gammas_struct = []
                gammas_ctrl = []
                for vec in vecs:
                    B = build_basis(vec, p)
                    R = lll_exact(B)
                    z, kb, sb, lb = check_reduced(R, vec, p)
                    out["b1_nonzero_violations"] += z
                    out["kernel_violations"] += kb
                    out["size_reduction_violations"] += sb
                    out["lovasz_violations"] += lb
                    out["total_bases_checked"] += 1
                    out["structured_samples_total"] += 1
                    nrm = math.sqrt(sum(x * x for x in R[0]))
                    gammas_struct.append(nrm / (p ** (1.0 / d)))
                for vec in ctrls:
                    B = build_basis(vec, p)
                    R = lll_exact(B)
                    z, kb, sb, lb = check_reduced(R, vec, p)
                    out["b1_nonzero_violations"] += z
                    out["kernel_violations"] += kb
                    out["size_reduction_violations"] += sb
                    out["lovasz_violations"] += lb
                    out["total_bases_checked"] += 1
                    out["control_samples_total"] += 1
                    nrm = math.sqrt(sum(x * x for x in R[0]))
                    gammas_ctrl.append(nrm / (p ** (1.0 / d)))
                ms, ss = mean_sd(gammas_struct)
                mc, sc = mean_sd(gammas_ctrl)
                t = welch_t(gammas_struct, gammas_ctrl)
                all_t.append(t)
                out[f"{pref}_n_struct"] = len(gammas_struct)
                out[f"{pref}_n_ctrl"] = len(gammas_ctrl)
                out[f"{pref}_mean_struct"] = round(ms, 6)
                out[f"{pref}_sd_struct"] = round(ss, 6)
                out[f"{pref}_mean_ctrl"] = round(mc, 6)
                out[f"{pref}_sd_ctrl"] = round(sc, 6)
                out[f"{pref}_t"] = round(t, 6)
                out[f"{pref}_abs_t_le_3"] = abs(t) <= 3.0
                out[f"{pref}_rejection_attempts"] = ctr
    Zpool = sum(all_t) / math.sqrt(len(all_t))
    out["all_abs_t_le_3"] = all(abs(t) <= 3.0 for t in all_t)
    out["Z_pool"] = round(Zpool, 6)
    out["abs_Z_pool_le_2_5"] = abs(Zpool) <= 2.5
    out["sample_certification_and_lll_ok"] = bool(
        out["all_curves_certified"]
        and out["total_bases_checked"] == 4 * 2 * 2 * 2 * M_SAMPLES
        and out["b1_nonzero_violations"] == 0
        and out["kernel_violations"] == 0
        and out["size_reduction_violations"] == 0
        and out["lovasz_violations"] == 0)
    out["ok"] = out["sample_certification_and_lll_ok"]
    out["verdict"] = ("supports" if (out["all_abs_t_le_3"]
                                      and out["abs_Z_pool_le_2_5"])
                      else "refutes")
    out["max_abs_t"] = round(max(abs(t) for t in all_t), 6)
    print("T-11051 LLL shortest-vector pseudorandomness census")
    print(f"certified={out['all_curves_certified']} bases={out['total_bases_checked']} "
          f"violations=({out['b1_nonzero_violations']},"
          f"{out['kernel_violations']},{out['size_reduction_violations']},"
          f"{out['lovasz_violations']}) Z_pool={out['Z_pool']:+.3f} "
          f"max|t|={out['max_abs_t']:.3f} verdict={out['verdict']}")
    for cname, *_ in CURVES:
        for d in DIMS:
            for family in FAMILIES:
                pref = f"{cname}_d{d}_{family}"
                print(f"{pref}: mean={out[pref+'_mean_struct']:.6f} "
                      f"ctrl={out[pref+'_mean_ctrl']:.6f} "
                      f"t={out[pref+'_t']:+.3f}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
