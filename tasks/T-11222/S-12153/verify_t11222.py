#!/usr/bin/env python3
"""T-11222: Boneh-Venkatesan HNP Kannan-embedding exact-rational LLL
phase transition for ECDSA curve-derived multipliers versus uniform controls.

Pure-stdlib deterministic script (<90 s target). Certifies three non-anomalous
prime-order curves E_j/F_p: y^2=x^3+x+b with exact Legendre point count r_j,
primality of p_j,r_j, P_j on curve and [r_j]P_j=O:
  E1 p=100003,  b=5,  r=99707,  P=(2,86328)
  E2 p=200003,  b=8,  r=199411, P=(1,122747)
  E3 p=400009,  b=31, r=399871, P=(0,168109)

For each curve, m in {4,6}, ell in {3,4,5,6} (24 cells), N=100 deterministic
paired trials:
  * d in 1..r-1, biased nonces k_i in 1..B (B=floor(r/2^ell)), digests h_i;
  * ECDSA-derived t_i = r_i s_i^{-1} mod r, u_i = h_i s_i^{-1} mod r where
    r_i=x([k_i]P) mod r, s_i=k_i^{-1}(h_i+d r_i) mod r;
  * uniform control t_i in F_r^*, u_i=(k_i-t_i d) mod r;
  * Kannan-embedding (m+2)x(m+2) lattice rows: r^2 e_i (i=1..m),
    (r t_1,...,r t_m,B,0), (r u_1,...,r u_m,0,rB);
  * verify target membership (-q_1,...,-q_m,d,1)L=(r k_1,...,r k_m,dB,rB)
    where q_i=(u_i+d t_i-k_i)//r;
  * run exact rational LLL (delta=3/4), verify size-reduction and Lovasz
    conditions on every reduced basis;
  * recovery if any reduced basis row b has |b_last|=rB and
    (sgn(b_last)*b_pen/B mod r)==d; accumulate recovery rates and shortest
    vector norm ratio ||b1||_2 / det(L)^(1/(m+2)).

Reports per-cell ECDSA vs control rates, two-proportion z-scores, mean
shortest-vector ratios, pooled Stouffer Z, and verdict against |z|<3.0 and
|Z_pool|<2.0.  Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
from fractions import Fraction

SEED_TAG = "T-11222"
TRIALS = 100
MS = (4, 6)
ELLS = (3, 4, 5, 6)
DELTA = Fraction(3, 4)
CURVES = [
    ("E1", 100003, 1, 5, 99707, (2, 86328)),
    ("E2", 200003, 1, 8, 199411, (1, 122747)),
    ("E3", 400009, 1, 31, 399871, (0, 168109)),
]


def sha_int(tag):
    return int.from_bytes(hashlib.sha256(tag.encode("ascii")).digest(), "big")


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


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
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    A = P
    while k > 0:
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
        bi = [Fraction(v) for v in b[i]]
        for j in range(i):
            dot = sum(Fraction(b[i][k]) * bstar[j][k] for k in range(m))
            muij = dot / norms[j]
            mu[i][j] = muij
            if muij:
                for k in range(m):
                    bi[k] -= muij * bstar[j][k]
        bstar.append(bi)
        norms.append(sum(v * v for v in bi))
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
                for t in range(n):
                    b[k][t] -= q * b[j][t]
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


def verify_reduced(R):
    """Return (size_viol, lovasz_viol, norm1_sq)."""
    n = len(R)
    _, mu, norms = gram_schmidt(R)
    size_viol = 0
    for i in range(n):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                size_viol += 1
    lov_viol = 0
    for i in range(1, n):
        if norms[i] < (DELTA - mu[i][i - 1] ** 2) * norms[i - 1]:
            lov_viol += 1
    return size_viol, lov_viol


def build_basis(r, B, ts, us):
    m = len(ts)
    n = m + 2
    rows = []
    for i in range(m):
        row = [0] * n
        row[i] = r * r
        rows.append(row)
    rows.append([r * t for t in ts] + [B, 0])
    rows.append([r * u for u in us] + [0, r * B])
    return rows


def check_recovery(R, r, B, d):
    target_last = r * B
    for row in R:
        last = row[-1]
        if abs(last) == target_last:
            pen = row[-2]
            if pen % B != 0:
                continue
            sign = 1 if last > 0 else -1
            cand = ((sign * pen) // B) % r
            if cand == d:
                return True
    return False


def main():
    out = {
        "task": "T-11222",
        "trials_per_cell": TRIALS,
        "cells": len(CURVES) * len(MS) * len(ELLS),
        "total_bases": len(CURVES) * len(MS) * len(ELLS) * TRIALS * 2,
        "all_curves_certified": True,
        "all_membership_ok": True,
        "all_lll_conditions_ok": True,
        "membership_checks": 0,
        "membership_violations": 0,
        "lll_size_violations": 0,
        "lll_lovasz_violations": 0,
        "total_trials": 0,
        "total_struct_recoveries": 0,
        "total_ctrl_recoveries": 0,
        "s_zero_adjustments": 0,
        "max_abs_cell_z": 0.0,
        "all_cell_abs_z_lt_3": True,
        "max_cell_abs_z_under_3": True,
    }
    cell_z = []
    for (name, p, a, b, r, P) in CURVES:
        exact_order = point_count(p, a, b)
        cert = (
            is_prime(p) and is_prime(r) and exact_order == r
            and r != p and (4 * a ** 3 + 27 * b * b) % p != 0
            and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
            and ec_mul(r, P, p, a) is None
        )
        if not cert:
            out["all_curves_certified"] = False
        pref = name.lower()
        out[f"{pref}_p"] = p
        out[f"{pref}_a"] = a
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_exact_point_count"] = exact_order
        out[f"{pref}_Px"] = P[0]
        out[f"{pref}_Py"] = P[1]
        out[f"{pref}_certified"] = cert
        for m in MS:
            for ell in ELLS:
                lpref = f"{pref}_m{m}_l{ell}"
                B = r // (1 << ell)
                if B < 1:
                    B = 1
                rec_struct = rec_ctrl = 0
                det = pow(r, 2 * m + 1) * B * B
                det_root = det ** (1.0 / (m + 2))
                gamma_struct = []
                gamma_ctrl = []
                for trial in range(TRIALS):
                    tagbase = (f"{SEED_TAG}|p={p}|m={m}|ell={ell}|t={trial}")
                    d = 1 + sha_int(f"{tagbase}|d") % (r - 1)
                    ks = []
                    hs = []
                    for i in range(1, m + 1):
                        k_i = 1 + sha_int(f"{tagbase}|k|{i}") % B
                        h_i = sha_int(f"{tagbase}|h|{i}") % r
                        ks.append(k_i)
                        hs.append(h_i)
                    # ECDSA-derived multipliers.
                    ts = []
                    us = []
                    for i in range(m):
                        k_i = ks[i]
                        h_i = hs[i]
                        k_inv = pow(k_i, r - 2, r)
                        R_i = ec_mul(k_i, P, p, a)
                        r_i = R_i[0] % r
                        s_i = (k_inv * ((h_i + d * r_i) % r)) % r
                        while s_i == 0:
                            out["s_zero_adjustments"] += 1
                            h_i = (h_i + 1) % r
                            hs[i] = h_i
                            s_i = (k_inv * ((h_i + d * r_i) % r)) % r
                        s_inv = pow(s_i, r - 2, r)
                        ts.append(r_i * s_inv % r)
                        us.append(h_i * s_inv % r)
                    # Control multipliers matched on same d, ks, hs.
                    ts_c = []
                    us_c = []
                    for i in range(m):
                        t_c = 1 + sha_int(f"{tagbase}|ctrl_t|{i + 1}") % (r - 1)
                        u_c = (ks[i] - t_c * d) % r
                        ts_c.append(t_c)
                        us_c.append(u_c)
                    for kind, tvec, uvec in (("struct", ts, us),
                                             ("ctrl", ts_c, us_c)):
                        # Membership identity check.
                        qs = []
                        membership_ok = True
                        for i in range(m):
                            num = uvec[i] + d * tvec[i] - ks[i]
                            if num % r != 0:
                                membership_ok = False
                                qs.append(0)
                            else:
                                qs.append(num // r)
                        vec = [0] * (m + 2)
                        coeffs = [-q for q in qs] + [d, 1]
                        # Lattice rows: first m are r^2 e_i.
                        for i in range(m):
                            vec[i] += coeffs[i] * r * r
                        # row m: (r t_i, B, 0); row m+1: (r u_i, 0, r B)
                        for i in range(m):
                            vec[i] += coeffs[m] * r * tvec[i] + coeffs[m + 1] * r * uvec[i]
                        vec[m] += coeffs[m] * B
                        vec[m + 1] += coeffs[m + 1] * r * B
                        target = [r * k for k in ks] + [d * B, r * B]
                        if not membership_ok or vec != target:
                            out["membership_violations"] += 1
                            out["all_membership_ok"] = False
                        out["membership_checks"] += 1
                        Bmat = build_basis(r, B, tvec, uvec)
                        Rred = lll_exact(Bmat)
                        size_viol, lov_viol = verify_reduced(Rred)
                        out["lll_size_violations"] += size_viol
                        out["lll_lovasz_violations"] += lov_viol
                        if size_viol or lov_viol:
                            out["all_lll_conditions_ok"] = False
                        rec = check_recovery(Rred, r, B, d)
                        norm1 = math.sqrt(sum(v * v for v in Rred[0]))
                        gamma = norm1 / det_root
                        if kind == "struct":
                            if rec:
                                rec_struct += 1
                            gamma_struct.append(gamma)
                        else:
                            if rec:
                                rec_ctrl += 1
                            gamma_ctrl.append(gamma)
                    out["total_trials"] += 1
                out["total_struct_recoveries"] += rec_struct
                out["total_ctrl_recoveries"] += rec_ctrl
                p1 = rec_struct / TRIALS
                p2 = rec_ctrl / TRIALS
                ppool = (rec_struct + rec_ctrl) / (2 * TRIALS)
                if ppool == 0 or ppool == 1:
                    z = 0.0
                else:
                    se = math.sqrt(ppool * (1 - ppool) * (2 / TRIALS))
                    z = (p1 - p2) / se
                out[f"{lpref}_struct_recoveries"] = rec_struct
                out[f"{lpref}_ctrl_recoveries"] = rec_ctrl
                out[f"{lpref}_struct_rate"] = round(p1, 6)
                out[f"{lpref}_ctrl_rate"] = round(p2, 6)
                out[f"{lpref}_two_prop_z"] = round(z, 6)
                out[f"{lpref}_gamma_struct_mean"] = round(
                    sum(gamma_struct) / TRIALS, 6)
                out[f"{lpref}_gamma_ctrl_mean"] = round(
                    sum(gamma_ctrl) / TRIALS, 6)
                if abs(z) > out["max_abs_cell_z"]:
                    out["max_abs_cell_z"] = round(abs(z), 6)
                if abs(z) >= 3.0:
                    out["all_cell_abs_z_lt_3"] = False
                    out["max_cell_abs_z_under_3"] = False
                cell_z.append(z)
    zpool = sum(cell_z) / math.sqrt(len(cell_z))
    out["stouffer_z_pool"] = round(zpool, 6)
    out["pooled_abs_Z_lt_2"] = abs(zpool) < 2.0
    out["all_cell_abs_z_lt_3"] = out["max_abs_cell_z"] < 3.0
    out["hypothesis_supported"] = bool(
        out["all_cell_abs_z_lt_3"] and out["pooled_abs_Z_lt_2"])
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_membership_ok"]
        and out["all_lll_conditions_ok"]
        and out["membership_checks"] == out["total_bases"]
        and out["lll_size_violations"] == 0
        and out["lll_lovasz_violations"] == 0)
    out["verdict"] = "supports" if out["hypothesis_supported"] else "refutes"
    print("T-11222 Boneh-Venkatesan HNP Kannan-embedding LLL census")
    print("curve p      m ell  struct ctrl  z        gammaS   gammaC")
    for (name, p, a, b, r, P) in CURVES:
        pref = name.lower()
        for m in MS:
            for ell in ELLS:
                lp = f"{pref}_m{m}_l{ell}"
                print(f"{name:>3} {p:>6} {m:>2} {ell:>3} "
                      f"{out[lp+'_struct_recoveries']:>4} "
                      f"{out[lp+'_ctrl_recoveries']:>5} "
                      f"{out[lp+'_two_prop_z']:+8.3f} "
                      f"{out[lp+'_gamma_struct_mean']:>8.4f} "
                      f"{out[lp+'_gamma_ctrl_mean']:>8.4f}")
    print(f"max|z|={out['max_abs_cell_z']:.4f} "
          f"Zpool={out['stouffer_z_pool']:.4f} "
          f"verdict={out['verdict']} ok={out['ok']} "
          f"membership={out['membership_checks']} "
          f"lll_viol=({out['lll_size_violations']},"
          f"{out['lll_lovasz_violations']})")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
