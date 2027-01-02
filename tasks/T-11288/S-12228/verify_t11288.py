#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11288.

Exact-rational LLL census (delta=3/4) of 3D integral line-lifting lattices
Lambda(lambda,nu;p) = Z(p,0,0)+Z(0,p,0)+Z(-nu,-lambda,1), det p^2, for
four certified prime-order curves E_i/F_p (p=10007,20011,30011,40031).

Per curve, N=500 structured secant lines through kP,(k+1)P and N=500
structured tangent lines at kP (k=1..500) are compared with N=500
deterministic SHA-256 uniform control pairs (lambda,nu) in F_p^2.
Every reduced basis is checked for exact size reduction, Lovasz delta=3/4,
exact determinant +-p^2, lattice membership; every structured instance also
checks that all three reduced basis vectors vanish at the third collinear
point -(2k+1)P (secant) or -2kP (tangent) modulo p.

Metrics:
  gamma1 = ||b1||_2 / p^(2/3)
  delta_OD = ||b1||_2 ||b2||_2 ||b3||_2 / p^2
Reports per-cell means/stds, Welch two-sample z-scores against controls,
pooled Stouffer Z (8 cells, and per-family 4-cell pooled), max |z|,
and supports/refutes under |z|<=3.0 and |Z|<=2.5.

Final stdout line: flat timing-free scalar ECDLP_RESULT_JSON with ok:true
if all certification/LLL/line checks pass (0 violations), regardless of
the statistical supports/refutes verdict.
"""
import hashlib
import json
import math
import statistics
from fractions import Fraction

DELTA = Fraction(3, 4)
N = 500
SEED_BASE = 112880

CURVES = [
    # idx, p, a, b, r, P
    (1, 10007, 1, 28, 9851, (2, 4582)),
    (2, 20011, 1, 36, 19927, (0, 6)),
    (3, 30011, 1, 15, 29833, (0, 7759)),
    (4, 40031, 1, 48, 40361, (0, 13721)),
]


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


def inv(a, p):
    return pow(a % p, p - 2, p)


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
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def gso(B):
    n = len(B)
    Bstar = [[Fraction(x) for x in row] for row in B]
    mu = [[Fraction(0)] * n for _ in range(n)]
    norm = [Fraction(0)] * n
    for i in range(n):
        v = Bstar[i]
        for j in range(i):
            if norm[j] != 0:
                m = sum(Bstar[i][k] * Bstar[j][k]
                        for k in range(n)) / norm[j]
            else:
                m = Fraction(0)
            mu[i][j] = m
            if m != 0:
                for k in range(n):
                    v[k] -= m * Bstar[j][k]
        norm[i] = sum(x * x for x in v)
    return mu, norm


def round_nearest(q):
    fl = q.numerator // q.denominator
    return fl + 1 if q - fl > Fraction(1, 2) else fl


def lll_exact(B):
    B = [row[:] for row in B]
    n = len(B)
    mu, norm = gso(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round_nearest(mu[k][j])
            if q:
                B[k] = [B[k][t] - q * B[j][t] for t in range(n)]
                for i in range(j):
                    mu[k][i] -= q * mu[j][i]
                mu[k][j] -= q
        if norm[k] >= (DELTA - mu[k][k - 1] * mu[k][k - 1]) * norm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            for j in range(k - 1):
                mu[k][j], mu[k - 1][j] = mu[k - 1][j], mu[k][j]
            m = mu[k][k - 1]
            Bnew = norm[k] + m * m * norm[k - 1]
            mu[k][k - 1] = m * norm[k - 1] / Bnew
            norm[k] = norm[k - 1] * norm[k] / Bnew
            norm[k - 1] = Bnew
            for i in range(k + 1, n):
                t = mu[i][k]
                mu[i][k] = mu[i][k - 1] - m * t
                mu[i][k - 1] = t + mu[k][k - 1] * mu[i][k]
            if k > 1:
                k -= 1
    return B


def det3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def basis_for(lam, nu, p):
    return [[p, 0, 0], [0, p, 0], [(-nu) % p, (-lam) % p, 1]]


def verify_reduced(B, p, lam, nu, third_pt):
    mu, norm = gso(B)
    size_ok = all(abs(mu[i][j]) <= Fraction(1, 2)
                  for i in range(3) for j in range(i))
    lovasz_ok = all(
        norm[k] >= (DELTA - mu[k][k - 1] * mu[k][k - 1]) * norm[k - 1]
        for k in range(1, 3))
    det_ok = abs(det3(B)) == p * p
    lattice_ok = all(
        (row[0] + nu * row[2]) % p == 0 and
        (row[1] + lam * row[2]) % p == 0 for row in B)
    line_ok = True
    if third_pt is not None:
        x, y = third_pt
        line_ok = all((row[0] + row[1] * x + row[2] * y) % p == 0
                      for row in B)
    return size_ok, lovasz_ok, det_ok, lattice_ok, line_ok


def metrics(B, p):
    n2 = [sum(x * x for x in row) for row in B]
    nrm = [math.sqrt(x) for x in n2]
    gamma = nrm[0] / (p ** (2.0 / 3.0))
    od = (nrm[0] * nrm[1] * nrm[2]) / (p * p)
    return gamma, od


def sha_pair(curve_idx, p, m):
    seed = f"T-11288|curve={curve_idx}|p={p}|control={m}".encode()
    limit = ((1 << 32) // p) * p
    vals = []
    ctr = 0
    hashes = 0
    while len(vals) < 2:
        dig = hashlib.sha256(seed + b"|ctr=" + str(ctr).encode()).digest()
        ctr += 1
        hashes += 1
        for off in (0, 4, 8, 12, 16, 20, 24, 28):
            if len(vals) == 2:
                break
            val = int.from_bytes(dig[off:off + 4], "big")
            if val < limit:
                vals.append(val % p)
    return vals[0], vals[1], hashes


def welch_z(a, b):
    na, nb = len(a), len(b)
    ma, mb = statistics.mean(a), statistics.mean(b)
    va, vb = statistics.variance(a), statistics.variance(b)
    den = math.sqrt(va / na + vb / nb)
    return (ma - mb) / den if den > 0 else 0.0


def main():
    out = {
        "task": "T-11288",
        "seed_base": SEED_BASE,
        "trials_per_cell": N,
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "cells_tested": 0,
        "structured_instances_checked": 0,
        "control_instances_checked": 0,
        "total_bases_lll_checked": 0,
        "lll_size_violations": 0,
        "lll_lovasz_violations": 0,
        "lll_determinant_violations": 0,
        "lattice_membership_violations": 0,
        "third_point_line_checks": 0,
        "third_point_line_violations": 0,
        "control_sha256_hashes": 0,
        "z_statistics_count": 0,
        "max_abs_welch_z": 0.0,
        "max_abs_welch_z_secant": 0.0,
        "max_abs_welch_z_tangent": 0.0,
        "pooled_stouffer_Z_gamma": 0.0,
        "pooled_stouffer_Z_od": 0.0,
        "pooled_stouffer_Z_gamma_secant": 0.0,
        "pooled_stouffer_Z_gamma_tangent": 0.0,
        "pooled_stouffer_Z_od_secant": 0.0,
        "pooled_stouffer_Z_od_tangent": 0.0,
        "threshold_cell_abs_z": 3.0,
        "threshold_pooled_abs_Z": 2.5,
        "all_cells_within_threshold": True,
        "pooled_within_threshold": True,
        "hypothesis_supported": False,
        "violations": 0,
    }
    all_z_gamma = []
    all_z_od = []
    z_gamma_sec = []
    z_gamma_tan = []
    z_od_sec = []
    z_od_tan = []
    for (idx, p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        # Curve certifications.
        exact_N = point_count(p, a, b)
        disc_ok = (4 * a ** 3 + 27 * b * b) % p != 0
        P_on = (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        rP = ec_mul(r, P, a, p)
        cert = bool(is_prime(p) and is_prime(r) and r != p and r > 3 and
                    disc_ok and P_on and exact_N == r and rP is None)
        out[f"{pref}_certified"] = cert
        out[f"{pref}_r"] = r
        out[f"{pref}_exact_point_count"] = exact_N
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["violations"] += 1
        # Points kP for k up to 2*N+1 = 1001.
        pts = [None, P]
        for _ in range(2, 2 * N + 2):
            pts.append(ec_add(pts[-1], P, a, p))
        sec_g, sec_od = [], []
        tan_g, tan_od = [], []
        ctrl_g, ctrl_od = [], []
        # Secant and tangent structured families.
        for fam in ("secant", "tangent"):
            for k in range(1, N + 1):
                Qk = pts[k]
                if fam == "secant":
                    Qn = pts[k + 1]
                    denom = (Qn[0] - Qk[0]) % p
                    lam = (Qn[1] - Qk[1]) * inv(denom, p) % p
                    nu = (Qk[1] - lam * Qk[0]) % p
                    third = ec_neg(pts[2 * k + 1], p)
                else:
                    denom = (2 * Qk[1]) % p
                    lam = (3 * Qk[0] * Qk[0] + a) * inv(denom, p) % p
                    nu = (Qk[1] - lam * Qk[0]) % p
                    third = ec_neg(pts[2 * k], p)
                B = basis_for(lam, nu, p)
                BR = lll_exact(B)
                so, lo, do, mo, lio = verify_reduced(
                    BR, p, lam, nu, third)
                out["total_bases_lll_checked"] += 1
                out["structured_instances_checked"] += 1
                out["third_point_line_checks"] += 1
                if not so:
                    out["lll_size_violations"] += 1
                    out["violations"] += 1
                if not lo:
                    out["lll_lovasz_violations"] += 1
                    out["violations"] += 1
                if not do:
                    out["lll_determinant_violations"] += 1
                    out["violations"] += 1
                if not mo:
                    out["lattice_membership_violations"] += 1
                    out["violations"] += 1
                if not lio:
                    out["third_point_line_violations"] += 1
                    out["violations"] += 1
                g, od = metrics(BR, p)
                if fam == "secant":
                    sec_g.append(g)
                    sec_od.append(od)
                else:
                    tan_g.append(g)
                    tan_od.append(od)
        # Deterministic SHA-256 uniform controls: N per curve, shared between
        # the secant and tangent comparisons for this curve.
        for m in range(N):
            lam, nu, nh = sha_pair(idx, p, m)
            out["control_sha256_hashes"] += nh
            B = basis_for(lam, nu, p)
            BR = lll_exact(B)
            so, lo, do, mo, _ = verify_reduced(BR, p, lam, nu, None)
            out["total_bases_lll_checked"] += 1
            out["control_instances_checked"] += 1
            if not so:
                out["lll_size_violations"] += 1
                out["violations"] += 1
            if not lo:
                out["lll_lovasz_violations"] += 1
                out["violations"] += 1
            if not do:
                out["lll_determinant_violations"] += 1
                out["violations"] += 1
            if not mo:
                out["lattice_membership_violations"] += 1
                out["violations"] += 1
            g, od = metrics(BR, p)
            ctrl_g.append(g)
            ctrl_od.append(od)
        # Control summary stats.
        cg_m, cg_s = statistics.mean(ctrl_g), statistics.stdev(ctrl_g)
        co_m, co_s = statistics.mean(ctrl_od), statistics.stdev(ctrl_od)
        out[f"{pref}_control_gamma_mean"] = round(cg_m, 6)
        out[f"{pref}_control_gamma_std"] = round(cg_s, 6)
        out[f"{pref}_control_od_mean"] = round(co_m, 6)
        out[f"{pref}_control_od_std"] = round(co_s, 6)
        # Per-cell z-scores and raw summaries.
        for fam, gs, ods in (("secant", sec_g, sec_od),
                             ("tangent", tan_g, tan_od)):
            out["cells_tested"] += 1
            gm, gs_s = statistics.mean(gs), statistics.stdev(gs)
            om, os_s = statistics.mean(ods), statistics.stdev(ods)
            zg = welch_z(gs, ctrl_g)
            zo = welch_z(ods, ctrl_od)
            cell = f"{pref}_{fam}"
            out[f"{cell}_gamma_mean"] = round(gm, 6)
            out[f"{cell}_gamma_std"] = round(gs_s, 6)
            out[f"{cell}_gamma_z"] = round(zg, 6)
            out[f"{cell}_od_mean"] = round(om, 6)
            out[f"{cell}_od_std"] = round(os_s, 6)
            out[f"{cell}_od_z"] = round(zo, 6)
            all_z_gamma.append(zg)
            all_z_od.append(zo)
            if fam == "secant":
                z_gamma_sec.append(zg)
                z_od_sec.append(zo)
            else:
                z_gamma_tan.append(zg)
                z_od_tan.append(zo)
            out["z_statistics_count"] += 2
            for z in (zg, zo):
                if abs(z) > out["max_abs_welch_z"]:
                    out["max_abs_welch_z"] = round(abs(z), 6)
                if fam == "secant" and abs(z) > out["max_abs_welch_z_secant"]:
                    out["max_abs_welch_z_secant"] = round(abs(z), 6)
                if fam == "tangent" and abs(z) > out["max_abs_welch_z_tangent"]:
                    out["max_abs_welch_z_tangent"] = round(abs(z), 6)
                if abs(z) > 3.0:
                    out["all_cells_within_threshold"] = False
    out["pooled_stouffer_Z_gamma"] = round(
        sum(all_z_gamma) / math.sqrt(len(all_z_gamma)), 6)
    out["pooled_stouffer_Z_od"] = round(
        sum(all_z_od) / math.sqrt(len(all_z_od)), 6)
    out["pooled_stouffer_Z_gamma_secant"] = round(
        sum(z_gamma_sec) / math.sqrt(len(z_gamma_sec)), 6)
    out["pooled_stouffer_Z_gamma_tangent"] = round(
        sum(z_gamma_tan) / math.sqrt(len(z_gamma_tan)), 6)
    out["pooled_stouffer_Z_od_secant"] = round(
        sum(z_od_sec) / math.sqrt(len(z_od_sec)), 6)
    out["pooled_stouffer_Z_od_tangent"] = round(
        sum(z_od_tan) / math.sqrt(len(z_od_tan)), 6)
    out["pooled_within_threshold"] = bool(
        abs(out["pooled_stouffer_Z_gamma"]) <= 2.5 and
        abs(out["pooled_stouffer_Z_od"]) <= 2.5)
    out["hypothesis_supported"] = bool(
        out["all_cells_within_threshold"] and out["pooled_within_threshold"])
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["curves_certified"] == len(CURVES)
        and out["structured_instances_checked"] == 4000
        and out["control_instances_checked"] == 4 * N
        and out["total_bases_lll_checked"] == 6000
        and out["lll_size_violations"] == 0
        and out["lll_lovasz_violations"] == 0
        and out["lll_determinant_violations"] == 0
        and out["lattice_membership_violations"] == 0
        and out["third_point_line_violations"] == 0
        and out["z_statistics_count"] == 16)
    print("T-11288 integral secant/tangent line-lattice exact LLL census")
    for (idx, p, a, b, r, P) in CURVES:
        for fam in ("secant", "tangent"):
            cell = f"p{p}_{fam}"
            print(f"{cell}: gamma={out[cell+'_gamma_mean']:.4f}"
                  f"+/-{out[cell+'_gamma_std']:.4f} "
                  f"z={out[cell+'_gamma_z']:+.4f}; "
                  f"od={out[cell+'_od_mean']:.4f}"
                  f"+/-{out[cell+'_od_std']:.4f} "
                  f"z={out[cell+'_od_z']:+.4f}")
    print(f"curves={out['curves_certified']}/4 "
          f"structured={out['structured_instances_checked']} "
          f"controls={out['control_instances_checked']} "
          f"bases={out['total_bases_lll_checked']} "
          f"max|z|={out['max_abs_welch_z']:.4f} "
          f"Z_gamma={out['pooled_stouffer_Z_gamma']:+.4f} "
          f"Z_od={out['pooled_stouffer_Z_od']:+.4f} "
          f"supported={out['hypothesis_supported']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
