#!/usr/bin/env python3
"""
T-10811: Inverse-square reciprocal-x factor bases on six certified prime-order curves.
Semaev S_3 relation census and F_r-rank comparison vs seeded random controls.

Conventions (replicating T-10771 / T-10812, inverse-square sort key u2 = x^-2 mod p):
- m_p = floor(2*sqrt(r_p)) = isqrt(4*r_p)
- X*(E_p) = {x in F_p^* : x^3 + x + b_p is a nonzero square}
- canonical point P_x = (x, y_x), 1 <= y_x <= (p-1)/2
- sort X* by u2(x) = x^-2 mod p ascending, take first m_p
- enumerate all signed S_3 relations P_i + eps2 P_j + eps3 P_k = O
  with (eps2,eps3) in {+1,-1}^2 and distinct i<j<k
- relation matrix over F_{r_p}; R = #relations, rank = F_r-rank
- controls: N=40 random size-m_p subsets via ONE random.Random(20260000+p)
  per curve, calling .sample(sorted_X_star_by_x, m_p) forty times
- z-scores with sample stdev (ddof=1); Stouffer pooled Z = sum(z_p)/sqrt(6)
- thresholds: max_p |z_p(R)| <= 3.0, max_p |z_p(rank)| <= 3.0,
              |Z_pool(R)| <= 2.5, |Z_pool(rank)| <= 2.5
- zero violations on S_3, tilde_S_3 (product over 8 sign branches),
  and relation validity (point sum = O) across bases + 240 controls
"""
import random
import math
import json
import sys
from math import isqrt, sqrt

CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
SEED_BASE = 20260000
N_CONTROLS = 40


# ----------------------------- number theory -----------------------------

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    return -1 if e == p - 1 else 1


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = isqrt(n)
    for q in range(3, d + 1, 2):
        if n % q == 0:
            return False
    return True


def sqrt_mod(a, p):
    """Return a square root of a mod p, or None if non-residue."""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    # Tonelli-Shanks
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i


# ----------------------------- elliptic curve -----------------------------

def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 1) * pow(2 * y1, p - 2, p)) % p
    else:
        lam = (((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y) % p)


def s3(x1, x2, x3, b, p):
    """Semaev S_3 for y^2 = x^3 + x + b.
    Zero set = {one of P1 +/- P2 +/- P3 = O}. Symmetric in (x1,x2,x3)."""
    y1sq = (x1 * x1 * x1 + x1 + b) % p
    y2sq = (x2 * x2 * x2 + x2 + b) % p
    S = (x1 + x2 + x3) % p
    C = (x1 - x2) % p
    C2 = (C * C) % p
    A = (y1sq + y2sq - S * C2) % p
    return (A * A - 4 * y1sq * y2sq) % p


def tilde_s3(x1, x2, x3, b, p):
    """tilde_S_3(u1,u2,u3) evaluated at actual x's: product over the 8 sign
    branches of S_3(tau1 x1, tau2 x2, tau3 x3). Denominator-clearing factors
    are nonzero (u_m = x_m^-2 != 0), so the zero test is the product == 0."""
    prod = 1
    for t1 in (1, -1):
        for t2 in (1, -1):
            for t3 in (1, -1):
                prod = (prod * s3((t1 * x1) % p, (t2 * x2) % p, (t3 * x3) % p, b, p)) % p
    return prod


def count_order(p, b):
    """#E(F_p) = 1 + sum_{x=0}^{p-1} (1 + legendre(f(x))) = p + 1 + sum legendre."""
    total = 1  # point at infinity
    for x in range(p):
        fx = (x * x * x + x + b) % p
        total += 1 + legendre(fx, p)
    return total


def build_curve(p, b, r):
    """Recertify order == prime r; build X*(E_p) with canonical points."""
    n = count_order(p, b)
    assert n == r, f"p={p}: #E(F_p)={n} != r={r}"
    assert is_prime(r), f"r={r} is not prime"
    xs = []
    pts = {}
    for x in range(1, p):  # F_p^*
        fx = (x * x * x + x + b) % p
        if fx == 0:
            continue
        if legendre(fx, p) == 1:
            s = sqrt_mod(fx, p)
            y = min(s, p - s)  # in [1, (p-1)/2]
            xs.append(x)
            pts[x] = (x, y)
    return sorted(xs), pts


def factor_base(p, b, sorted_by_x, m):
    """Sort X* by u2=x^-2 mod p ascending, take first m canonical points."""
    keyed = [(pow(x, p - 3, p), x) for x in sorted_by_x]  # x^-2 = x^(p-3)
    keyed.sort(key=lambda t: t[0])
    chosen = [x for (_, x) in keyed[:m]]
    pts = {}
    for x in chosen:
        fx = (x * x * x + x + b) % p
        s = sqrt_mod(fx, p)
        pts[x] = (x, min(s, p - s))
    return chosen, pts  # chosen = x-coords in u2-sorted order


# ----------------------------- relation enumeration -----------------------------

def enumerate_relations(xs, pts, p, b, r):
    """Return list of relations: each is (i, j, k, eps2, eps3) with i<j<k,
    meaning P_i + eps2 P_j + eps3 P_k = O, columns indexed by position in xs."""
    index = {x: i for i, x in enumerate(xs)}
    points = [pts[x] for x in xs]
    m = len(xs)
    relations = []  # (i, j, k, eps2, eps3)
    s3_violations = 0
    tilde_violations = 0
    point_violations = 0
    for i in range(m):
        Pi = points[i]
        xi = xs[i]
        yi = Pi[1]
        for j in range(i + 1, m):
            Pj = points[j]
            xj = xs[j]
            yj = Pj[1]
            dx = (xj - xi) % p
            inv_dx = pow(dx, p - 2, p)
            # P_i + P_j : lam = (yj - yi) / (xj - xi)
            lam_p = ((yj - yi) * inv_dx) % p
            xS = (lam_p * lam_p - xi - xj) % p
            yS = (lam_p * (xi - xS) - yi) % p
            k = index.get(xS)
            if k is not None and k > j:
                Pk = points[k]
                if Pk[0] == xS:
                    if Pk[1] == yS:
                        # P_i + P_j = P_k  ->  P_i + P_j - P_k = O  (eps2=+1, eps3=-1)
                        relations.append((i, j, k, 1, -1))
                    elif Pk[1] == (p - yS) % p:
                        # P_i + P_j = -P_k -> P_i + P_j + P_k = O  (eps2=+1, eps3=+1)
                        relations.append((i, j, k, 1, 1))
            # P_i - P_j = P_i + (-P_j) : lam = ((-yj) - yi) / (xj - xi)
            lam_m = (((-yj) - yi) * inv_dx) % p
            xD = (lam_m * lam_m - xi - xj) % p
            yD = (lam_m * (xi - xD) - yi) % p
            k = index.get(xD)
            if k is not None and k > j:
                Pk = points[k]
                if Pk[0] == xD:
                    if Pk[1] == yD:
                        # P_i - P_j = P_k -> P_i - P_j - P_k = O (eps2=-1, eps3=-1)
                        relations.append((i, j, k, -1, -1))
                    elif Pk[1] == (p - yD) % p:
                        # P_i - P_j = -P_k -> P_i - P_j + P_k = O (eps2=-1, eps3=+1)
                        relations.append((i, j, k, -1, 1))
    # verification checks (zero violations required)
    for (i, j, k, e2, e3) in relations:
        xi, xj, xk = xs[i], xs[j], xs[k]
        if s3(xi, xj, xk, b, p) != 0:
            s3_violations += 1
        if tilde_s3(xi, xj, xk, b, p) != 0:
            tilde_violations += 1
        # point-sum validity: P_i + e2 P_j + e3 P_k == O
        acc = points[i]
        if e2 == 1:
            acc = ec_add(acc, points[j], p)
        else:
            acc = ec_add(acc, ec_neg(points[j], p), p)
        if e3 == 1:
            acc = ec_add(acc, points[k], p)
        else:
            acc = ec_add(acc, ec_neg(points[k], p), p)
        if acc is not None:
            point_violations += 1
    return relations, s3_violations, tilde_violations, point_violations


def relation_matrix(relations, m, r):
    M = []
    for (i, j, k, e2, e3) in relations:
        row = [0] * m
        row[i] = 1 % r
        row[j] = e2 % r
        row[k] = e3 % r
        M.append(row)
    return M


def rank_mod(rows, ncols, mod):
    if not rows:
        return 0
    M = [row[:] for row in rows]
    nrow = len(M)
    used = [False] * nrow
    rank = 0
    for col in range(ncols):
        piv = None
        for i in range(nrow):
            if not used[i] and M[i][col] % mod != 0:
                piv = i
                break
        if piv is None:
            continue
        used[piv] = True
        inv = pow(M[piv][col] % mod, mod - 2, mod)
        M[piv] = [(v * inv) % mod for v in M[piv]]
        for i in range(nrow):
            if i != piv and M[i][col] % mod != 0:
                f = M[i][col] % mod
                M[i] = [(a - f * b) % mod for a, b in zip(M[i], M[piv])]
        rank += 1
        if rank == nrow:
            break
    return rank


def mean(xs):
    return sum(xs) / len(xs)


def stdev_sample(xs):
    n = len(xs)
    if n < 2:
        return 0.0
    mu = mean(xs)
    return math.sqrt(sum((x - mu) ** 2 for x in xs) / (n - 1))


# ----------------------------- per-curve experiment -----------------------------

def run_curve(p, b, r):
    m = isqrt(4 * r)
    sorted_by_x, pts = build_curve(p, b, r)
    assert len(sorted_by_x) >= m, f"p={p}: |X*|={len(sorted_by_x)} < m={m}"
    xs, fpts = factor_base(p, b, sorted_by_x, m)
    relations, s3v, tildev, ptv = enumerate_relations(xs, fpts, p, b, r)
    R = len(relations)
    M = relation_matrix(relations, m, r)
    rank = rank_mod(M, m, r)

    # controls
    rng = random.Random(SEED_BASE + p)
    control_R = []
    control_rank = []
    ctrl_s3v = 0
    ctrl_tildev = 0
    ctrl_ptv = 0
    for _ in range(N_CONTROLS):
        sub = rng.sample(sorted_by_x, m)
        sub_sorted = sorted(sub)
        # build points for this subset
        cpts = {}
        for x in sub_sorted:
            fx = (x * x * x + x + b) % p
            s = sqrt_mod(fx, p)
            cpts[x] = (x, min(s, p - s))
        crels, cs3, ctil, cpt = enumerate_relations(sub_sorted, cpts, p, b, r)
        ctrl_s3v += cs3
        ctrl_tildev += ctil
        ctrl_ptv += cpt
        cM = relation_matrix(crels, m, r)
        control_R.append(len(crels))
        control_rank.append(rank_mod(cM, m, r))

    def zsc(base_val, ctrl_vals):
        sd = stdev_sample(ctrl_vals)
        if sd == 0:
            return 0.0, mean(ctrl_vals), sd
        return (base_val - mean(ctrl_vals)) / sd, mean(ctrl_vals), sd

    zR, meanR, sdR = zsc(R, control_R)
    zrank, meanrank, sdrank = zsc(rank, control_rank)

    return {
        "p": p, "b": b, "r": r, "m": m, "Xstar_size": len(sorted_by_x),
        "R": R, "rank": rank,
        "ctrl_R_mean": meanR, "ctrl_R_sd": sdR,
        "ctrl_rank_mean": meanrank, "ctrl_rank_sd": sdrank,
        "z_R": zR, "z_rank": zrank,
        "control_R": control_R,
        "control_rank": control_rank,
        "violations": {"s3": s3v, "tilde_s3": tildev, "point": ptv,
                       "ctrl_s3": ctrl_s3v, "ctrl_tilde_s3": ctrl_tildev,
                       "ctrl_point": ctrl_ptv},
    }


# ----------------------------- main -----------------------------

def main():
    results = []
    all_violations = 0
    for (p, b, r) in CURVES:
        res = run_curve(p, b, r)
        results.append(res)
        all_violations += sum(res["violations"].values())

    zRs = [res["z_R"] for res in results]
    zranks = [res["z_rank"] for res in results]
    Z_pool_R = sum(zRs) / sqrt(6)
    Z_pool_rank = sum(zranks) / sqrt(6)

    max_z_R = max(abs(z) for z in zRs)
    max_z_rank = max(abs(z) for z in zranks)

    thresholds_ok = (
        max_z_R <= 3.0 and max_z_rank <= 3.0
        and abs(Z_pool_R) <= 2.5 and abs(Z_pool_rank) <= 2.5
    )
    zero_violations = all_violations == 0

    outcome = "completed"
    report_lines = []
    report_lines.append("# T-10811 Report — Inverse-square reciprocal-x factor bases")
    report_lines.append("")
    report_lines.append("## Method")
    report_lines.append("Curves: E_p : y^2 = x^3 + x + b_p over F_p with six certified prime orders r_p.")
    report_lines.append("Factor base size m_p = floor(2*sqrt(r_p)) = isqrt(4*r_p).")
    report_lines.append("Sort key: u2(x) = x^-2 mod p (inverse-square reciprocal-x).")
    report_lines.append("Canonical points: 1 <= y_x <= (p-1)/2.")
    report_lines.append("Signed S_3 relations P_i + eps2 P_j + eps3 P_k = O, (eps2,eps3) in {+1,-1}^2, i<j<k.")
    report_lines.append("Relation matrix over F_{r_p}: R = #relations, rank = F_r-rank.")
    report_lines.append(f"Controls: N={N_CONTROLS} per curve via random.Random(20260000+p).sample(sorted_X_star, m_p).")
    report_lines.append("z-scores use sample stdev (ddof=1); Stouffer pooled Z = sum(z_p)/sqrt(6).")
    report_lines.append("")
    report_lines.append("## Recertification & violations")
    report_lines.append(f"All six curve orders recertified equal to prime r_p. Zero violations: {zero_violations}")
    report_lines.append(f"Total invariant violations (bases + 240 controls): {all_violations}")
    report_lines.append("")
    report_lines.append("## Per-curve results")
    report_lines.append("| p | b | r | m | |X*| | R | rank | ctrl_R mean/sd | z_R | ctrl_rank mean/sd | z_rank |")
    for res in results:
        report_lines.append(
            f"| {res['p']} | {res['b']} | {res['r']} | {res['m']} | {res['Xstar_size']} | "
            f"{res['R']} | {res['rank']} | {res['ctrl_R_mean']:.4f}/{res['ctrl_R_sd']:.4f} | "
            f"{res['z_R']:+.4f} | {res['ctrl_rank_mean']:.4f}/{res['ctrl_rank_sd']:.4f} | "
            f"{res['z_rank']:+.4f} |"
        )
    report_lines.append("")
    report_lines.append("## Pooled statistics")
    report_lines.append(f"z_R per curve: " + ", ".join(f"{z:+.4f}" for z in zRs))
    report_lines.append(f"z_rank per curve: " + ", ".join(f"{z:+.4f}" for z in zranks))
    report_lines.append(f"Z_pool(R) = {Z_pool_R:+.6f} (threshold |Z| <= 2.5)")
    report_lines.append(f"Z_pool(rank) = {Z_pool_rank:+.6f} (threshold |Z| <= 2.5)")
    report_lines.append(f"max |z_p(R)| = {max_z_R:.4f} (threshold <= 3.0)")
    report_lines.append(f"max |z_p(rank)| = {max_z_rank:.4f} (threshold <= 3.0)")
    report_lines.append("")
    report_lines.append("## Verdict")
    report_lines.append(f"max |z_p| <= 3.0: {max_z_R <= 3.0 and max_z_rank <= 3.0}")
    report_lines.append(f"|Z_pool| <= 2.5: {abs(Z_pool_R) <= 2.5 and abs(Z_pool_rank) <= 2.5}")
    report_lines.append(f"Zero violations: {zero_violations}")
    verdict = "supports" if thresholds_ok and zero_violations else "refutes"
    report_lines.append(f"Outcome: {verdict} — inverse-square reciprocal-x bases {'are' if thresholds_ok else 'are not'} statistically indistinguishable from matched random bases at the stated thresholds.")
    report = "\n".join(report_lines) + "\n"

    result = {
        "ok": bool(thresholds_ok and zero_violations),
        "zero_violations": zero_violations,
        "thresholds_ok": bool(thresholds_ok),
        "max_abs_z_R": max_z_R,
        "max_abs_z_rank": max_z_rank,
        "Z_pool_R": Z_pool_R,
        "Z_pool_rank": Z_pool_rank,
        "outcome": verdict,
        "curves": results,
    }
    print(json.dumps(result, indent=2))
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": result["ok"]}))
    with open("REPORT.md", "w") as f:
        f.write(report)
    with open("results_t10811.json", "w") as f:
        json.dump(result, f, indent=2)


if __name__ == "__main__":
    main()
