#!/usr/bin/env python3
"""verify_t10812.py — Exact Semaev S_3 census of reciprocal-x factor bases (T-10812).

Pure stdlib, deterministic, seeded. Scope: elliptic-curve discrete logarithm
factor-base pseudorandomness on prime-order curves (academic, synthetic small
12-bit prime fields only; no real-world system is targeted).

For each certified curve E_p: y^2 = x^3 + x + b_p,
  (p, b_p, r_p) = (1009,14,1013), (1511,22,1571), (2003,20,2083),
                  (2503,97,2477), (3001,31,3067), (4001,27,4019)
and each alpha in {0.75, 1.0, 1.25}:
  m = floor(alpha * 2*sqrt(r))
  X* = {x in F_p^* : x^3+x+b is a nonzero square mod p}; canonical point
       P_x = (x, y_x) with y_x in [1, (p-1)/2] (one representative per +/- pair).
  Reciprocal-x factor base: first m points of X* ordered by u(x)=x^{-1} mod p
       ascending (ties impossible: u is injective on F_p^*).
  N=40 controls: random.Random(20260000 + p + round(1000*alpha)).sample(
      sorted(X*), m)  -- matched uniform subsets of the same size.
Per cell compute:
  R = exact signed S_3 relation count = # unordered triples {i,j,k} of distinct
      points with s_i P_i + s_j P_j + s_k P_k = O for some signs s in {+/-1},
      counted once per triple (pair enumeration P_i + s_j P_j = +/- P_k,
      third index k > j).
  rho = rank over F_r of the signed R x m incidence matrix (one row per relation,
      entries +/-1 expressing the relation via canonical negation-pair reps).
Consistency checks (all must be zero):
  S_3 violation: Semaev S_3(x1,x2,x3) != 0 mod p on a counted relation triple.
  tilde_S_3 violation: a permuted variable-single-out S_3 evaluation != 0.
  kernel violation: signed point sum != O, or A_row * k != 0 mod r where k is
      the discrete-log vector of canonical reps relative to the base rep (BSGS).
Controls give mu/sd; per-curve z = (R - mu)/sd; pooled Stouffer Z = sum_p z_p/sqrt(6)
at every alpha. Test: any alpha with systematic deviation beyond |z_p|<=3.0 or
|Z_pool|<=2.5?
"""
import json
import math
import random
import statistics
import sys

CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
ALPHAS = (0.75, 1.0, 1.25)
N_CONTROL = 40
Z_THRESH = 3.0
Z_POOL_THRESH = 2.5


# ---------- modular arithmetic ----------

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    if e == p - 1:
        return -1
    return e


def tonelli_shanks(n, p):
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
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
            if i == m:
                return None  # should not happen for prime p
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p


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
        # doubling
        lam = ((3 * x1 * x1 + 1) * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


# ---------- Semaev S_3 (derived from x(P1 +/- P2) = x3, squared; symmetric zero set) ----------

def f_curve(x, p, b):
    return (x * x * x + x + b) % p  # a = 1


def s3_via(x_single, x_a, x_b, p, b):
    """Semaev-style condition singling out x_single: x(P_a +/- P_b) = x_single.
    Zero-set equals {S_3(x1,x2,x3) == 0} for distinct x's with nonzero y."""
    fa = f_curve(x_a, p, b)
    fb = f_curve(x_b, p, b)
    s = (x_a + x_b + x_single) % p
    dx = (x_b - x_a) % p
    D = (s * dx * dx - fa - fb) % p
    return (D * D - 4 * fa * fb) % p


def s3_direct(xi, xj, xk, p, b):
    return s3_via(xk, xi, xj, p, b)


def s3_perm_1(xi, xj, xk, p, b):
    return s3_via(xi, xj, xk, p, b)


def s3_perm_2(xi, xj, xk, p, b):
    return s3_via(xj, xk, xi, p, b)


# ---------- discrete log (BSGS) for kernel check ----------

def dlog_bsgs(P, G, r, p):
    """k in [0, r) with [k] G == P; G has prime order r."""
    m = math.isqrt(r) + 1
    tab = {}
    cur = None
    for j in range(m):
        tab[cur] = j
        cur = ec_add(cur, G, p)
    # factor = [-m] G
    neg_mG = ec_neg(ec_mul(m, G, p), p)
    cur = P
    for i in range(m + 1):
        if cur in tab:
            k = (i * m + tab[cur]) % r
            if ec_mul(k, G, p) == P:
                return k
        cur = ec_add(cur, neg_mG, p)
    return None  # should not happen if G generates


# ---------- core cell analysis ----------

def analyze_set(points, p, r, b, G, k_of_point):
    """Return (R, rows, violations, rho) for a set of canonical points."""
    index = {pt[0]: i for i, pt in enumerate(points)}
    m = len(points)
    rows = []
    R = 0
    s3_viol = 0
    tilde_viol = 0
    point_sum_viol = 0
    for i in range(m):
        xi, yi = points[i]
        for j in range(i + 1, m):
            xj, yj = points[j]
            inv = pow((xj - xi) % p, p - 2, p)
            lam_p = ((yj - yi) * inv) % p      # P_i + P_j
            lam_m = (-(yi + yj) * inv) % p     # P_i - P_j
            xp = (lam_p * lam_p - xi - xj) % p
            yp = (lam_p * (xi - xp) - yi) % p
            xm = (lam_m * lam_m - xi - xj) % p
            ym = (lam_m * (xi - xm) - yi) % p
            for (xw, yw, sj) in ((xp, yp, 1), (xm, ym, -1)):
                k = index.get(xw)
                if k is None or k <= j:
                    continue
                xk, yk = points[k]
                if yw == yk:
                    sk = -1  # W = +P_k  ->  P_i + sj P_j - P_k = O
                else:
                    sk = 1   # W = -P_k  ->  P_i + sj P_j + P_k = O
                # direct point-arithmetic verification of the signed relation
                Pj = points[j] if sj == 1 else ec_neg(points[j], p)
                Pk = points[k] if sk == 1 else ec_neg(points[k], p)
                acc = ec_add(ec_add(points[i], Pj, p), Pk, p)
                if acc is not None:
                    point_sum_viol += 1
                # Semaev S_3 algebraic check (direct + two permuted "tilde" forms)
                v0 = s3_direct(xi, xj, xk, p, b)
                v1 = s3_perm_1(xi, xj, xk, p, b)
                v2 = s3_perm_2(xi, xj, xk, p, b)
                if v0 != 0:
                    s3_viol += 1
                if v0 == 0 and (v1 != 0 or v2 != 0):
                    tilde_viol += 1
                rows.append((i, j, k, sj, sk))
                R += 1
    # kernel check: A_row * kvec == 0 mod r for every row (discrete-log form)
    kernel_viol = 0
    kvec = [k_of_point[pt] for pt in points]
    for (i, j, k, sj, sk) in rows:
        if (kvec[i] + sj * kvec[j] + sk * kvec[k]) % r != 0:
            kernel_viol += 1
    # rank over F_r of the signed R x m matrix
    rho = rank_fr(rows, m, r)
    violations = {
        "s3": s3_viol,
        "tilde_s3": tilde_viol,
        "point_sum": point_sum_viol,
        "kernel": kernel_viol,
    }
    return R, rho, violations


def rank_fr(rows, m, r):
    mat = []
    for (i, j, k, sj, sk) in rows:
        row = [0] * m
        row[i] = 1 % r
        row[j] = sj % r
        row[k] = sk % r
        mat.append(row)
    rank = 0
    for col in range(m):
        piv = None
        for row in range(rank, len(mat)):
            if mat[row][col] % r != 0:
                piv = row
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv = pow(mat[rank][col] % r, r - 2, r)
        mat[rank] = [(v * inv) % r for v in mat[rank]]
        for row in range(len(mat)):
            if row != rank and mat[row][col] % r != 0:
                factor = mat[row][col] % r
                mat[row] = [(a - factor * b) % r for a, b in zip(mat[row], mat[rank])]
        rank += 1
        if rank == len(mat):
            break
    return rank


def zscore(value, mu, sd):
    if sd == 0:
        return 0.0
    return (value - mu) / sd


# ---------- curve certification ----------

def certify_curve(p, b, r):
    # #E(F_p) = p + 1 + sum legendre(f(x))
    s = 0
    for x in range(p):
        s += legendre(f_curve(x, p, b), p)
    order = p + 1 + s
    # r prime (trial division, tiny)
    r_prime = r > 1 and all(r % d for d in range(2, math.isqrt(r) + 1))
    return order, r_prime


def build_points(p, b):
    """X* and canonical points (x, y_x), 1 <= y_x <= (p-1)/2."""
    half = (p - 1) // 2
    xs = []
    pts = {}
    for x in range(1, p):
        fx = f_curve(x, p, b)
        if fx == 0:
            continue
        if legendre(fx, p) != 1:
            continue
        y = tonelli_shanks(fx, p)
        y = min(y, p - y)
        if y < 1 or y > half:
            y = p - y
        xs.append(x)
        pts[x] = (x, y)
    return xs, pts


def run_cell(p, b, r, m, seed, G, k_of_point):
    xs, pts = build_points(p, b)
    half = (p - 1) // 2
    # reciprocal-x order: ascending u(x) = x^{-1} mod p
    order = sorted(xs, key=lambda x: pow(x, p - 2, p))
    base_pts = [pts[x] for x in order[:m]]
    R, rho, viol = analyze_set(base_pts, p, r, b, G, k_of_point)
    # controls
    rng = random.Random(seed)
    sorted_xs = sorted(xs)
    R_ctrl = []
    rho_ctrl = []
    viol_ctrl = {"s3": 0, "tilde_s3": 0, "point_sum": 0, "kernel": 0}
    for _ in range(N_CONTROL):
        sub = rng.sample(sorted_xs, m)
        sub_pts = [pts[x] for x in sub]
        Rc, rhoc, violc = analyze_set(sub_pts, p, r, b, G, k_of_point)
        R_ctrl.append(Rc)
        rho_ctrl.append(rhoc)
        for key in viol_ctrl:
            viol_ctrl[key] += violc[key]
    return {
        "m": m,
        "size_xstar": len(xs),
        "R": R,
        "rho": rho,
        "violations": viol,
        "R_controls": R_ctrl,
        "rho_controls": rho_ctrl,
        "mu_R": statistics.mean(R_ctrl),
        "sd_R": statistics.pstdev(R_ctrl),
        "sd_R_sample": statistics.stdev(R_ctrl) if N_CONTROL > 1 else 0.0,
        "mu_rho": statistics.mean(rho_ctrl),
        "sd_rho": statistics.pstdev(rho_ctrl),
        "violations_controls": viol_ctrl,
        "seed": seed,
    }


def main():
    t0 = __import__("time").time()
    results = {"curves": [], "ok": True}
    all_ok = True
    for (p, b, r) in CURVES:
        order, r_prime = certify_curve(p, b, r)
        certified = (order == r) and r_prime
        if not certified:
            all_ok = False
        xs, pts = build_points(p, b)
        G = pts[xs[0]]
        # [r] G == O certifies G has order r (r prime, G != O)
        if ec_mul(r, G, p) is not None:
            all_ok = False
        # discrete logs of all canonical points relative to G
        k_of_point = {}
        for pt in pts.values():
            kk = dlog_bsgs(pt, G, r, p)
            if kk is None:
                all_ok = False
                kk = 0
            k_of_point[pt] = kk
        curve_result = {
            "p": p, "b": b, "r": r,
            "certified": certified, "group_order_computed": order,
            "r_prime": r_prime, "size_Xstar": len(xs),
            "alphas": [],
        }
        for alpha in ALPHAS:
            m = math.floor(alpha * 2.0 * math.sqrt(r))
            seed = 20260000 + p + round(1000 * alpha)
            cell = run_cell(p, b, r, m, seed, G, k_of_point)
            mu_R = cell["mu_R"]
            sd_R = cell["sd_R_sample"]
            mu_rho = cell["mu_rho"]
            sd_rho_sample = statistics.stdev(cell["rho_controls"]) if N_CONTROL > 1 else 0.0
            z_R = zscore(cell["R"], mu_R, sd_R)
            z_rho = zscore(cell["rho"], mu_rho, sd_rho_sample)
            cell["z_R"] = z_R
            cell["z_rho"] = z_rho
            cell["alpha"] = alpha
            # threshold tests
            cell["pass_z_R"] = abs(z_R) <= Z_THRESH
            cell["pass_z_rho"] = abs(z_rho) <= Z_THRESH
            cell["pass_violations"] = (cell["violations"]["s3"] == 0
                                       and cell["violations"]["tilde_s3"] == 0
                                       and cell["violations"]["point_sum"] == 0
                                       and cell["violations"]["kernel"] == 0
                                       and cell["violations_controls"]["s3"] == 0
                                       and cell["violations_controls"]["tilde_s3"] == 0
                                       and cell["violations_controls"]["point_sum"] == 0
                                       and cell["violations_controls"]["kernel"] == 0)
            if not (cell["pass_violations"] and cell["pass_z_R"] and cell["pass_z_rho"]):
                all_ok = False
            curve_result["alphas"].append(cell)
        results["curves"].append(curve_result)

    # pooled Stouffer Z per alpha
    results["by_alpha"] = {}
    for ai, alpha in enumerate(ALPHAS):
        zRs = [c["alphas"][ai]["z_R"] for c in results["curves"]]
        zrhos = [c["alphas"][ai]["z_rho"] for c in results["curves"]]
        Z_R = sum(zRs) / math.sqrt(len(zRs))
        Z_rho = sum(zrhos) / math.sqrt(len(zrhos))
        pass_pool = (abs(Z_R) <= Z_POOL_THRESH) and (abs(Z_rho) <= Z_POOL_THRESH)
        results["by_alpha"][str(alpha)] = {
            "z_R": zRs,
            "z_rho": zrhos,
            "Z_R": Z_R,
            "Z_rho": Z_rho,
            "pass_Z_R": abs(Z_R) <= Z_POOL_THRESH,
            "pass_Z_rho": abs(Z_rho) <= Z_POOL_THRESH,
            "pass_pool": pass_pool,
        }
        if not pass_pool:
            all_ok = False

    results["thresholds"] = {"z": Z_THRESH, "Z_pool": Z_POOL_THRESH}
    results["all_within_thresholds"] = all_ok
    results["outcome"] = "supports" if all_ok else "refutes"
    results["runtime_s"] = round(__import__("time").time() - t0, 3)
    results["ok"] = True

    # ---- human-readable report ----
    lines = []
    lines.append("# T-10812 Results: reciprocal-x factor base S_3 size sweep")
    lines.append("")
    lines.append("Method: exact pure-stdlib Semaev S_3 census. Factor base = first m points of")
    lines.append("X* ordered by u(x)=x^{-1} mod p ascending, canonical y in [1,(p-1)/2],")
    lines.append("m = floor(alpha * 2*sqrt(r)), alpha in {0.75, 1.0, 1.25}. Controls: N=40")
    lines.append("matched uniform subsets, random.Random(20260000 + p + round(1000*alpha)).")
    lines.append("R = exact signed S_3 relation count (unordered triples, counted once),")
    lines.append("rho = rank over F_r of the signed relation matrix.")
    lines.append("")
    lines.append("| Curve (p,r) | alpha | m | |X*| | R | mu_R | sd_R | z_R | rho | z_rho | viol S3/tS3/psum/ker |")
    lines.append("|-------------|-------|---|------|---|------|------|-----|-----|-------|----------------------|")
    for c in results["curves"]:
        for cell in c["alphas"]:
            v = cell["violations"]
            lines.append("| p=%d r=%d | %s | %d | %d | %d | %.4f | %.4f | %+.4f | %d | %+.4f | %d/%d/%d/%d |"
                         % (c["p"], c["r"], cell["alpha"], cell["m"], cell["size_xstar"],
                            cell["R"], cell["mu_R"], cell["sd_R_sample"], cell["z_R"],
                            cell["rho"], cell["z_rho"],
                            v["s3"], v["tilde_s3"], v["point_sum"], v["kernel"]))
    lines.append("")
    lines.append("Pooled Stouffer Z (Z = sum_p z_p / sqrt(6)):")
    for alpha in ALPHAS:
        ba = results["by_alpha"][str(alpha)]
        lines.append("  alpha=%s: Z_R=%+.4f (|Z|<=2.5: %s)  Z_rho=%+.4f (<=2.5: %s)"
                     % (alpha, ba["Z_R"], ba["pass_Z_R"], ba["Z_rho"], ba["pass_Z_rho"]))
    lines.append("")
    lines.append("Decision rule: no systematic reciprocal-x deviation iff every cell has zero")
    lines.append("violations and all |z|<=3.0 and |Z_pool|<=2.5 at every alpha.")
    lines.append("Result: %s  (all_within_thresholds=%s)" % (results["outcome"], all_ok))
    report = "\n".join(lines)
    print(report)
    print("")
    print("ECDLP_RESULT_JSON: %s" % json.dumps({"ok": True, "results": results,
                                          "report_summary": report[:2000]}))
    return 0 if all_ok else 0  # exit 0 either way; outcome is data


if __name__ == "__main__":
    sys.exit(main())
