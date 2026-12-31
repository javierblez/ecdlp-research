#!/usr/bin/env python3
"""
Semaev S_m relation-hypergraph percolation near factor-base size c*r^(1/m).

Pure Python standard library. For certified prime-order curves y^2=x^3+x+b:
  * factor base = first B x-coordinates in [0,p) with x^3+x+b a nonzero square,
  * exact S_m relations = distinct m-subsets of the factor base admitting a signed
    zero sum (Semaev summation polynomial zero), found by meet-in-the-middle,
  * hypergraph metrics: average degree mE/B, 2-core peeling, Perron proxy
    (degree-normalized adjacency spectral radius of the 2-core), F_2 incidence rank,
  * scans c and tests the hypothesis "average degree ~ linear in c, sharp crossing c_m".
"""
import json, math, random, sys
from itertools import combinations
from collections import defaultdict, deque

# ---------- basic finite-field / curve helpers ----------
def inv(a, p):
    return pow(a % p, -1, p)

def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

def mul(n, P, p, a):
    R = None; Q = P
    while n > 0:
        if n & 1:
            R = add(R, Q, p, a)
        Q = add(Q, Q, p, a)
        if Q is None:
            break
        n >>= 1
    return R

def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0

def sqrt_mod(f, p):
    f %= p
    if f == 0:
        return 0
    if pow(f, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(f, (p + 1) // 4, p)
    q = p - 1; s = 0
    while q % 2 == 0:
        s += 1; q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s; c = pow(z, q, p); t = pow(f, q, p); r = pow(f, (q + 1) // 2, p)
    while t != 1:
        i = 1; tt = t * t % p
        while tt != 1:
            tt = tt * tt % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p; c = b * b % p; t = t * c % p; m = i
    return r

def legendre(f, p):
    f %= p
    if f == 0:
        return 0
    return 1 if pow(f, (p - 1) // 2, p) == 1 else -1

def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1; s = 0
    while d % 2 == 0:
        s += 1; d //= 2
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if a >= n:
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

def count_legendre(p, a, b):
    """#E(F_p) = p+1+sum_x chi(x^3+ax+b)."""
    s = 0
    for x in range(p):
        s += legendre((x * x * x + a * x + b) % p, p)
    return p + 1 + s

def count_residues(p, a, b):
    """Independent count: explicit affine y-enumeration via a residue set,
    plus the point at infinity."""
    res = {y * y % p for y in range(p)}
    aff = 0
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if f == 0:
            aff += 1
        elif f in res:
            aff += 2
    return 1 + aff

def factor_int(n):
    fs = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.append(d); n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append(n)
    return fs

def certify_curve(p, a, b, r, P):
    """Two independent point counts + primality + rP=O + nondegeneracy."""
    n1 = count_legendre(p, a, b)
    n2 = count_residues(p, a, b)
    disc = (4 * a * a * a + 27 * b * b) % p
    checks = {
        "p": p, "a": a, "b": b, "r": r, "P": [P[0], P[1]] if P else None,
        "count_legendre": n1, "count_residues": n2,
        "counts_agree": n1 == n2,
        "counts_equal_r": n1 == r == n2,
        "r_prime": is_prime(r),
        "r_neq_p": r != p,
        "rP_is_infinity": mul(r, P, p, a) is None,
        "P_is_infinity": P is None,
        "nonsingular": disc != 0,
        "P_on_curve": on_curve(P, p, a, b),
    }
    checks["certified"] = all([checks["counts_agree"], checks["counts_equal_r"],
                              checks["r_prime"], checks["r_neq_p"],
                              checks["rP_is_infinity"], not checks["P_is_infinity"],
                              checks["nonsingular"], checks["P_on_curve"]])
    return checks

# ---------- factor base ----------
def factor_base(p, a, b, B):
    xs = []; ys = []
    x = 0
    while len(xs) < B:
        f = (x * x * x + a * x + b) % p
        if f != 0 and legendre(f, p) == 1:
            y = sqrt_mod(f, p)
            xs.append(x); ys.append(y)
        x += 1
    return xs, ys

def pts_from(xs, ys):
    return [(xs[i], ys[i]) for i in range(len(xs))]

# ---------- exact signed S_m relations by MITM ----------
def point_hash(P, p):
    if P is None:
        return -1
    return P[0] * p + P[1]

def neg_hash(h, p):
    if h == -1:
        return -1
    x = h // p; y = h % p
    return x * p + ((p - y) % p)

def gen_sums(pts, k, p, a, fixed=True):
    """All signed sums of k distinct factor-base points.

    fixed=True: sign of the smallest index in each k-subset is forced +.
    fixed=False: all 2^k sign patterns.
    Returns list of (mask, point_hash).
    """
    n = len(pts)
    out = []
    for comb in combinations(range(n), k):
        if fixed:
            s0 = min(comb)
            others = [i for i in comb if i != s0]
            for bits in range(1 << len(others)):
                T = pts[s0]
                for j, i in enumerate(others):
                    P = pts[i] if ((bits >> j) & 1) == 0 else (pts[i][0], (-pts[i][1]) % p)
                    T = add(T, P, p, a)
                out.append((sum(1 << i for i in comb), point_hash(T, p)))
        else:
            for bits in range(1 << k):
                T = None
                for j, i in enumerate(comb):
                    P = pts[i] if ((bits >> j) & 1) == 0 else (pts[i][0], (-pts[i][1]) % p)
                    T = add(T, P, p, a)
                out.append((sum(1 << i for i in comb), point_hash(T, p)))
    return out

def mitm_edges(pts, m, p, a, k=None):
    """Set of m-subsets (bitmasks) admitting a signed zero sum."""
    n = len(pts)
    if k is None:
        k = m // 2
    first = gen_sums(pts, k, p, a, fixed=True)
    second = gen_sums(pts, m - k, p, a, fixed=False)
    d = defaultdict(list)
    for mask, h in second:
        d[h].append(mask)
    edges = set()
    for mask1, h1 in first:
        for mask2 in d.get(neg_hash(h1, p), ()):
            if mask1 & mask2 == 0:
                edges.add(mask1 | mask2)
    return edges

# ---------- hypergraph metrics ----------
def bitmask_vertices(mask):
    v = []
    while mask:
        lb = mask & -mask
        v.append(lb.bit_length() - 1)
        mask -= lb
    return v

def core_and_metrics(edges, B, m):
    edge_list = list(edges)
    E = len(edge_list)
    adj = [[] for _ in range(B)]
    for ei, e in enumerate(edge_list):
        for v in bitmask_vertices(e):
            adj[v].append(ei)
    degree = [len(adj[v]) for v in range(B)]
    active_v = [True] * B
    removed_e = [False] * E
    q = deque(v for v in range(B) if degree[v] < 2)
    while q:
        v = q.popleft()
        if not active_v[v]:
            continue
        active_v[v] = False
        for ei in adj[v]:
            if removed_e[ei]:
                continue
            removed_e[ei] = True
            e = edge_list[ei]
            mm = e & ~(1 << v)
            for u in bitmask_vertices(mm):
                if active_v[u]:
                    degree[u] -= 1
                    if degree[u] < 2:
                        q.append(u)
    core_v = [v for v in range(B) if active_v[v]]
    core_e = [edge_list[ei] for ei in range(E) if not removed_e[ei]]
    ncv = len(core_v); nce = len(core_e)
    # Perron proxy: degree-normalized spectral radius of the core adjacency matrix
    # A_uv = #core edges containing both u,v; lambda_max/(m-1) is the proxy.
    lam = 0.0
    if ncv > 0 and nce > 0:
        idx = {v: i for i, v in enumerate(core_v)}
        A = [[0] * ncv for _ in range(ncv)]
        for e in core_e:
            vs = bitmask_vertices(e)
            for ii in range(len(vs)):
                for jj in range(ii + 1, len(vs)):
                    u = idx[vs[ii]]; w = idx[vs[jj]]
                    A[u][w] += 1; A[w][u] += 1
        v = [1.0] * ncv
        for _ in range(200):
            w = [0.0] * ncv
            for i in range(ncv):
                row = A[i]; s = 0.0
                for j in range(ncv):
                    s += row[j] * v[j]
                w[i] = s
            norm = max(abs(x) for x in w)
            if norm == 0:
                break
            w = [x / norm for x in w]
            if max(abs(w[i] - v[i]) for i in range(ncv)) < 1e-12:
                v = w
                break
            v = w
        lam = sum(A[i][j] * v[i] * v[j] for i in range(ncv) for j in range(ncv)) ** 0.5
        # Rayleigh quotient of the converged vector
        lam = sum(A[i][j] * v[i] * v[j] for i in range(ncv) for j in range(ncv))
        if lam < 0:
            lam = 0.0
    # F_2 incidence rank of the core (columns = edge masks, Gaussian elimination)
    pivots = [None] * B
    rank = 0
    for e in core_e:
        x = e
        while x:
            i = x.bit_length() - 1
            if pivots[i] is None:
                pivots[i] = x; rank += 1
                break
            x ^= pivots[i]
    return {
        "B": B, "E": E, "avg_degree": (m * E / B) if B else 0.0,
        "core_vertices": ncv, "core_edges": nce,
        "core_vertex_fraction": (ncv / B) if B else 0.0,
        "core_edge_fraction": (nce / E) if E else 0.0,
        "pruning_vertex_fraction": 1.0 - (ncv / B) if B else 0.0,
        "perron_raw": lam,
        "perron_proxy": (lam / (m - 1)) if (m > 1 and ncv > 0) else 0.0,
        "incidence_rank_F2": rank,
        "core_incidence_rank_F2": rank,
    }

# ---------- explicit Semaev polynomials ----------
def semaev3_closed(x1, x2, x3, a, b):
    e1 = x1 + x2 + x3
    e2 = x1 * x2 + x2 * x3 + x3 * x1
    e3 = x1 * x2 * x3
    return (e2 - a) ** 2 - 4 * e1 * (e3 + b)

def signed_sum_zero(xs, pts, p, a, m):
    """True iff some sign pattern (fixing xs[0] positive) sums to O."""
    if m == 1:
        return False
    s0 = 0
    others = list(range(1, m))
    for bits in range(1 << len(others)):
        T = pts[s0]
        for j, i in enumerate(others):
            P = pts[i] if ((bits >> j) & 1) == 0 else (pts[i][0], (-pts[i][1]) % p)
            T = add(T, P, p, a)
        if T is None:
            return True
    return False

def semaev_product_value(xs, pts, p, a, m):
    """Explicit sign-product polynomial (x_m-rooted form), evaluated mod p.

    Product over sign patterns of the first m-1 points of (x_m - x(-sum_{i<m} eps_i P_i)).
    Zero iff some signed sum of the first m-1 has x-coordinate x_m, i.e. iff the
    m points admit a signed zero sum (with the m-th sign chosen to match).
    """
    if m < 2:
        return 1
    prod = 1
    others = list(range(m - 1))
    for bits in range(1 << len(others)):
        T = None
        for j, i in enumerate(others):
            P = pts[i] if ((bits >> j) & 1) == 0 else (pts[i][0], (-pts[i][1]) % p)
            T = add(T, P, p, a)
        if T is None:
            continue
        xT = T[0]
        factor = (xs[m - 1] - xT) % p
        prod = (prod * factor) % p
    return prod

def validate_semaev(xs, ys, p, a, b, m, n_pos, n_neg, rng):
    """Compare explicit polynomial zero sets with signed zero-sum matching.

    Positives are drawn from the exact MITM relation set; negatives are random
    m-subsets verified non-relations.  For m=3 the closed elementary-symmetric
    form is used; for m>=4 the explicit sign-product polynomial is used.
    """
    pts = pts_from(xs, ys)
    edges = mitm_edges(pts, m, p, a)
    edge_list = list(edges)
    pos = rng.sample(range(len(edge_list)), min(n_pos, len(edge_list))) if edge_list else []
    neg = []
    guard = 0
    while len(neg) < min(n_neg, 400) and guard < 100000:
        guard += 1
        idx = rng.sample(range(len(xs)), m)
        mask = sum(1 << i for i in idx)
        if mask not in edges:
            neg.append(idx)
    mism = 0; tested_pos = 0; tested_neg = 0
    for j in pos:
        mask = edge_list[j]
        idx = [i for i in range(len(xs)) if (mask >> i) & 1]
        xx = [xs[i] for i in idx]; pp = [pts[i] for i in idx]
        if m == 3:
            poly_zero = (semaev3_closed(xx[0], xx[1], xx[2], a, b) % p == 0)
        else:
            poly_zero = (semaev_product_value(xx, pp, p, a, m) == 0)
        tested_pos += 1
        if not poly_zero:
            mism += 1
    for idx in neg:
        xx = [xs[i] for i in idx]; pp = [pts[i] for i in idx]
        if m == 3:
            poly_zero = (semaev3_closed(xx[0], xx[1], xx[2], a, b) % p == 0)
        else:
            poly_zero = (semaev_product_value(xx, pp, p, a, m) == 0)
        tested_neg += 1
        if poly_zero:
            mism += 1
    return {"m": m, "relation_set_size": len(edge_list),
            "positives_tested": tested_pos, "negatives_tested": tested_neg,
            "mismatches": mism}

b_global = [0]

# ---------- main experiment ----------
def main():
    rng = random.Random(20261231)
    # certified curves: prime group order r, a=1, b chosen so #E=r is prime
    curves = [
        {"p": 1009,  "b": 251,  "r": 1069,   "P": (496, 281)},
        {"p": 2003,  "b": 1427, "r": 2089,   "P": (1537, 1265)},
        {"p": 10007, "b": 122,  "r": 10193,  "P": (8572, 9384)},
        {"p": 20011, "b": 116,  "r": 20149,  "P": (1507, 15389)},
    ]
    a = 1
    cert = []
    for c in curves:
        ch = certify_curve(c["p"], a, c["b"], c["r"], c["P"])
        cert.append(ch)
    main_curve = curves[2]  # p=10007, r=10193 for the full c scan
    p = main_curve["p"]; b = main_curve["b"]; r = main_curve["r"]
    b_global[0] = b

    def scan_curve(pc, bc, rc, scan, max_B):
        res = {}
        for m in (4, 5, 6):
            rows = []
            for c in scan[m]:
                B = int(math.floor(c * rc ** (1.0 / m)))
                if B > max_B[m]:
                    B = max_B[m]
                if B < m:
                    continue
                xs, ys = factor_base(pc, a, bc, B)
                pts = pts_from(xs, ys)
                edges = mitm_edges(pts, m, pc, a)
                met = core_and_metrics(edges, B, m)
                rows.append({"c": c, "B": B, **met})
            pts_fit = [(row["c"], row["avg_degree"]) for row in rows if row["E"] > 0 and row["avg_degree"] > 0]
            alpha = None; r2 = None; beta = None
            if len(pts_fit) >= 3:
                lc = [math.log(x[0]) for x in pts_fit]
                ld = [math.log(x[1]) for x in pts_fit]
                n = len(lc); ml = sum(lc) / n; md = sum(ld) / n
                num = sum((lc[i] - ml) * (ld[i] - md) for i in range(n))
                den = sum((lc[i] - ml) ** 2 for i in range(n))
                alpha = num / den if den else None
                beta = md - alpha * ml if alpha is not None else None
                if alpha is not None:
                    pred = [alpha * x + beta for x in lc]
                    ss_res = sum((ld[i] - pred[i]) ** 2 for i in range(n))
                    ss_tot = sum((x - md) ** 2 for x in ld)
                    r2 = 1 - ss_res / ss_tot if ss_tot else None
            cross_deg = next((row["c"] for row in rows if row["avg_degree"] >= 2), None)
            cross_core = next((row["c"] for row in rows if row["core_edges"] > 0), None)
            res[m] = {
                "curve": {"p": pc, "b": bc, "r": rc},
                "c_values": [row["c"] for row in rows],
                "B_values": [row["B"] for row in rows],
                "relation_counts": [row["E"] for row in rows],
                "avg_degrees": [row["avg_degree"] for row in rows],
                "core_vertex_fractions": [row["core_vertex_fraction"] for row in rows],
                "core_edge_fractions": [row["core_edge_fraction"] for row in rows],
                "perron_proxies": [row["perron_proxy"] for row in rows],
                "incidence_ranks_F2": [row["incidence_rank_F2"] for row in rows],
                "fit_log_degree_vs_log_c": {"alpha": alpha, "beta": beta, "r2": r2,
                                            "n": len(pts_fit)},
                "crossing_c_avg_degree_2": cross_deg,
                "crossing_c_nonempty_2core": cross_core,
                "rows": rows,
            }
        return res

    scan_full = {4: [1, 2, 3, 4, 6, 8, 12, 16, 20],
                 5: [1, 2, 3, 4, 6, 8, 12],
                 6: [1, 2, 3, 4, 6, 8, 12]}
    max_B_full = {4: 200, 5: 80, 6: 63}
    results = scan_curve(p, b, r, scan_full, max_B_full)

    # replication on a second certified curve (p=20011, r=20149) with a reduced grid
    scan_sec = {4: [1, 2, 3, 4, 6, 8, 12],
                5: [1, 2, 3, 4, 6],
                6: [1, 2, 3, 4, 6]}
    max_B_sec = {4: 160, 5: 70, 6: 60}
    sec_curve = curves[3]
    results_secondary = scan_curve(sec_curve["p"], sec_curve["b"], sec_curve["r"],
                                  scan_sec, max_B_sec)

    # explicit Semaev validation on the main curve: positives from the exact
    # relation set, negatives from random distinct-x non-relations.
    xs_all, ys_all = factor_base(p, a, b, max_B_full[6])
    val = {}
    for m in (3, 4, 5, 6):
        if m == 3:
            # use a B=40 base for S_3; construct positives and negatives
            xs3, ys3 = factor_base(p, a, b, 300)
            pts3 = pts_from(xs3, ys3)
            edges3 = mitm_edges(pts3, 3, p, a)
            # random negatives
            neg3 = []
            guard = 0
            while len(neg3) < 500 and guard < 200000:
                guard += 1
                idx = rng.sample(range(len(xs3)), 3)
                if sum(1 << i for i in idx) not in edges3:
                    neg3.append(idx)
            mism = 0; tp = tn = 0
            for mask in list(edges3)[:500]:
                idx = [i for i in range(len(xs3)) if (mask >> i) & 1]
                xx = [xs3[i] for i in idx]
                if semaev3_closed(xx[0], xx[1], xx[2], a, b) % p != 0:
                    mism += 1
                tp += 1
            for idx in neg3:
                xx = [xs3[i] for i in idx]
                if semaev3_closed(xx[0], xx[1], xx[2], a, b) % p == 0:
                    mism += 1
                tn += 1
            val[m] = {"m": m, "relation_set_size": len(edges3),
                      "positives_tested": tp, "negatives_tested": tn, "mismatches": mism}
        else:
            val[m] = validate_semaev(xs_all, ys_all, p, a, b, m, 200, 200, rng)

    out = {
        "ok": True,
        "experiment": "Semaev S_m hypergraph 2-core percolation vs c=B/r^(1/m)",
        "curve": {"p": p, "a": a, "b": b, "r": r, "P": list(main_curve["P"])},
        "factor_base_rule": "first B x in [0,p) with x^3+x+b a nonzero square",
        "relation_rule": "distinct m-subsets admitting a signed zero sum (Semaev S_m=0)",
        "mitm_split": "k=floor(m/2); first list fixed smallest-index sign +; second list all signs; edges deduped",
        "certification": cert,
        "main_curve_certified": all(c["certified"] for c in cert),
        "results_by_m": results,
        "results_by_m_secondary_curve_p20011": results_secondary,
        "semaev_validation": val,
        "hypothesis_test": {
            "claim_linear_in_c": "average degree approximately linear in c",
            "claim_sharp_cm": "sharp m-dependent constant c_m where degree 2 / 2-core appears",
            "measured_exponents": {str(m): results[m]["fit_log_degree_vs_log_c"]["alpha"] for m in results},
            "measured_crossings": {str(m): {"avg_degree_2": results[m]["crossing_c_avg_degree_2"],
                                           "nonempty_2core": results[m]["crossing_c_nonempty_2core"]}
                                  for m in results},
        },
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":"), sort_keys=True))

if __name__ == "__main__":
    main()
