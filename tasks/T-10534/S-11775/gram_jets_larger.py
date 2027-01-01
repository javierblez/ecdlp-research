#!/usr/bin/env python3
"""T-10534: Higher-order jet flatness barrier on larger synthetic curves.

Deterministic pure-stdlib experiment (Python 3, no third-party imports).

For E/F_p : y^2 = x^3 + a*x + b, the Riemann-Roch space L(M*O) has dimension M
(basis x^i y^j, j in {0,1}, 2i+3j <= M).  At affine points Q_k with y_k != 0,
the local parameter t = x - x_k gives exact jet evaluation rows (coefficients
of t^0,...,t^(m_k-1)) for the jet-restriction map R(m_1,...,m_s).

The Gram matrix of second differences is
    Delta_{i,j} = dim ker R(m + e_i + e_j),   0 <= i,j < s.
By Riemann-Roch, with d = M - (s*m + 2):
  * d < 0  : Delta_{i,j} = 0 for every pair (negative-degree divisor);
  * d = 0  : Delta_{i,j} = 1 iff sum_k (m + e_i + e_j)_k Q_k = O,
             and 0 otherwise (principal-divisor boundary);
  * d > 0  : Delta_{i,j} = d for every pair (flatness barrier).
This script computes Delta directly from exact F_p rank via a nullspace-
projection shortcut, and cross-checks a deterministic sample against full
Gaussian elimination and against the exact group-law boundary predicate.

Three non-prime-order synthetic curves at 20/24/30 bits are used, clusters of
sizes s = 8,9,10, jet orders m = 1,2,3, and regimes M = s*m+2 (boundary),
s*m+3 (just above), s*m+6 (deep).  Relation clusters use Q_i=[n_i]P with
sum n_i = 0 (mod r); an extra shifted relation cluster with sum n_i = 1 (mod r)
tests the m-dependent rule Delta_{i,j}=[m*tau+n_i+n_j=0 mod r].  Non-relation
clusters are deterministic pseudo-random point sets.
"""

import json
from fractions import Fraction
from math import isqrt


# ----------------------------------------------------------------------------
# Basic arithmetic and elliptic-curve group law
# ----------------------------------------------------------------------------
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


def tonelli(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * b * b % p
        r = r * b % p
    return r


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0 or y1 % p == 0:
            return None
        m = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p, a):
    """Scalar multiplication for non-negative integer n."""
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        n >>= 1
    return R


def ec_mul_mod(n, P, p, a, order):
    return ec_mul(n % order, P, p, a)


def factorint_trial(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def point_order(P, p, a, N, fac):
    o = N
    for q in fac:
        while o % q == 0 and ec_mul(o // q, P, p, a) is None:
            o //= q
    return o


def count_points_legendre(p, a, b):
    n = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            n += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            n += 2
    return n


def cornacchia_3(p):
    """For prime p = 1 mod 3, return (u,v) with p = u^2 + 3*v^2."""
    r = tonelli(p - 3, p)
    r0, r1 = p, r
    while r1 * r1 > p:
        r0, r1 = r1, r0 % r1
    u = r1
    v2 = (p - u * u) // 3
    v = isqrt(v2)
    assert v * v == v2 and u * u + 3 * v * v == p
    return u, v


# ----------------------------------------------------------------------------
# Deterministic point selection and clusters
# ----------------------------------------------------------------------------
def curve_points(p, a, b, count, seed):
    """Deterministic pseudo-random affine points with y != 0."""
    pts = []
    seen = set()
    k = 0
    while len(pts) < count:
        x = (seed * 2654435761 + k * 104729 + 12345) % p
        k += 1
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0 or pow(rhs, (p - 1) // 2, p) != 1:
            continue
        y = tonelli(rhs, p)
        if y in (0, None):
            continue
        if (seed + k) & 1:
            y = p - y
        pt = (x, y % p)
        if pt in seen:
            continue
        seen.add(pt)
        pts.append(pt)
    return pts


def scalar_lists(s):
    """Distinct small scalars: zero-sum (tau=0) and shifted (tau=1) lists."""
    zero = {
        8: [1, -1, 2, -2, 3, -3, 4, -4],
        9: [1, 2, -3, 4, -4, 5, -5, 6, -6],
        10: [1, -1, 2, -2, 3, -3, 4, -4, 5, -5],
    }[s]
    shifted = {
        8: [1, -2, 2, -4, 3, -6, 8, -1],
        9: [1, -2, 2, -4, 3, -6, 7, -5, 5],
        10: [1, -2, 2, -4, 3, -6, 8, -1, 9, -9],
    }[s]
    assert sum(zero) == 0 and len(set(zero)) == s
    assert sum(shifted) == 1 and len(set(shifted)) == s
    return zero, shifted


# ----------------------------------------------------------------------------
# Jet evaluation and exact F_p linear algebra
# ----------------------------------------------------------------------------
def basis_L(M):
    """Ordered basis x^i y^j of L(M*O); dimension M for M >= 1."""
    bs = []
    for j in (0, 1):
        i = 0
        while 2 * i + 3 * j <= M:
            bs.append((i, j))
            i += 1
    assert len(bs) == M, (M, len(bs))
    return bs


def jet_series_y(x0, y0, p, a, b, K):
    """Y(t)=y(x0+t) mod t^(K+1), where y^2=x^3+a*x+b."""
    f = [0] * (K + 1)
    f[0] = (x0 * x0 * x0 + a * x0 + b) % p
    if K >= 1:
        f[1] = (3 * x0 * x0 + a) % p
    if K >= 2:
        f[2] = (3 * x0) % p
    if K >= 3:
        f[3] = 1
    Y = [0] * (K + 1)
    Y[0] = y0 % p
    inv2y = pow(2 * y0 % p, p - 2, p)
    for k in range(1, K + 1):
        s = 0
        for i in range(1, k):
            s = (s + Y[i] * Y[k - i]) % p
        Y[k] = (f[k] - s) * inv2y % p
    return Y


def x_power_series(x0, i, K, p):
    out = [0] * (K + 1)
    out[0] = 1
    for _ in range(i):
        nxt = [0] * (K + 1)
        for k in range(K + 1):
            v = out[k]
            if v:
                nxt[k] = (nxt[k] + v * x0) % p
                if k + 1 <= K:
                    nxt[k + 1] = (nxt[k + 1] + v) % p
        out = nxt
    return out


def point_jet_rows(pt, p, a, b, bs, K):
    """Coefficient matrix rows[k][col] for k=0..K of all basis functions."""
    x0, y0 = pt
    Y = jet_series_y(x0, y0, p, a, b, K)
    rows = [[0] * len(bs) for _ in range(K + 1)]
    for col, (i, j) in enumerate(bs):
        xs = x_power_series(x0, i, K, p)
        if j == 0:
            ser = xs
        else:
            ser = [0] * (K + 1)
            for u in range(K + 1):
                vu = xs[u]
                if vu:
                    for v in range(K + 1 - u):
                        ser[u + v] = (ser[u + v] + vu * Y[v]) % p
        for k in range(K + 1):
            rows[k][col] = ser[k]
    return rows


def rref_mod(rows, ncols, p):
    mat = [r[:] for r in rows]
    pivots = []
    r = 0
    nrows = len(mat)
    for c in range(ncols):
        piv = -1
        for rr in range(r, nrows):
            if mat[rr][c] % p != 0:
                piv = rr
                break
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c] % p, p - 2, p)
        row_r = mat[r]
        for j in range(c, ncols):
            row_r[j] = row_r[j] * inv % p
        for rr in range(nrows):
            if rr != r:
                f = mat[rr][c] % p
                if f:
                    row_q = mat[rr]
                    for j in range(c, ncols):
                        row_q[j] = (row_q[j] - f * row_r[j]) % p
        pivots.append(c)
        r += 1
        if r == nrows:
            break
    return mat, pivots


def reduce_into_free(vec, rref_rows, pivots, ncols, p):
    v = [x % p for x in vec]
    for k, c in enumerate(pivots):
        f = v[c]
        if f:
            row = rref_rows[k]
            for j in range(c, ncols):
                v[j] = (v[j] - f * row[j]) % p
    pivset = set(pivots)
    return [v[c] for c in range(ncols) if c not in pivset]


def rank_small(vectors, p):
    if not vectors:
        return 0
    mat = [v[:] for v in vectors]
    nrows = len(mat)
    ncols = len(mat[0])
    rank = 0
    for c in range(ncols):
        piv = -1
        for rr in range(rank, nrows):
            if mat[rr][c] % p != 0:
                piv = rr
                break
        if piv == -1:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv = pow(mat[rank][c] % p, p - 2, p)
        for j in range(c, ncols):
            mat[rank][j] = mat[rank][j] * inv % p
        for rr in range(rank + 1, nrows):
            f = mat[rr][c] % p
            if f:
                for j in range(c, ncols):
                    mat[rr][j] = (mat[rr][j] - f * mat[rank][j]) % p
        rank += 1
        if rank == nrows:
            break
    return rank


def gram_matrix(points, base, M, p, a, b):
    """Delta_{i,j}=dim ker R(base + e_i + e_j) for all i,j via exact rank."""
    s = len(points)
    max_order = base + 2
    K = max_order - 1
    bs = basis_L(M)
    all_rows = [point_jet_rows(pt, p, a, b, bs, K) for pt in points]
    base_rows = []
    for q in range(s):
        for k in range(base):
            base_rows.append(all_rows[q][k])
    rref_rows, pivots = rref_mod(base_rows, M, p)
    r0 = len(pivots)
    free_dim = M - r0
    free_reps = []
    for q in range(s):
        v_m = reduce_into_free(all_rows[q][base], rref_rows, pivots, M, p)
        v_m1 = reduce_into_free(all_rows[q][base + 1], rref_rows, pivots, M, p)
        free_reps.append((v_m, v_m1))
    delta = [[0] * s for _ in range(s)]
    for i in range(s):
        vi = free_reps[i][0]
        for j in range(s):
            if i == j:
                vecs = [vi, free_reps[i][1]]
            else:
                vecs = [vi, free_reps[j][0]]
            rk_extra = rank_small([v for v in vecs if any(v)], p)
            delta[i][j] = free_dim - rk_extra
    return delta


def full_kernel_dim(points, orders, M, p, a, b):
    """Direct full RREF cross-check of dim ker R(orders)."""
    K = max(orders) - 1
    bs = basis_L(M)
    rows = []
    for pt, ordq in zip(points, orders):
        jets = point_jet_rows(pt, p, a, b, bs, K)
        for k in range(ordq):
            rows.append(jets[k])
    _, piv = rref_mod(rows, M, p)
    return M - len(piv)


def full_gram_direct(points, base, M, p, a, b):
    s = len(points)
    out = [[0] * s for _ in range(s)]
    for i in range(s):
        for j in range(s):
            orders = [base] * s
            orders[i] += 1
            orders[j] += 1
            out[i][j] = full_kernel_dim(points, orders, M, p, a, b)
    return out


# ----------------------------------------------------------------------------
# Spectra over Q
# ----------------------------------------------------------------------------
def rank_rational(mat):
    m = [[Fraction(v) for v in row] for row in mat]
    nrows = len(m)
    ncols = len(m[0]) if nrows else 0
    rank = 0
    for c in range(ncols):
        piv = -1
        for r in range(rank, nrows):
            if m[r][c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        inv = 1 / m[rank][c]
        m[rank] = [v * inv for v in m[rank]]
        for r in range(nrows):
            if r != rank and m[r][c] != 0:
                f = m[r][c]
                m[r] = [m[r][k] - f * m[rank][k] for k in range(ncols)]
        rank += 1
        if rank == nrows:
            break
    return rank


def top_eigenvalue_nonneg_symmetric(mat):
    """Perron root = spectral radius, via power iteration on A^2."""
    n = len(mat)
    if all(mat[i][j] == 0 for i in range(n) for j in range(n)):
        return 0.0
    A2 = [[sum(mat[i][k] * mat[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    v = [1.0 + 0.01 * i for i in range(n)]
    lam = 0.0
    for _ in range(200):
        w = [sum(A2[i][j] * v[j] for j in range(n)) for i in range(n)]
        nrm = max(abs(x) for x in w)
        if nrm == 0.0:
            return 0.0
        v = [x / nrm for x in w]
        nw = sum(v[i] * sum(A2[i][j] * v[j] for j in range(n)) for i in range(n))
        nn = sum(x * x for x in v)
        lam = nw / nn
    return lam ** 0.5 if lam > 0 else 0.0


def spectra(mat):
    n = len(mat)
    vals = sorted({mat[i][j] for i in range(n) for j in range(n)})
    flat = len(vals) == 1
    entry = vals[0] if flat else None
    rk = 1 if (flat and entry != 0) else (0 if flat else rank_rational(mat))
    trace = sum(mat[i][i] for i in range(n))
    top = float(entry * n) if flat else round(top_eigenvalue_nonneg_symmetric(mat), 6)
    return {
        "rank_Q": rk,
        "trace": trace,
        "top_eigenvalue": round(top, 6),
        "uniform": entry if flat else None,
        "min": vals[0],
        "max": vals[-1],
    }


def mat_to_string(mat):
    return "/".join("".join(str(x) for x in row) for row in mat)


# ----------------------------------------------------------------------------
# Group-law boundary predicate and main experiment
# ----------------------------------------------------------------------------
def boundary_group_zero(points, base, i, j, p, a):
    s = len(points)
    orders = [base] * s
    orders[i] += 1
    orders[j] += 1
    acc = None
    for pt, w in zip(points, orders):
        if w:
            acc = ec_add(acc, ec_mul(w, pt, p, a), p, a)
    return acc is None


def verify_curve_order_support(spec, log_lines):
    p, a, b, N_expected, P, bits, kind = spec["p"], spec["a"], spec["b"], spec["N"], spec["P"], spec["bits"], spec["kind"]
    assert is_prime(p)
    discs = (4 * a * a * a + 27 * b * b) % p
    assert discs != 0
    if kind == "non_cm":
        N = count_points_legendre(p, a, b)
        assert N == N_expected, (N, N_expected)
        log_lines.append("curve %d-bit non-CM: p=%d a=%d b=%d exact Legendre count N=%d" % (bits, p, a, b, N))
    else:
        u, v = cornacchia_3(p)
        traces = sorted({t for t in (2 * u, u + 3 * v, u - 3 * v) for t in (t, -t)})
        N = N_expected
        t = p + 1 - N
        assert t in traces, (t, traces)
        # Verify N annihilates several deterministic points.
        for pt in curve_points(p, a, b, 3, bits + 77):
            assert ec_mul(N, pt, p, a) is None
        log_lines.append(
            "curve %d-bit CM j=0: p=%d a=%d b=%d trace=%d N=%d (Cornacchia %d^2+3*%d^2=p)"
            % (bits, p, a, b, t, N, u, v)
        )
    fac = factorint_trial(N)
    r = point_order(P, p, a, N, fac)
    assert r > 1 and N % r == 0
    log_lines.append("  curve order N=%d factors=%s, generator P=%s order r=%d" % (N, fac, P, r))
    return N, fac, r


def main():
    curves = [
        {"bits": 20, "kind": "non_cm", "p": 1000003, "a": 1, "b": 2, "N": 999328,
         "P": (5, 342322), "seed": 20270101},
        {"bits": 24, "kind": "cm_j0", "p": 13862623, "a": 0, "b": 1, "N": 13866804,
         "P": (5, 4475138), "seed": 20270102},
        {"bits": 30, "kind": "cm_j0", "p": 1055312413, "a": 0, "b": 1, "N": 1055375724,
         "P": (6, 379991808), "seed": 20270103},
    ]
    log = []
    result = {"ok": True, "method": "exact_Fp_jet_rank_nullspace_projection", "curves": [], "settings": [], "checks": {}}

    total_boundary_entries = 0
    boundary_mismatch_shortcut_vs_group = 0
    boundary_mismatch_shortcut_vs_direct = 0
    boundary_mismatch_shifted_rule = 0
    nonboundary_mismatch = 0
    total_entries = 0
    direct_crosscheck_entries = 0

    for ci, spec in enumerate(curves):
        p, a, b = spec["p"], spec["a"], spec["b"]
        N, fac, r = verify_curve_order_support(spec, log)
        P = spec["P"]
        curve_rec = {
            "bits": spec["bits"], "kind": spec["kind"], "p": p, "a": a, "b": b,
            "N": N, "N_prime": is_prime(N), "r": r, "P": list(P), "factors": {str(k): v for k, v in fac.items()},
        }
        result["curves"].append(curve_rec)

        for s in (8, 9, 10):
            zero_scalars, shifted_scalars = scalar_lists(s)
            rel_pts = [ec_mul_mod(n, P, p, a, r) for n in zero_scalars]
            shifted_pts = [ec_mul_mod(n, P, p, a, r) for n in shifted_scalars]
            assert len(set(rel_pts)) == s and len(set(shifted_pts)) == s
            non_pts = curve_points(p, a, b, s, spec["seed"] + 17 * s + ci)
            assert len(set(non_pts)) == s

            for m in (1, 2, 3):
                for regime, M in (("boundary", s * m + 2), ("just_above", s * m + 3), ("deep", s * m + 6)):
                    setting = {"c": spec["bits"], "s": s, "m": m, "reg": regime[0], "M": M}
                    mats = {}
                    pts_by_label = {"relation": rel_pts, "non_relation": non_pts, "shifted_relation": shifted_pts}
                    for label, short_label in (("relation", "rel"), ("non_relation", "non"), ("shifted_relation", "shift")):
                        pts = pts_by_label[label]
                        delta = gram_matrix(pts, m, M, p, a, b)
                        mats[label] = delta
                        sp = spectra(delta)
                        setting[short_label] = [sp["rank_Q"], sp["trace"], sp["top_eigenvalue"]]
                        if regime == "boundary" and label != "shifted_relation":
                            setting[short_label + "_mat"] = mat_to_string(delta)

                        # Global per-entry checks.
                        d_expected = M - (s * m + 2)
                        if d_expected != 0:
                            for i in range(s):
                                for j in range(s):
                                    total_entries += 1
                                    if delta[i][j] != d_expected:
                                        nonboundary_mismatch += 1
                        else:
                            for i in range(s):
                                for j in range(s):
                                    total_entries += 1
                                    total_boundary_entries += 1
                                    actual = delta[i][j]
                                    pred_group = 1 if boundary_group_zero(pts, m, i, j, p, a) else 0
                                    if actual != pred_group:
                                        boundary_mismatch_shortcut_vs_group += 1
                            if label == "shifted_relation":
                                tau = 1 % r
                                for i in range(s):
                                    for j in range(s):
                                        pred_rule = 1 if (m * tau + shifted_scalars[i] + shifted_scalars[j]) % r == 0 else 0
                                        if delta[i][j] != pred_rule:
                                            boundary_mismatch_shifted_rule += 1
                    # Deterministic direct full-elimination cross-check:
                    # boundary for relation+non_relation, deep for relation, s=8.
                    if s == 8 and regime in ("boundary", "deep"):
                        check_labels = ("relation", "non_relation") if regime == "boundary" else ("relation",)
                        for label in check_labels:
                            direct_mat = full_gram_direct(pts_by_label[label], m, M, p, a, b)
                            for i in range(s):
                                for j in range(s):
                                    direct_crosscheck_entries += 1
                                    if direct_mat[i][j] != mats[label][i][j]:
                                        boundary_mismatch_shortcut_vs_direct += 1
                    result["settings"].append(setting)
            log.append("  completed s=%d for %d-bit curve" % (s, spec["bits"]))

    result["checks"] = {
        "total_gram_entries": total_entries,
        "boundary_entries": total_boundary_entries,
        "boundary_mismatch_vs_group_law": boundary_mismatch_shortcut_vs_group,
        "boundary_mismatch_vs_shifted_rule": boundary_mismatch_shifted_rule,
        "nonboundary_mismatch": nonboundary_mismatch,
        "direct_crosscheck_entries": direct_crosscheck_entries,
        "direct_crosscheck_mismatch": boundary_mismatch_shortcut_vs_direct,
        "all_checks_pass": all(x == 0 for x in (
            boundary_mismatch_shortcut_vs_group, boundary_mismatch_shifted_rule,
            nonboundary_mismatch, boundary_mismatch_shortcut_vs_direct)),
    }

    # Compact human-readable summary.
    log.append("total settings=%d total Gram entries=%d" % (len(result["settings"]), total_entries))
    boundary_leaks = 0
    boundary_total = 0
    for st in result["settings"]:
        if st["reg"] == "b":
            boundary_total += 1
            rel_sp = st["rel"]
            non_sp = st["non"]
            sh_sp = st["shift"]
            if rel_sp[1] != 0 or rel_sp[2] != 0 or rel_sp[0] != 0:
                boundary_leaks += 1
            log.append(
                "boundary bits=%d s=%d m=%d: relation(rank=%d,tr=%d,top=%.1f) non_relation(rank=%d,tr=%d,top=%.1f) shifted(rank=%d,tr=%d,top=%.1f)"
                % (st["c"], st["s"], st["m"],
                   rel_sp[0], rel_sp[1], rel_sp[2],
                   non_sp[0], non_sp[1], non_sp[2],
                   sh_sp[0], sh_sp[1], sh_sp[2])
            )
    flat_tuples = set()
    for st in result["settings"]:
        if st["reg"] != "b":
            regime_name = "just_above" if st["reg"] == "j" else "deep"
            for short_label in ("rel", "non", "shift"):
                sp = st[short_label]
                flat_tuples.add((regime_name, sp[0], sp[1], sp[2]))
    log.append("boundary settings with relation leakage=%d/%d; non-boundary flat spectra tuples=%s"
               % (boundary_leaks, boundary_total, sorted(flat_tuples)))
    log.append("checks: %s" % json.dumps(result["checks"], sort_keys=True))

    for line in log:
        print(line)
    # Final line is compact JSON (< 30 KB, boundary matrices only encoded as digits).
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    assert result["checks"]["all_checks_pass"]
    assert result["ok"] is True


if __name__ == "__main__":
    main()
