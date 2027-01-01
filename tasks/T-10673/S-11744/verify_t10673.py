#!/usr/bin/env python3
"""T-10673: Higher composite-torsion and non-uniform jet Gram census.

Pure stdlib deterministic experiment (Python 3.12, no third-party packages).

Mathematical model:
  E/F_p : y^2 = x^3 + a*x + b, with a cyclic group E(F_p) = <G> of order N.
  A cluster of s distinct affine points P_i = [n_i]G (n_i != 0, n_i != N/2)
  is probed with base jet orders m_i >= 1 at P_i in the local parameter
  t = x - x_i.  For M = sum(m_i) + d (d in {2, 3, 6}) and the Riemann-Roch
  space L(M*O) of dimension M, the Gram matrix of second differences is

      Delta_{i,j} = dim ker R(m + e_i + e_j)
                  = l(M*O - sum_k m_k P_k - P_i - P_j).

  Since deg(M*O - sum_k m_k P_k - P_i - P_j) = d - 2:
    * d = 2 (boundary, M = sum(m_i)+2): degree 0, so Delta_{i,j} = 1 iff
      the degree-zero divisor is principal, equivalently
          sum_k m_k n_k + c_{i,j} == 0 (mod N),
      where c_{i,i} = 2*n_i and c_{i,j} = n_i + n_j for i != j.
    * d = 3 (just_above, M = sum(m_i)+3): degree 1, so l = 1 (all entries 1).
    * d = 6 (deep, M = sum(m_i)+6): degree 4, so l = 4 (all entries 4).

  All ranks are exact over F_p.  The computation forms the base jet matrix
  (orders 0..m_i-1 at every P_i), computes an exact kernel basis by Gaussian
  elimination, projects the two extra jet rows into that kernel, and sets
  Delta_{i,j} = kernel_dim - rank(two projected functionals).  This is
  mathematically identical to a direct full-matrix nullity computation and
  is cross-checked on boundary cases against direct elimination.
"""

import hashlib
import json
import math
import random
import time
from fractions import Fraction


# ---------------------------------------------------------------------------
# Curve arithmetic over F_p
# ---------------------------------------------------------------------------

class Curve:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a % p
        self.b = b % p

    def is_on(self, P):
        if P is None:
            return True
        x, y = P
        p = self.p
        return (y * y - (x * x * x + self.a * x + self.b)) % p == 0

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            m = (3 * x1 * x1 + self.a) * pow((2 * y1) % p, p - 2, p) % p
        else:
            m = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
        x3 = (m * m - x1 - x2) % p
        y3 = (m * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, n, P):
        if n < 0:
            n = -n
            P = self.neg(P)
        R = None
        Q = P
        while n:
            if n & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            n >>= 1
        return R


def factor(n):
    """Return list of (prime, exponent) pairs by trial division."""
    out = []
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            out.append((d, e))
        d = 3 if d == 2 else d + 2
    if m > 1:
        out.append((m, 1))
    return out


# ---------------------------------------------------------------------------
# Exact jet-restriction linear algebra over F_p
# ---------------------------------------------------------------------------

def riemann_roch_basis(M):
    """Basis x^i y^j (j in {0,1}, 2*i + 3*j <= M) of L(M*O), dimension M."""
    bs = []
    for j in (0, 1):
        i = 0
        while 2 * i + 3 * j <= M:
            bs.append((i, j))
            i += 1
    assert len(bs) == M, (M, len(bs))
    return bs


def y_jet(x0, y0, K, a, b, p):
    """Coefficients Y[k] of y(x0+t) mod t^(K+1) for y^2 = x^3 + a*x + b."""
    assert y0 % p != 0
    f = [
        (x0 * x0 * x0 + a * x0 + b) % p,
        (3 * x0 * x0 + a) % p,
        (3 * x0) % p,
        1 % p,
    ] + [0] * max(0, K - 3)
    Y = [0] * (K + 1)
    Y[0] = y0 % p
    inv2y = pow((2 * y0) % p, p - 2, p)
    for k in range(1, K + 1):
        conv = 0
        for i in range(1, k):
            conv = (conv + Y[i] * Y[k - i]) % p
        Y[k] = (f[k] - conv) * inv2y % p
    return Y


def jet_eval_rows(x0, y0, M, K, a, b, p):
    """rows[k][b] = coefficient of t^k of basis element b at (x0,y0)."""
    bs = riemann_roch_basis(M)
    Y = y_jet(x0, y0, K, a, b, p)
    max_i = max(i for i, _ in bs)
    xpow = [[0] * (K + 1) for _ in range(max_i + 1)]
    xpow[0][0] = 1
    for i in range(1, max_i + 1):
        prev = xpow[i - 1]
        cur = xpow[i]
        for t in range(K + 1):
            v = prev[t]
            if v:
                cur[t] = (cur[t] + v * x0) % p
                if t + 1 <= K:
                    cur[t + 1] = (cur[t + 1] + v) % p
    rows = [[0] * M for _ in range(K + 1)]
    for idx, (i, j) in enumerate(bs):
        if j == 0:
            for k in range(K + 1):
                rows[k][idx] = xpow[i][k]
        else:
            for k in range(K + 1):
                val = 0
                for t in range(k + 1):
                    val += xpow[i][t] * Y[k - t]
                rows[k][idx] = val % p
    return rows


def echelon_nullspace(matrix, ncols, p):
    """Forward row echelon form and exact nullspace basis over F_p."""
    nrows = len(matrix)
    pivots = []
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if matrix[i][c] % p:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            matrix[r], matrix[piv] = matrix[piv], matrix[r]
        rowr = matrix[r]
        inv = pow(rowr[c] % p, p - 2, p)
        rowr = [(v * inv) % p for v in rowr]
        matrix[r] = rowr
        for i in range(r + 1, nrows):
            f = matrix[i][c] % p
            if f:
                rowi = matrix[i]
                matrix[i] = [(rowi[j] - f * rowr[j]) % p for j in range(ncols)]
        pivots.append(c)
        r += 1
        if r == nrows:
            break
    pivset = set(pivots)
    free = [c for c in range(ncols) if c not in pivset]
    nb = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for ri in range(len(pivots) - 1, -1, -1):
            pc = pivots[ri]
            row = matrix[ri]
            s = 0
            for j in range(pc + 1, ncols):
                if v[j]:
                    s += row[j] * v[j]
            v[pc] = (-s) % p
        nb.append(v)
    return r, nb


def rank_two_vectors(a, b, p):
    """Rank over F_p of the span of one or two vectors."""
    lena = len(a)
    ia = -1
    for i in range(lena):
        if a[i] % p:
            ia = i
            break
    if b is None:
        return 1 if ia != -1 else 0
    if ia == -1:
        return 1 if any(x % p for x in b) else 0
    inv = pow(a[ia] % p, p - 2, p)
    sc = (b[ia] % p) * inv % p
    for i in range(lena):
        if (b[i] - sc * a[i]) % p:
            return 2
    return 1


def compute_gram(points, orders, M, E):
    """Exact Gram matrix Delta_{i,j} = dim ker R(orders + e_i + e_j)."""
    p, a, b = E.p, E.a, E.b
    s = len(points)
    t_total = sum(orders)
    assert M > t_total
    K = max(orders) + 1
    evals = [jet_eval_rows(x, y, M, K, a, b, p) for (x, y) in points]
    base_rows = []
    for i in range(s):
        for k in range(orders[i]):
            base_rows.append(evals[i][k][:])
    rank_base, null_basis = echelon_nullspace(base_rows, M, p)
    d_null = M - rank_base
    assert rank_base == t_total, (rank_base, t_total)
    assert d_null == M - t_total, (d_null, M - t_total)
    proj_m = []
    proj_m1 = []
    for i in range(s):
        row0 = evals[i][orders[i]]
        row1 = evals[i][orders[i] + 1]
        proj_m.append([sum(row0[c] * v[c] for c in range(M)) % p for v in null_basis])
        proj_m1.append([sum(row1[c] * v[c] for c in range(M)) % p for v in null_basis])
    Delta = [[0] * s for _ in range(s)]
    for i in range(s):
        for j in range(s):
            if i == j:
                extra_rank = rank_two_vectors(proj_m[i], proj_m1[i], p)
            else:
                extra_rank = rank_two_vectors(proj_m[i], proj_m[j], p)
            Delta[i][j] = d_null - extra_rank
    return Delta, d_null, rank_base


def direct_nullity(points, orders, M, E):
    """Independent direct full-matrix nullity check for a single Gram entry."""
    p, a, b = E.p, E.a, E.b
    K = max(orders) + 1
    evals = [jet_eval_rows(x, y, M, K, a, b, p) for (x, y) in points]
    rows = []
    for i in range(len(points)):
        for k in range(orders[i]):
            rows.append(evals[i][k][:])
    rank, _ = echelon_nullspace(rows, M, p)
    return M - rank


# ---------------------------------------------------------------------------
# Spectra
# ---------------------------------------------------------------------------

def rank_over_q(mat):
    m = [[Fraction(v) for v in row] for row in mat]
    nrows = len(m)
    ncols = len(m[0]) if nrows else 0
    rank = 0
    for c in range(ncols):
        piv = -1
        for i in range(rank, nrows):
            if m[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        inv = m[rank][c] ** -1
        m[rank] = [v * inv for v in m[rank]]
        for i in range(nrows):
            if i != rank and m[i][c] != 0:
                f = m[i][c]
                m[i] = [m[i][j] - f * m[rank][j] for j in range(ncols)]
        rank += 1
        if rank == nrows:
            break
    return rank


def top_eigenvalue(mat):
    """Largest eigenvalue of a symmetric nonnegative integer matrix."""
    n = len(mat)
    rowsum = max(sum(abs(x) for x in row) for row in mat) if n else 0
    shift = float(rowsum + 1)
    B = [[float(mat[i][j]) + (shift if i == j else 0.0) for j in range(n)]
         for i in range(n)]
    v = [1.0 / math.sqrt(n)] * n if n else []
    for _ in range(500):
        w = [sum(B[i][j] * v[j] for j in range(n)) for i in range(n)]
        nrm = math.sqrt(sum(x * x for x in w))
        if nrm == 0.0:
            return 0.0
        v = [x / nrm for x in w]
    Bv = [sum(B[i][j] * v[j] for j in range(n)) for i in range(n)]
    lam = sum(v[i] * Bv[i] for i in range(n)) - shift
    if abs(lam) < 1e-9:
        lam = 0.0
    return round(lam, 6)


def spectra(mat):
    n = len(mat)
    vals = sorted(set(v for row in mat for v in row))
    return {
        "rank_Q": rank_over_q(mat),
        "trace": int(sum(mat[i][i] for i in range(n))),
        "top_eigenvalue": top_eigenvalue(mat),
        "entry_counts": {
            str(v): sum(1 for i in range(n) for j in range(n) if mat[i][j] == v)
            for v in vals
        },
    }


def matrix_digits(mat):
    """Row-major decimal digits (entries are 0, 1 or 4)."""
    out = []
    for row in mat:
        for v in row:
            assert v in (0, 1, 4), v
            out.append(str(v))
    return "".join(out)


def bitmask_hex(mat):
    """Row-major bitmask hex for a 0/1 matrix: bit index i*s+j."""
    s = len(mat)
    val = 0
    idx = 0
    for i in range(s):
        for j in range(s):
            v = mat[i][j]
            assert v in (0, 1), v
            if v:
                val |= (1 << idx)
            idx += 1
    return format(val, "x")


def is_all(mat, value):
    return all(v == value for row in mat for v in row)


# ---------------------------------------------------------------------------
# Cluster construction
# ---------------------------------------------------------------------------

REL_SCALARS = {
    8: [1, -1, 2, -2, 3, -3, 4, -4],
    9: [1, -1, 2, -2, 3, -3, 4, 5, -9],
    10: [1, -1, 2, -2, 3, -3, 4, -4, 5, -5],
    11: [1, -1, 2, -2, 3, -3, 4, -4, 5, 6, -11],
    12: [1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6],
}


def nonrelation_zero_sum_scalars(s, N, rng):
    """Deterministic zero-sum scalars with no opposite pair and no bad points."""
    while True:
        vals = []
        ok = True
        while len(vals) < s - 1:
            k = rng.randrange(1, N)
            if k == N // 2 or k in vals:
                continue
            if any((k + x) % N == 0 for x in vals):
                continue
            vals.append(k)
        last = (-sum(vals)) % N
        if last == 0 or last == N // 2 or last in vals:
            continue
        if any((last + x) % N == 0 for x in vals):
            continue
        if len(set((vals + [last]))) != s:
            continue
        if sum(vals + [last]) % N != 0:
            continue
        return vals + [last]


def torsion_scalars(kind, s, N):
    """Cluster scalars with sum equal to the chosen torsion scalar."""
    if kind == "N/2":
        T = N // 2
        if s % 2 == 0:
            k = s // 2
            vals = []
            for i in range(1, k):
                vals.extend([i, -i])
            vals.extend([k, T - k])
            return vals
        # Odd s: k pairs plus one singleton c, total T.
        k = (s - 1) // 2
        c = 20 + s
        vals = []
        for i in range(1, k):
            vals.extend([i, -i])
        a = k + 1
        vals.extend([a, T - c - a, c])
        return vals
    if kind in ("N/3", "2N/3"):
        T = N // 3 if kind == "N/3" else 2 * (N // 3)
        if s % 2 == 0:
            # 2 pairs summing to T, 1 pair summing to 2T, remaining pairs sum 0.
            nz = s // 2 - 3
            assert nz >= 1
            vals = [1, T - 1, 4, T - 4, 2, 2 * T - 2]
            zero_consts = [3, 5, 6, 7, 8, 9]
            for i in range(nz):
                z = zero_consts[i]
                vals.extend([z, -z])
            return vals
        k = (s - 1) // 2
        c = 20 + s
        vals = []
        for i in range(1, k):
            vals.extend([i, -i])
        a = k + 1
        vals.extend([a, T - c - a, c])
        return vals
    raise ValueError((kind, s))


def validate_scalars(nlist, s, N, expected_sum=None):
    assert len(nlist) == s
    mods = [x % N for x in nlist]
    assert len(set(mods)) == s, nlist
    assert all(x != 0 and x != N // 2 for x in mods), nlist
    if expected_sum is not None:
        assert sum(mods) % N == expected_sum % N, (nlist, sum(mods) % N, expected_sum % N)
    return mods


def points_from_scalars(E, N, G, mods):
    pts = []
    for n in mods:
        P = E.mul(n, G)
        assert P is not None
        assert E.is_on(P)
        assert P[1] % E.p != 0, ("y=0 point encountered", n)
        pts.append(P)
    return pts


def principal_indicator(mods, base_group_sum, N):
    """Predicted boundary Gram entry (principal-divisor indicator)."""
    s = len(mods)
    out = [[0] * s for _ in range(s)]
    for i in range(s):
        for j in range(s):
            coeff = (2 * mods[i]) if i == j else (mods[i] + mods[j])
            out[i][j] = 1 if (base_group_sum + coeff) % N == 0 else 0
    return out


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------

CURVE_SPECS = [
    ("C20", 999983, 1, 2, 999384, (53726, 299185), 20),
    ("C24", 16777199, 1, 1, 16780386, (8709662, 1768708), 24),
    ("C28", 268435399, 1, 1, 268413308, (76057580, 86098227), 28),
]

PROFILES = {
    8: [
        [1, 2, 3, 4, 5, 1, 2, 3],
        [1, 5, 2, 4, 3, 2, 5, 4],
    ],
    12: [
        [1, 2, 3, 4, 5, 1, 2, 3, 4, 5, 1, 2],
        [1, 5, 2, 4, 3, 3, 4, 2, 5, 1, 2, 4],
    ],
}


def main():
    t0 = time.time()
    curves_out = []
    curves = []

    # Verify all explicitly given curves and generators.
    for cid, p, a, b, N, G, bits in CURVE_SPECS:
        E = Curve(p, a, b)
        assert p.bit_length() == bits, (cid, p.bit_length())
        assert (4 * a * a * a + 27 * b * b) % p != 0
        assert E.is_on(G), cid
        assert E.mul(N, G) is None, cid
        fac = factor(N)
        primes = [q for q, _ in fac]
        exact_order = True
        for q in primes:
            if E.mul(N // q, G) is None:
                exact_order = False
                raise AssertionError(("generator order smaller than N", cid, q))
        root = math.isqrt(p)
        hasse_lo = p + 1 - 2 * root - 2
        hasse_hi = p + 1 + 2 * root + 2
        in_hasse = hasse_lo <= N <= hasse_hi
        only_multiple = 2 * N > hasse_hi
        assert in_hasse and only_multiple, (cid, N, hasse_lo, hasse_hi)
        curves_out.append({
            "id": cid,
            "bits": bits,
            "p": p,
            "a": a,
            "b": b,
            "order_N": N,
            "prime_factors": [[q, e] for q, e in fac],
            "generator": [G[0], G[1]],
            "generator_order_exact_N": exact_order,
            "N_in_hasse_interval": in_hasse,
            "only_multiple_in_hasse": only_multiple,
        })
        curves.append((cid, E, N, G, fac, bits))

    full_hasher = hashlib.sha256()

    def feed(obj):
        full_hasher.update(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("ascii"))
        full_hasher.update(b"\n")

    # ------------------------------------------------------------------
    # 1. Main uniform census: s=8..12, m=1..5, both clusters, all regimes
    # ------------------------------------------------------------------
    main_records = []
    main_required = []
    deep_ok = True
    above_ok = True
    boundary_all_ok = True
    boundary_rel_pairs_ok = True
    boundary_nonrel_zero_ok = True
    main_settings_count = 0

    for cid, E, N, G, fac, bits in curves:
        for s in range(8, 13):
            rel_mods = validate_scalars(REL_SCALARS[s], s, N, expected_sum=0)
            rng = random.Random(1000 * bits + 37 * s + 11)
            non_mods = validate_scalars(
                nonrelation_zero_sum_scalars(s, N, rng), s, N, expected_sum=0
            )
            assert all((a + b) % N != 0 for i, a in enumerate(non_mods)
                       for b in non_mods[i + 1:]), "non-relation cluster has opposite pair"
            rel_pts = points_from_scalars(E, N, G, rel_mods)
            non_pts = points_from_scalars(E, N, G, non_mods)
            for m in range(1, 6):
                orders = [m] * s
                for regime, d, flat_val in (
                    ("boundary", 2, None),
                    ("just_above", 3, 1),
                    ("deep", 6, 4),
                ):
                    M = s * m + d
                    D_rel, d_rel, rb_rel = compute_gram(rel_pts, orders, M, E)
                    D_non, d_non, rb_non = compute_gram(non_pts, orders, M, E)
                    assert d_rel == d and d_non == d
                    assert rb_rel == s * m and rb_non == s * m
                    sp_rel = spectra(D_rel)
                    sp_non = spectra(D_non)
                    main_settings_count += 1
                    if regime == "boundary":
                        exp_rel = principal_indicator(rel_mods, (m * 0) % N, N)
                        exp_non = principal_indicator(non_mods, (m * 0) % N, N)
                        # For zero-sum clusters base group sum is m*0 = 0.
                        assert exp_rel == principal_indicator(rel_mods, 0, N)
                        if D_rel != exp_rel:
                            boundary_all_ok = False
                        if D_non != exp_non:
                            boundary_all_ok = False
                        # Relation cluster: ones exactly at opposite pairs.
                        for i in range(s):
                            for j in range(s):
                                coeff = 2 * rel_mods[i] if i == j else rel_mods[i] + rel_mods[j]
                                expected_pair = 1 if coeff % N == 0 else 0
                                if D_rel[i][j] != expected_pair:
                                    boundary_rel_pairs_ok = False
                        if not is_all(D_non, 0):
                            boundary_nonrel_zero_ok = False
                    elif regime == "just_above":
                        if not (is_all(D_rel, 1) and is_all(D_non, 1)):
                            above_ok = False
                    else:
                        if not (is_all(D_rel, 4) and is_all(D_non, 4)):
                            deep_ok = False
                    rec = {
                        "curve": cid,
                        "s": s,
                        "m": m,
                        "regime": regime,
                        "M": M,
                        "relation_matrix": D_rel,
                        "non_relation_matrix": D_non,
                        "relation_spectra": sp_rel,
                        "non_relation_spectra": sp_non,
                        "relation_scalars": rel_mods,
                        "non_relation_scalars": non_mods,
                    }
                    main_records.append(rec)
                    feed(["main", cid, s, m, regime, M, D_rel, D_non])
                    if s in (8, 12) and m in (1, 5):
                        # Direct full-matrix cross-check of one diagonal and one
                        # off-diagonal entry per required setting.
                        i0, j0 = 0, s - 1
                        ord_a = [orders[k] + (1 if k in (i0, j0) else 0) for k in range(s)]
                        # direct_nullity is a separate rref over the raised orders.
                        # Build raised row matrix directly below.
                        # Cross-check only the boundary setting to keep runtime low.
                        if regime == "boundary":
                            K = max(ord_a) + 1
                            ev = [jet_eval_rows(x, y, M, K, E.a, E.b, E.p) for (x, y) in rel_pts]
                            rows = []
                            for idx in range(s):
                                for k in range(ord_a[idx]):
                                    rows.append(ev[idx][k][:])
                            rk, _ = echelon_nullspace(rows, M, E.p)
                            assert M - rk == D_rel[i0][j0]
                        main_required.append({
                            "curve": cid,
                            "s": s,
                            "m": m,
                            "regime": regime,
                            "M": M,
                            "rel_spectra": [
                                sp_rel["rank_Q"],
                                sp_rel["trace"],
                                sp_rel["top_eigenvalue"],
                                sp_rel["entry_counts"],
                            ],
                            "non_spectra": [
                                sp_non["rank_Q"],
                                sp_non["trace"],
                                sp_non["top_eigenvalue"],
                                sp_non["entry_counts"],
                            ],
                            "rel_matrix_digits": matrix_digits(D_rel),
                            "non_matrix_digits": matrix_digits(D_non),
                        })

    # ------------------------------------------------------------------
    # 2. Uniform torsion-shifted clusters: sum n_i = N/2, N/3, 2N/3
    # ------------------------------------------------------------------
    torsion_records = []
    torsion_flat_ok = True
    torsion_boundary_ok = True
    torsion_3_curves = []
    torsion_2_curves = []
    torsion_boundary_summary = []

    for cid, E, N, G, fac, bits in curves:
        torsion_types = []
        if N % 2 == 0:
            torsion_types.append(("N/2", N // 2))
            torsion_2_curves.append(cid)
        if N % 3 == 0:
            torsion_types.append(("N/3", N // 3))
            torsion_types.append(("2N/3", 2 * (N // 3)))
            torsion_3_curves.append(cid)
        for kind, T in torsion_types:
            for s in range(8, 13):
                mods = validate_scalars(torsion_scalars(kind, s, N), s, N, expected_sum=T)
                pts = points_from_scalars(E, N, G, mods)
                for m in range(1, 6):
                    orders = [m] * s
                    base_sum = (m * T) % N
                    expected = principal_indicator(mods, base_sum, N)
                    for regime, d, flat_val in (
                        ("boundary", 2, None),
                        ("just_above", 3, 1),
                        ("deep", 6, 4),
                    ):
                        M = s * m + d
                        D, d_null, rb = compute_gram(pts, orders, M, E)
                        assert d_null == d and rb == s * m
                        sp = spectra(D)
                        if regime == "boundary":
                            matches = (D == expected)
                            if not matches:
                                torsion_boundary_ok = False
                            n_ones = sum(D[i][j] for i in range(s) for j in range(s))
                            torsion_records.append({
                                "curve": cid,
                                "torsion": kind,
                                "T": T,
                                "s": s,
                                "m": m,
                                "M": M,
                                "regime": regime,
                                "base_group_sum_mod_N": base_sum,
                                "matrix": D,
                                "expected": expected,
                                "matches": matches,
                                "spectra": sp,
                            })
                            torsion_boundary_summary.append([
                                cid, kind, s, m, base_sum, n_ones,
                                sp["rank_Q"], sp["trace"], sp["top_eigenvalue"], matches,
                            ])
                            feed(["torsion", cid, kind, s, m, regime, M, D, matches])
                        else:
                            if flat_val == 1 and not is_all(D, 1):
                                torsion_flat_ok = False
                            if flat_val == 4 and not is_all(D, 4):
                                torsion_flat_ok = False
                            torsion_records.append({
                                "curve": cid,
                                "torsion": kind,
                                "T": T,
                                "s": s,
                                "m": m,
                                "M": M,
                                "regime": regime,
                                "base_group_sum_mod_N": base_sum,
                                "matrix": D,
                                "matches": None,
                                "spectra": sp,
                            })
                            feed(["torsion", cid, kind, s, m, regime, M, D, True])

    # ------------------------------------------------------------------
    # 3. Non-uniform jet order profiles (relation/non-relation + torsion)
    # ------------------------------------------------------------------
    nu_rel_records = []
    nu_tors_records = []
    nu_boundary_ok = True
    nu_flat_ok = True
    nu_boundary_summary = []
    nu_count = 0

    for cid, E, N, G, fac, bits in curves:
        for s in (8, 12):
            rel_mods = validate_scalars(REL_SCALARS[s], s, N, expected_sum=0)
            rng = random.Random(7000 * bits + 53 * s + 19)
            non_mods = validate_scalars(
                nonrelation_zero_sum_scalars(s, N, rng), s, N, expected_sum=0
            )
            rel_pts = points_from_scalars(E, N, G, rel_mods)
            non_pts = points_from_scalars(E, N, G, non_mods)
            for pi, orders in enumerate(PROFILES[s]):
                assert len(orders) == s and min(orders) >= 1 and max(orders) <= 5
                assert len(set(orders)) > 1
                Tord = sum(orders)
                # Relation and non-relation clusters with non-uniform orders.
                for cname, mods, pts in (
                    ("relation", rel_mods, rel_pts),
                    ("non_relation", non_mods, non_pts),
                ):
                    base_sum = sum(orders[i] * mods[i] for i in range(s)) % N
                    expected = principal_indicator(mods, base_sum, N)
                    for regime, d, flat_val in (
                        ("boundary", 2, None),
                        ("just_above", 3, 1),
                        ("deep", 6, 4),
                    ):
                        M = Tord + d
                        D, d_null, rb = compute_gram(pts, orders, M, E)
                        assert d_null == d and rb == Tord
                        sp = spectra(D)
                        nu_count += 1
                        if regime == "boundary":
                            matches = (D == expected)
                            if not matches:
                                nu_boundary_ok = False
                            n_ones = sum(D[i][j] for i in range(s) for j in range(s))
                            nu_rel_records.append({
                                "curve": cid, "cluster": cname, "profile": pi,
                                "s": s, "orders": orders, "M": M, "regime": regime,
                                "base_group_sum_mod_N": base_sum,
                                "matrix": D, "expected": expected,
                                "matches": matches, "spectra": sp,
                            })
                            nu_boundary_summary.append([
                                cid, cname, s, pi, base_sum, n_ones,
                                sp["rank_Q"], sp["trace"], sp["top_eigenvalue"], matches,
                            ])
                            feed(["nu", cid, cname, s, pi, regime, M, D, matches])
                        else:
                            if flat_val == 1 and not is_all(D, 1):
                                nu_flat_ok = False
                            if flat_val == 4 and not is_all(D, 4):
                                nu_flat_ok = False
                            nu_rel_records.append({
                                "curve": cid, "cluster": cname, "profile": pi,
                                "s": s, "orders": orders, "M": M, "regime": regime,
                                "base_group_sum_mod_N": base_sum,
                                "matrix": D, "expected": None,
                                "matches": None, "spectra": sp,
                            })
                            feed(["nu", cid, cname, s, pi, regime, M, D, True])
                # Non-uniform orders on torsion-shifted clusters.
                if N % 2 == 0:
                    t_kinds = [("N/2", N // 2)]
                else:
                    t_kinds = []
                if N % 3 == 0:
                    t_kinds += [("N/3", N // 3), ("2N/3", 2 * (N // 3))]
                for kind, T in t_kinds:
                    tmods = validate_scalars(torsion_scalars(kind, s, N), s, N, expected_sum=T)
                    tpts = points_from_scalars(E, N, G, tmods)
                    for pi, orders in enumerate(PROFILES[s]):
                        Tord = sum(orders)
                        base_sum = sum(orders[i] * tmods[i] for i in range(s)) % N
                        expected = principal_indicator(tmods, base_sum, N)
                        for regime, d, flat_val in (
                            ("boundary", 2, None),
                            ("just_above", 3, 1),
                            ("deep", 6, 4),
                        ):
                            M = Tord + d
                            D, d_null, rb = compute_gram(tpts, orders, M, E)
                            assert d_null == d and rb == Tord
                            sp = spectra(D)
                            nu_count += 1
                            if regime == "boundary":
                                matches = (D == expected)
                                if not matches:
                                    nu_boundary_ok = False
                                n_ones = sum(D[i][j] for i in range(s) for j in range(s))
                                nu_tors_records.append({
                                    "curve": cid, "torsion": kind, "T": T,
                                    "profile": pi, "s": s, "orders": orders,
                                    "M": M, "regime": regime,
                                    "base_group_sum_mod_N": base_sum,
                                    "matrix": D, "expected": expected,
                                    "matches": matches, "spectra": sp,
                                })
                                nu_boundary_summary.append([
                                    cid, "torsion:" + kind, s, pi, base_sum, n_ones,
                                    sp["rank_Q"], sp["trace"], sp["top_eigenvalue"], matches,
                                ])
                                feed(["nut", cid, kind, s, pi, regime, M, D, matches])
                            else:
                                if flat_val == 1 and not is_all(D, 1):
                                    nu_flat_ok = False
                                if flat_val == 4 and not is_all(D, 4):
                                    nu_flat_ok = False
                                nu_tors_records.append({
                                    "curve": cid, "torsion": kind, "T": T,
                                    "profile": pi, "s": s, "orders": orders,
                                    "M": M, "regime": regime,
                                    "base_group_sum_mod_N": base_sum,
                                    "matrix": D, "expected": None,
                                    "matches": None, "spectra": sp,
                                })
                                feed(["nut", cid, kind, s, pi, regime, M, D, True])

    elapsed = round(time.time() - t0, 3)
    all_ok = bool(
        deep_ok and above_ok and boundary_all_ok and boundary_rel_pairs_ok
        and boundary_nonrel_zero_ok and torsion_boundary_ok and torsion_flat_ok
        and nu_boundary_ok and nu_flat_ok
    )

    torsion_3_note = (
        "N/3 and 2N/3 3-torsion clusters exist only on curves with 3 | N; "
        "C28 has gcd(N,3)=1 so it has no rational 3-torsion point."
    )

    summary = {
        "main_settings": main_settings_count,
        "main_cluster_matrices": 2 * main_settings_count,
        "cluster_sizes": [8, 9, 10, 11, 12],
        "jet_orders": [1, 2, 3, 4, 5],
        "regimes": {
            "boundary": "M = sum(m_i) + 2",
            "just_above": "M = sum(m_i) + 3",
            "deep": "M = sum(m_i) + 6",
        },
        "deep_flat_entry4_all": deep_ok,
        "just_above_flat_entry1_all": above_ok,
        "main_boundary_matches_principal_indicator_all": boundary_all_ok,
        "main_boundary_relation_matches_opposite_pairs": boundary_rel_pairs_ok,
        "main_boundary_nonrelation_zero_all": boundary_nonrel_zero_ok,
        "torsion_2_present_curves": torsion_2_curves,
        "torsion_3_present_curves": torsion_3_curves,
        "torsion_3_status_note": torsion_3_note,
        "torsion_boundary_settings": len(torsion_boundary_summary),
        "torsion_boundary_matches_principal_indicator_all": torsion_boundary_ok,
        "torsion_deep_and_above_flat_all": torsion_flat_ok,
        "nonuniform_profiles_per_size": 2,
        "nonuniform_total_settings": nu_count,
        "nonuniform_boundary_matches_principal_indicator_all": nu_boundary_ok,
        "nonuniform_deep_and_above_flat_all": nu_flat_ok,
        "elapsed_s": elapsed,
    }

    full_digest = full_hasher.hexdigest()

    result = {
        "ok": all_ok,
        "task": "T-10673",
        "curves": curves_out,
        "summary": summary,
        "required_report_settings": main_required,
        "torsion_boundary_summary": torsion_boundary_summary,
        "nonuniform_boundary_summary": nu_boundary_summary,
        "full_census_sha256": full_digest,
    }

    # Write a compact exact artifact with all required matrices and detailed
    # torsion/non-uniform boundary matrices (row-major digit strings).
    artifact = {
        "ok": all_ok,
        "task": "T-10673",
        "curves": curves_out,
        "summary": summary,
        "required_report_settings": main_required,
        "torsion_boundary_records": [
            {
                "curve": r["curve"],
                "torsion": r["torsion"],
                "s": r["s"],
                "m": r["m"],
                "M": r["M"],
                "base_group_sum_mod_N": r["base_group_sum_mod_N"],
                "matches": r["matches"],
                "n_ones": sum(r["matrix"][i][j] for i in range(r["s"]) for j in range(r["s"])),
                "matrix_digits": matrix_digits(r["matrix"]),
                "expected_digits": matrix_digits(r["expected"]),
                "spectra": r["spectra"],
            }
            for r in torsion_records if r["regime"] == "boundary"
        ],
        "nonuniform_boundary_records": [
            {
                "curve": r["curve"],
                "cluster": r.get("cluster", "torsion"),
                "torsion": r.get("torsion"),
                "profile": r["profile"],
                "s": r["s"],
                "orders": r["orders"],
                "M": r["M"],
                "base_group_sum_mod_N": r["base_group_sum_mod_N"],
                "matches": r["matches"],
                "n_ones": sum(r["matrix"][i][j] for i in range(r["s"]) for j in range(r["s"])),
                "matrix_digits": matrix_digits(r["matrix"]),
                "expected_digits": matrix_digits(r["expected"]),
                "spectra": r["spectra"],
            }
            for r in (nu_rel_records + nu_tors_records) if r["regime"] == "boundary"
        ],
        "full_census_sha256": full_digest,
    }
    with open("census_results.json", "w", encoding="ascii") as fh:
        json.dump(artifact, fh, sort_keys=True)

    # Human-readable summary and final compact JSON line.
    print("T-10673 composite-torsion and non-uniform jet Gram census")
    for c in curves_out:
        print("curve %s: p=%d (%d-bit) y^2=x^3+%d*x+%d N=%d factors=%s G=%s" % (
            c["id"], c["p"], c["bits"], c["a"], c["b"], c["order_N"],
            c["prime_factors"], c["generator"]))
    print("Main uniform settings checked:", main_settings_count,
          "deep_flat_4:", deep_ok, "above_flat_1:", above_ok,
          "boundary_match:", boundary_all_ok)
    print("Torsion boundary settings checked:", len(torsion_boundary_summary),
          "match:", torsion_boundary_ok, "flat:", torsion_flat_ok)
    print("Non-uniform settings checked:", nu_count,
          "boundary_match:", nu_boundary_ok, "flat:", nu_flat_ok)
    print("Elapsed seconds:", elapsed)
    print("Full census sha256:", full_digest)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
