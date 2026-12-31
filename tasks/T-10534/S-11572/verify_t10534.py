#!/usr/bin/env python3
"""T-10534: Higher-order jet flatness barrier on larger non-prime-order curves.

Pure-stdlib deterministic experiment (Python 3.12 stdlib only, expected <90s).

Extends the Gram-of-second-differences probe of T-10526 to:
  * three synthetic curves over prime fields with 20, 24 and 28 bit p,
  * explicitly non-prime-order groups (composite N with a generator G),
  * cluster sizes s in {8, 9, 10},
  * base jet orders m in {1, 2, 3},
  * three regimes: principal-divisor boundary M = s*m+2,
    just-above boundary M = s*m+3, and deep/generic M = s*m+6.

For points Q_1..Q_s and base jet order m, the jet restriction map
R(orders) sends f in L(M*O) to the Taylor coefficients of f(Q_i(t)) of
orders 0..orders[i]-1 in the local parameter t = x - x_i.  The Gram entry
is Delta_{i,j} = dim ker R(m + e_i + e_j).  All ranks are exact over F_p.

We compute Delta by exact base nullspace projection: the base matrix
(rows k=0..m-1 at every Q_i) has nullspace dimension d = M - rank(base).
The extra rows (k=m at i and j, or k=m and k=m+1 when i=j) project to
functionals on that d-dimensional nullspace; Delta_{i,j} = d - rank(extra).
This is mathematically identical to a direct full-matrix rank computation
but avoids repeated Gaussian elimination.

The script compares a relation cluster Q_i = [n_i]G (sum n_i = 0 mod N)
with a deterministic non-relation cluster, reports exact rank_Q, trace,
top eigenvalue and entry histograms for every setting, and prints a final
line ECDLP_RESULT_JSON: {... "ok": true}.
"""

import json
import math
import random
import time
from fractions import Fraction

# ----------------------------------------------------------------------------
# Basic number theory / elliptic curve arithmetic over F_p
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


def factor(n):
    fac = []
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d = 3 if d == 2 else d + 2
    if m > 1:
        fac.append(m)
    return fac


class Curve:
    def __init__(self, p, a, b):
        self.p, self.a, self.b = p, a, b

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
            m = (3 * x1 * x1 + self.a) * pow(2 * y1 % p, p - 2, p) % p
        else:
            m = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
        x3 = (m * m - x1 - x2) % p
        y3 = (m * (x1 - x3) - y1) % p
        return (x3, y3)

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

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

    def is_on(self, P):
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0

    def random_point(self, rng):
        p = self.p
        while True:
            x = rng.randrange(p)
            rhs = (x * x * x + self.a * x + self.b) % p
            if rhs == 0:
                return (x, 0)
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p)  # all chosen p are 3 mod 4
                if (y * y - rhs) % p == 0:
                    return (x, y)


def order_of_point(E, P):
    """Exact order of P via BSGS in the Hasse interval + factor reduction."""
    p = E.p
    s = math.isqrt(p)
    if s * s < p:
        s += 1
    A = max(1, p + 1 - 2 * s - 2)
    B = p + 1 + 2 * s + 2
    W = B - A + 1
    m = math.isqrt(W)
    if m * m < W:
        m += 1

    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = E.add(cur, P)
    step = E.mul(m, P)
    R = E.mul(A, P)
    cand = None
    for i in range((B - A) // m + 2):
        nr = E.neg(R)
        if nr in baby:
            n = A + i * m + baby[nr]
            if A <= n <= B and E.mul(n, P) is None:
                cand = n
                break
        R = E.add(R, step)
    if cand is None:
        raise RuntimeError("point order not found in Hasse interval")

    order = cand
    for q in factor(cand):
        while order % q == 0 and E.mul(order // q, P) is None:
            order //= q
    return order


def find_curve(p, a, seed0):
    """Find deterministic curve with composite order N and a generator G."""
    s = math.isqrt(p)
    if s * s < p:
        s += 1
    A_low = max(1, p + 1 - 2 * s - 2)
    B_high = p + 1 + 2 * s + 2
    for b in range(1, 200):
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        E = Curve(p, a, b)
        rng = random.Random(seed0 + 1000 * b)
        orders_seen = []
        pts = []
        L = 1
        N = None
        for _ in range(80):
            P = E.random_point(rng)
            if P is None:
                continue
            o = order_of_point(E, P)
            pts.append((P, o))
            orders_seen.append(o)
            L = L // math.gcd(L, o) * o
            if A_low <= L <= B_high:
                # L is a divisor of the group order and > A_low ~ p - 2 sqrt(p),
                # so at most one multiple of L lies in the Hasse interval: N = L.
                ok = True
                for _ in range(4):
                    Q = E.random_point(rng)
                    if E.mul(L, Q) is not None:
                        ok = False
                        break
                if not ok:
                    continue
                N = L
                break
        if N is None:
            continue
        if is_prime(N):
            continue  # require explicitly non-prime-order synthetic curve
        # Find a point of exact order N (generator of cyclic group).
        G = None
        for P, o in pts:
            if o == N:
                G = P
                break
        if G is None:
            for _ in range(30):
                Q = E.random_point(rng)
                if order_of_point(E, Q) == N:
                    G = Q
                    break
        if G is None:
            continue
        assert E.is_on(G) and E.mul(N, G) is None
        return E, N, G
    raise RuntimeError("no suitable non-prime-order curve found")


# ----------------------------------------------------------------------------
# Exact jet-restriction linear algebra over F_p
# ----------------------------------------------------------------------------

def riemann_roch_basis(M):
    """Basis x^i y^j (j in {0,1}, 2i+3j <= M) of L(M*O), dimension M."""
    bs = []
    for j in (0, 1):
        i = 0
        while 2 * i + 3 * j <= M:
            bs.append((i, j))
            i += 1
    assert len(bs) == M, (M, len(bs))
    return bs


def y_jet(x0, y0, K, a, b, p):
    """Coefficients Y[k] of y(x0+t) mod t^(K+1), y^2=x^3+a*x+b."""
    f = [
        (x0 * x0 * x0 + a * x0 + b) % p,
        (3 * x0 * x0 + a) % p,
        (3 * x0) % p,
        1 % p,
    ] + [0] * max(0, K - 3)
    Y = [0] * (K + 1)
    Y[0] = y0 % p
    inv2y = pow(2 * y0 % p, p - 2, p)
    for k in range(1, K + 1):
        conv = 0
        for i in range(1, k):
            conv = (conv + Y[i] * Y[k - i]) % p
        Y[k] = (f[k] - conv) * inv2y % p
    return Y


def jet_eval_rows(x0, y0, M, K, a, b, p):
    """rows[k][b] = coeff of t^k of basis element b at (x0,y0), k=0..K."""
    bs = riemann_roch_basis(M)
    Y = y_jet(x0, y0, K, a, b, p)
    # x(t)^i coefficients up to K for each needed i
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


def rref_nullspace(matrix, ncols, p):
    """Return (rank, nullspace basis vectors) over F_p for rows matrix."""
    R = [row[:] for row in matrix]
    nrows = len(R)
    pivots = []
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if R[i][c] % p:
                piv = i
                break
        if piv == -1:
            continue
        R[r], R[piv] = R[piv], R[r]
        inv = pow(R[r][c] % p, p - 2, p)
        R[r] = [(v * inv) % p for v in R[r]]
        for i in range(nrows):
            if i != r and R[i][c] % p:
                f = R[i][c] % p
                R[i] = [(R[i][j] - f * R[r][j]) % p for j in range(ncols)]
        pivots.append(c)
        r += 1
        if r == nrows:
            break
    pivot_set = set(pivots)
    free = [c for c in range(ncols) if c not in pivot_set]
    null_basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for row_idx, pc in enumerate(pivots):
            v[pc] = (-R[row_idx][fc]) % p
        null_basis.append(v)
    return r, null_basis


def project_row(row, null_basis, p):
    return [sum(row[c] * v[c] for c in range(len(row))) % p for v in null_basis]


def rank_small_vectors(vecs, p):
    """Rank over F_p of 1 or 2 vectors of small length d (d <= 8 here)."""
    nz = [v for v in vecs if any(x % p for x in v)]
    if not nz:
        return 0
    if len(nz) == 1:
        return 1
    # check proportionality of two vectors
    v1, v2 = nz[0], nz[1]
    idx = next(i for i, x in enumerate(v1) if x % p)
    inv = pow(v1[idx] % p, p - 2, p)
    scalar = v2[idx] % p * inv % p
    for a, b in zip(v1, v2):
        if (b - scalar * a) % p:
            return 2
    return 1


def compute_gram(points, a, b, p, base_m, M):
    """Exact Gram matrix Delta_{i,j} = dim ker R(base_m + e_i + e_j)."""
    s = len(points)
    K = base_m + 1  # need rows k up to base_m+1 for diagonal (+2 at one point)
    evals = [jet_eval_rows(x, y, M, K, a, b, p) for (x, y) in points]
    base_rows = []
    for i in range(s):
        for k in range(base_m):
            base_rows.append(evals[i][k])
    rank_base, null_basis = rref_nullspace(base_rows, M, p)
    d = M - rank_base
    assert d == len(null_basis)
    proj_m = [project_row(evals[i][base_m], null_basis, p) for i in range(s)]
    proj_m1 = [project_row(evals[i][base_m + 1], null_basis, p) for i in range(s)]
    Delta = [[0] * s for _ in range(s)]
    for i in range(s):
        for j in range(s):
            if i == j:
                extra_rank = rank_small_vectors([proj_m[i], proj_m1[i]], p)
            else:
                extra_rank = rank_small_vectors([proj_m[i], proj_m[j]], p)
            Delta[i][j] = d - extra_rank
    return Delta, d, rank_base


# ----------------------------------------------------------------------------
# Spectra
# ----------------------------------------------------------------------------

def rank_over_Q(mat):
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
    """Largest eigenvalue of symmetric nonnegative integer matrix."""
    n = len(mat)
    rowsum = max(sum(abs(x) for x in row) for row in mat) if n else 0
    shift = float(rowsum + 1)
    B = [[float(mat[i][j]) + (shift if i == j else 0.0) for j in range(n)]
         for i in range(n)]
    v = [1.0 / math.sqrt(n)] * n if n else []
    for _ in range(400):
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
        "rank_Q": rank_over_Q(mat),
        "trace": int(sum(mat[i][i] for i in range(n))),
        "top_eigenvalue": top_eigenvalue(mat),
        "entry_counts": {str(v): sum(1 for i in range(n) for j in range(n) if mat[i][j] == v)
                         for v in vals},
    }


# ----------------------------------------------------------------------------
# Clusters and main experiment
# ----------------------------------------------------------------------------

def relation_scalars(s):
    if s == 8:
        return [1, -1, 2, -2, 3, -3, 4, -4]
    if s == 9:
        return [1, 2, 3, 4, 5, -1, -2, -3, -9]
    if s == 10:
        return [1, -1, 2, -2, 3, -3, 4, -4, 5, -5]
    raise ValueError(s)


def nonrelation_scalars(s, N, rng):
    vals = []
    while len(vals) < s:
        k = rng.randrange(1, N)
        if k == N // 2 or k in vals:
            continue
        if any((k + x) % N == 0 for x in vals):
            continue
        vals.append(k)
    return vals


def main():
    t0 = time.time()
    # Three primes in the 20-30 bit range, all 3 mod 4 for simple square roots.
    specs = [
        ("C20", 999983, 1, 2, 101),
        ("C24", 16777199, 1, 1, 202),
        ("C28", 268435399, 1, 1, 303),
    ]
    curves_out = []
    results = []
    all_curves = []

    for cid, p, a_req, b_hint, seed in specs:
        # b_hint is the deterministic first b to try; find_curve scans from 1.
        E, N, G = find_curve(p, a_req, seed)
        assert not is_prime(N), "curve order must be composite"
        assert E.is_on(G) and E.mul(N, G) is None
        curves_out.append({
            "id": cid,
            "p": p,
            "bit_length": p.bit_length(),
            "a": E.a,
            "b": E.b,
            "order_N": N,
            "order_factorization": factor(N),
            "generator": [G[0], G[1]],
            "non_prime_order": not is_prime(N),
        })
        all_curves.append((cid, E, N, G, seed))

    for cid, E, N, G, seed in all_curves:
        p, a, b = E.p, E.a, E.b
        rng = random.Random(seed * 7919 + 17)
        for s in (8, 9, 10):
            rel_n = relation_scalars(s)
            assert sum(rel_n) % N == 0 and len(set(x % N for x in rel_n)) == s
            rel_points = [E.mul(n % N, G) for n in rel_n]
            assert all(pt is not None and E.is_on(pt) and pt[1] % p != 0 for pt in rel_points)

            non_n = nonrelation_scalars(s, N, rng)
            non_points = [E.mul(k, G) for k in non_n]
            assert all(pt is not None and E.is_on(pt) and pt[1] % p != 0 for pt in non_points)
            # confirm no opposite pairs in the non-relation cluster
            xs = [pt[0] for pt in non_points]
            assert len(set(xs)) == s

            for m in (1, 2, 3):
                regimes = [
                    ("boundary", s * m + 2),
                    ("just_above", s * m + 3),
                    ("deep", s * m + 6),
                ]
                for regime, M in regimes:
                    Drel, d_rel, rb_rel = compute_gram(rel_points, a, b, p, m, M)
                    Dnon, d_non, rb_non = compute_gram(non_points, a, b, p, m, M)
                    sp_rel = spectra(Drel)
                    sp_non = spectra(Dnon)
                    rec = {
                        "curve": cid,
                        "p": p,
                        "N": N,
                        "s": s,
                        "m": m,
                        "regime": regime,
                        "M": M,
                        "relation_base_rank": rb_rel,
                        "nonrelation_base_rank": rb_non,
                        "relation_matrix": Drel,
                        "non_relation_matrix": Dnon,
                        "relation_spectra": sp_rel,
                        "non_relation_spectra": sp_non,
                    }
                    results.append(rec)

    # Deterministic checks of the mathematical predictions.
    deep_ok = all(
        all(v == 4 for row in rec["relation_matrix"] for v in row)
        and all(v == 4 for row in rec["non_relation_matrix"] for v in row)
        for rec in results if rec["regime"] == "deep"
    )
    above_ok = all(
        all(v == 1 for row in rec["relation_matrix"] for v in row)
        and all(v == 1 for row in rec["non_relation_matrix"] for v in row)
        for rec in results if rec["regime"] == "just_above"
    )
    boundary_leak = True
    boundary_nonrel_flat_zero = True
    for rec in results:
        if rec["regime"] != "boundary":
            continue
        s = rec["s"]
        rel = rec["relation_matrix"]
        non = rec["non_relation_matrix"]
        # relation cluster: 1 in off-diagonal entries where scalars are opposites
        nlist = relation_scalars(s)
        for i in range(s):
            for j in range(s):
                expected = 1 if (i != j and (nlist[i] + nlist[j]) % rec["N"] == 0) else 0
                if rel[i][j] != expected:
                    boundary_leak = False
                if non[i][j] != 0:
                    boundary_nonrel_flat_zero = False

    # Composite-order diagnostic: a 2-torsion-shifted cluster with
    # sum n_i = N/2 (mod N).  At the boundary, m=1 and m=3 have base group
    # sum T=[N/2]G (nonzero 2-torsion), while m=2 has base sum O (principal).
    # This tests the m-dependent leakage enabled specifically by even N.
    torsion_diag = []
    torsion_ok = True
    for cid, E, N, G, seed in all_curves:
        if N % 2:
            continue
        s_t = 8
        nlist = [1, -1, 2, -2, 3, -3, 4, N // 2 - 4]
        assert sum(nlist) % N == N // 2 and len(set(x % N for x in nlist)) == s_t
        pts_t = [E.mul(x % N, G) for x in nlist]
        assert all(pt is not None and E.is_on(pt) and pt[1] % E.p != 0 for pt in pts_t)
        for m in (1, 2, 3):
            M = s_t * m + 2
            Dt, dt, rbt = compute_gram(pts_t, E.a, E.b, E.p, m, M)
            S_m = (m * (N // 2)) % N
            expected = [[0] * s_t for _ in range(s_t)]
            for i in range(s_t):
                for j in range(s_t):
                    coeff = (2 * nlist[i]) if i == j else (nlist[i] + nlist[j])
                    expected[i][j] = 1 if (S_m + coeff) % N == 0 else 0
            match = (Dt == expected)
            torsion_ok = torsion_ok and match
            torsion_diag.append({
                "curve": cid, "s": s_t, "m": m, "M": M,
                "base_sum_mod_N": S_m,
                "matrix": Dt,
                "expected_principal_indicator": expected,
                "matches": match,
                "spectra": spectra(Dt),
            })

    # Summary counts
    summary = {
        "curves": len(curves_out),
        "cluster_sizes": [8, 9, 10],
        "jet_orders": [1, 2, 3],
        "regimes": ["boundary", "just_above", "deep"],
        "total_setting_records": len(results),
        "deep_flat_margin4_all": deep_ok,
        "just_above_flat_margin1_all": above_ok,
        "boundary_relation_matches_opposite_pairs": boundary_leak,
        "boundary_nonrelation_zero_all": boundary_nonrel_flat_zero,
        "torsion_shifted_diagnostic_matches_principal_rule_all": torsion_ok,
        "elapsed_s": round(time.time() - t0, 3),
    }
    result = {
        "ok": bool(deep_ok and above_ok and boundary_leak and boundary_nonrel_flat_zero),
        "task": "T-10534",
        "curves": curves_out,
        "summary": summary,
        "settings": results,
        "torsion_shifted_diagnostic": torsion_diag,
    }

    # Compact human-readable table on stdout before final JSON line.
    print("T-10534 higher-order jet flatness probe on non-prime-order curves")
    for c in curves_out:
        print("curve %s: p=%d (%d-bit) y^2=x^3+%d*x+%d N=%d factors=%s" % (
            c["id"], c["p"], c["bit_length"], c["a"], c["b"], c["order_N"],
            c["order_factorization"]))
    print("Regime table: curve s m M rank_Q/trace/top (rel | nonrel) entry histogram")
    for rec in results:
        rs = rec["relation_spectra"]
        ns = rec["non_relation_spectra"]
        print("%s s=%d m=%d %-10s M=%2d  rel r%d t%d e%.3f %s | non r%d t%d e%.3f %s" % (
            rec["curve"], rec["s"], rec["m"], rec["regime"], rec["M"],
            rs["rank_Q"], rs["trace"], rs["top_eigenvalue"], rs["entry_counts"],
            ns["rank_Q"], ns["trace"], ns["top_eigenvalue"], ns["entry_counts"]))
    print("Torsion-shifted boundary diagnostic (sum n_i = N/2):")
    for rec in torsion_diag:
        print("  %s m=%d S_m=%d match=%s spectra=%s" % (
            rec["curve"], rec["m"], rec["base_sum_mod_N"], rec["matches"], rec["spectra"]))
    print("Summary:", json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
