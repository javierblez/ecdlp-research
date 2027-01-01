#!/usr/bin/env python3
"""T-10837: Higher composite torsion shifts and non-uniform jet Gram census.

Pure stdlib deterministic experiment (Python 3.12, no third-party packages).

For C24: y^2 = x^3 + x + 1 over F_16777199, N = 16780386,
and C20: y^2 = x^3 + x + 2 over F_999983, N = 999384, with the certified
generators given in the task, and cluster scalar sums

    T in {N/4, N/7, 2N/7, 3N/7, N/29, N/599}

whenever the denominator divides N, we compute the exact second-difference
jet Gram matrix

    Delta_{i,j} = dim ker R(sum_k m_k P_k + P_i + P_j)
                = l(M*O - sum_k m_k P_k - P_i - P_j),   M = sum_k m_k + d,

for d = 2 (boundary), d = 3 (just-above), d = 6 (deep), cluster sizes
s in {8,10,12}, and base jet order profiles with entries in {1,2,3,4,5}
(both uniform and non-uniform).  At the boundary M = sum m_k + 2 the divisor
has degree zero, so

    Delta_{i,j} = 1  iff  sum_k m_k n_k + c_{i,j} == 0 (mod N),

with c_{i,i} = 2 n_i and c_{i,j} = n_i + n_j (i != j).  At just-above /
deep the degree is 1 / 4, so the exact Riemann-Roch prediction is the flat
matrix with every entry 1 / 4.

Three scalar-cluster constructions are tested for every (curve, T, s):
  * paired: opposite pairs plus a final pair summing to T,
  * random: deterministic pseudo-random distinct scalars summing to T,
  * non_generator: every scalar n_i has gcd(n_i, N) > 1, so every cluster
    point P_i = [n_i]G has exact order N / gcd(n_i, N) strictly below N;
    both a small prime divisor and the largest available prime divisor of
    gcd(N, T) are exercised, plus a mixed cluster.
"""
import hashlib
import json
import math
import random
import time

# ---------------------------------------------------------------------------
# F_p elliptic curve arithmetic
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
    bs = []
    for j in (0, 1):
        i = 0
        while 2 * i + 3 * j <= M:
            bs.append((i, j))
            i += 1
    assert len(bs) == M, (M, len(bs))
    return bs


def y_jet(x0, y0, K, a, b, p):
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
    return Delta


def direct_nullity_raised(points, orders, i, j, M, E):
    """Independent full-matrix nullity of R(orders + e_i + e_j)."""
    p, a, b = E.p, E.a, E.b
    ord2 = list(orders)
    ord2[i] += 1
    if j != i:
        ord2[j] += 1
    else:
        ord2[i] += 1
    K = max(ord2) + 1
    evals = [jet_eval_rows(x, y, M, K, a, b, p) for (x, y) in points]
    rows = []
    for idx in range(len(points)):
        for k in range(ord2[idx]):
            rows.append(evals[idx][k][:])
    rank, _ = echelon_nullspace(rows, M, p)
    return M - rank


# ---------------------------------------------------------------------------
# Cluster construction and exact principal-divisor indicator
# ---------------------------------------------------------------------------

def validate_scalars(nlist, s, N, T):
    assert len(nlist) == s, (len(nlist), s)
    mods = [x % N for x in nlist]
    assert len(set(mods)) == s, ("duplicate scalars", mods)
    assert all(x != 0 for x in mods), ("zero scalar", mods)
    if N % 2 == 0:
        assert all(x != N // 2 for x in mods), ("2-torsion scalar", mods)
    assert sum(mods) % N == T % N, (sum(mods) % N, T % N)
    return mods


def paired_scalars(s, N, T):
    """(s/2 - 1) opposite pairs plus a final pair summing to T."""
    assert s % 2 == 0
    k = s // 2 - 1
    for x in range(2, 2000):
        vals = []
        used = set()
        bad = False
        a = 1
        for _ in range(k):
            while a < N and (a in used or (N - a) % N in used or
                             a == 0 or (N % 2 == 0 and a == N // 2)):
                a += 1
            b = (-a) % N
            if b == a or b == 0 or (N % 2 == 0 and b == N // 2) or b in used:
                bad = True
                break
            vals.extend([a, b])
            used.add(a)
            used.add(b)
            a += 1
        if bad:
            continue
        b = x % N
        c = (T - b) % N
        pair = [b, c]
        if b == c or b == 0 or c == 0:
            continue
        if N % 2 == 0 and (b == N // 2 or c == N // 2):
            continue
        if b in used or c in used:
            continue
        vals.extend(pair)
        if len(vals) != s:
            continue
        mods = [v % N for v in vals]
        if len(set(mods)) == s and sum(mods) % N == T % N:
            return mods
    raise RuntimeError("paired_scalars failed")


def random_scalars(s, N, T, rng, mixed=False):
    """Deterministic pseudo-random distinct scalars summing to T."""
    for _attempt in range(100000):
        vals = []
        used = set()
        while len(vals) < s - 1:
            v = rng.randrange(1, N)
            if v in used:
                continue
            if N % 2 == 0 and v == N // 2:
                continue
            vals.append(v)
            used.add(v)
        last = (T - sum(vals)) % N
        if last == 0 or last in used:
            continue
        if N % 2 == 0 and last == N // 2:
            continue
        mods = vals + [last]
        if mixed:
            ng = sum(1 for x in mods if math.gcd(x, N) > 1)
            co = s - ng
            if ng == 0 or co == 0:
                continue
        return mods
    raise RuntimeError("random_scalars failed")


def divisible_scalars(s, N, T, q, rng):
    """All scalars divisible by q | N and q | T, hence non-generators."""
    assert N % q == 0 and T % q == 0
    Nq = N // q
    Tq = T // q
    for _attempt in range(200000):
        vals = []
        used = set()
        while len(vals) < s - 1:
            m = rng.randrange(1, Nq)
            n = q * m
            if n == 0 or n in used:
                continue
            if N % 2 == 0 and n == N // 2:
                continue
            vals.append(n)
            used.add(n)
        mlast = (Tq - sum(vals) // q) % Nq
        nlast = q * mlast
        if nlast == 0 or nlast in used:
            continue
        if N % 2 == 0 and nlast == N // 2:
            continue
        mods = vals + [nlast]
        if len(set(mods)) != s or sum(mods) % N != T % N:
            continue
        if any(math.gcd(x, N) <= 1 for x in mods):
            continue
        return mods
    raise RuntimeError("divisible_scalars failed")


def _allowed_residue(v, M):
    v %= M
    if v == 0:
        return False
    if M % 2 == 0 and v == M // 2:
        return False
    return True


def _make_sum_scalars(count, M, S, rng, forbidden=()):
    """Distinct allowed residues mod M with given sum, avoiding forbidden."""
    S %= M
    if count == 0:
        return [] if S == 0 else None
    forb = set(x % M for x in forbidden)
    if 0 not in forb:
        forb.add(0)
    if M % 2 == 0 and (M // 2) not in forb:
        forb.add(M // 2)
    for _attempt in range(20000):
        vals = []
        used = set(forb)
        while len(vals) < count - 1:
            v = rng.randrange(1, M)
            if v in used:
                continue
            vals.append(v)
            used.add(v)
        last = (S - sum(vals)) % M
        if last in used:
            continue
        vals.append(last)
        return vals
    return None


def targeted_offdiag_scalars(orders, M, U, rng):
    """Cluster mod M with sum U and base sums plus one point-pair = 0."""
    s = len(orders)
    U %= M
    # Prefer a pair with differing orders and smallest gcd(|difference|, M).
    best = None
    for i in range(s):
        for j in range(i + 1, s):
            d = orders[i] - orders[j]
            if d == 0:
                continue
            g = math.gcd(abs(d), M)
            key = (g, abs(d), i, j)
            if best is None or key < best[0]:
                best = (key, i, j)
    if best is None:
        # Uniform order profile: specialize.
        m = orders[0]
        others_count = s - 2
        S_others = ((m + 1) * U) % M
        A = (U - S_others) % M
        for _attempt in range(20000):
            others = _make_sum_scalars(others_count, M, S_others, rng)
            if others is None:
                continue
            used = set(others)
            for _try in range(2000):
                x = rng.randrange(1, M)
                y = (A - x) % M
                if not _allowed_residue(x, M) or not _allowed_residue(y, M):
                    continue
                if x == y or x in used or y in used:
                    continue
                mods = list(others) + [x, y]
                if len(set(mods)) != s or sum(mods) % M != U:
                    continue
                base = sum(orders[k] * mods[k] for k in range(s)) % M
                if (base + x + y) % M != 0:
                    continue
                return mods
        raise RuntimeError("uniform targeted_offdiag failed")

    _key, p, q = best
    d = orders[p] - orders[q]
    g = math.gcd(abs(d), M)
    for _attempt in range(50000):
        vals = [None] * s
        used = set()
        ok = True
        for k in range(s):
            if k in (p, q):
                continue
            v = None
            for _try in range(200):
                cand = rng.randrange(1, M)
                if cand in used or not _allowed_residue(cand, M):
                    continue
                v = cand
                break
            if v is None:
                ok = False
                break
            vals[k] = v
            used.add(v)
        if not ok:
            continue
        sum_o = sum(vals[k] for k in range(s) if k not in (p, q)) % M
        A = (U - sum_o) % M
        SW = sum(orders[k] * vals[k] for k in range(s) if k not in (p, q)) % M
        R = (-SW - (orders[q] + 1) * A) % M
        if R % g != 0:
            continue
        d1 = d // g
        R1 = R // g
        M1 = M // g
        if M1 == 1:
            x0 = 0
        else:
            x0 = (R1 * pow(d1 % M1, -1, M1)) % M1
        for t in range(g):
            x = (x0 + t * M1) % M
            y = (A - x) % M
            if not _allowed_residue(x, M) or not _allowed_residue(y, M):
                continue
            if x == y or x in used or y in used:
                continue
            vals[p] = x
            vals[q] = y
            if sum(vals) % M != U:
                continue
            base = sum(orders[k] * vals[k] for k in range(s)) % M
            if (base + x + y) % M != 0:
                continue
            return vals
    raise RuntimeError("targeted_offdiag failed")


def targeted_diag_scalars(orders, M, U, rng):
    """Uniform-order cluster with sum U and base sum + 2*n_i = 0 for one i."""
    s = len(orders)
    assert len(set(orders)) == 1, "targeted_diag requires uniform orders"
    m = orders[0]
    U %= M
    R = (-m * U) % M
    g = math.gcd(2, M)
    if R % g != 0:
        return None
    M1 = M // g
    if M1 == 1:
        x0 = 0
    else:
        x0 = ((R // g) * pow((2 // g) % M1, -1, M1)) % M1
    sols = [(x0 + t * M1) % M for t in range(g)]
    for _attempt in range(20000):
        x = sols[rng.randrange(len(sols))]
        if not _allowed_residue(x, M):
            continue
        others = _make_sum_scalars(s - 1, M, (U - x) % M, rng, forbidden=[x])
        if others is None:
            continue
        mods = [x] + others
        if len(set(mods)) != s or sum(mods) % M != U:
            continue
        base = sum(orders[k] * mods[k] for k in range(s)) % M
        if (base + 2 * x) % M != 0:
            continue
        return mods
    return None


def scale_cluster(mods_small, q, N, T):
    mods = [(q * x) % N for x in mods_small]
    return validate_scalars(mods, len(mods), N, T)



def principal_indicator(mods, orders, N):
    s = len(mods)
    base = sum(orders[i] * mods[i] for i in range(s)) % N
    out = [[0] * s for _ in range(s)]
    for i in range(s):
        for j in range(s):
            coeff = (2 * mods[i]) if i == j else (mods[i] + mods[j])
            out[i][j] = 1 if (base + coeff) % N == 0 else 0
    return out


def is_all(mat, value):
    return all(v == value for row in mat for v in row)


def matrix_digits(mat):
    out = []
    for row in mat:
        for v in row:
            assert v in (0, 1, 4), v
            out.append(str(v))
    return "".join(out)


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------

CURVE_SPECS = [
    ("C20", 999983, 1, 2, 999384, (53726, 299185),
     [(2, 3), (3, 1), (41641, 1)]),
    ("C24", 16777199, 1, 1, 16780386, (8709662, 1768708),
     [(2, 1), (3, 1), (7, 1), (23, 1), (29, 1), (599, 1)]),
]

# Requested torsion denominators; test only when denominator divides N.
REQUESTED_SHIFTS = [
    ("N/4", 4), ("N/7", 7), ("2N/7", 14), ("3N/7", 21),
    ("N/29", 29), ("N/599", 599),
]

# For denominator expression d, T = N * num / den:
SHIFT_SPECS = [
    ("N/4", 1, 4),
    ("N/7", 1, 7),
    ("2N/7", 2, 7),
    ("3N/7", 3, 7),
    ("N/29", 1, 29),
    ("N/599", 1, 599),
]

PROFILES = {
    8: [
        [1, 1, 1, 1, 1, 1, 1, 1],
        [2, 2, 2, 2, 2, 2, 2, 2],
        [3, 3, 3, 3, 3, 3, 3, 3],
        [4, 4, 4, 4, 4, 4, 4, 4],
        [5, 5, 5, 5, 5, 5, 5, 5],
        [1, 2, 3, 4, 5, 1, 2, 3],
        [1, 5, 2, 4, 3, 2, 5, 4],
    ],
    10: [
        [1] * 10, [2] * 10, [3] * 10, [4] * 10, [5] * 10,
        [1, 2, 3, 4, 5, 1, 2, 3, 4, 5],
        [1, 5, 2, 4, 3, 3, 4, 2, 5, 1],
    ],
    12: [
        [1] * 12, [2] * 12, [3] * 12, [4] * 12, [5] * 12,
        [1, 2, 3, 4, 5, 1, 2, 3, 4, 5, 1, 2],
        [1, 5, 2, 4, 3, 3, 4, 2, 5, 1, 2, 4],
    ],
}


def main():
    t0 = time.time()
    curves = []
    curves_out = []
    hasher = hashlib.sha256()

    def feed(obj):
        hasher.update(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("ascii"))
        hasher.update(b"\n")

    for cid, p, a, b, N, G, expected_fac in CURVE_SPECS:
        assert is_prime(p), (cid, p)
        E = Curve(p, a, b)
        assert (4 * a * a * a + 27 * b * b) % p != 0, cid
        assert E.is_on(G), cid
        assert E.mul(N, G) is None, cid
        fac = factor(N)
        assert fac == expected_fac, (cid, fac, expected_fac)
        for q, _e in fac:
            assert E.mul(N // q, G) is not None, ("generator order < N", cid, q)
        root = math.isqrt(p)
        lo = p + 1 - 2 * root - 2
        hi = p + 1 + 2 * root + 2
        assert lo <= N <= hi and 2 * N > hi, (cid, N, lo, hi)
        curves_out.append({
            "id": cid, "p": p, "a": a, "b": b, "order_N": N,
            "prime_factors": [[q, e] for q, e in fac],
            "generator": [G[0], G[1]],
            "generator_order_exact_N": True,
            "N_in_hasse_interval": True,
            "only_multiple_in_hasse": True,
        })
        curves.append((cid, E, N, G, fac))

    settings_count = 0
    boundary_matrices = 0
    boundary_entries_checked = 0
    boundary_mismatches = 0
    above_matrices = 0
    deep_matrices = 0
    above_flat_failures = 0
    deep_flat_failures = 0
    direct_checks = 0
    direct_mismatches = 0
    targeted_offdiag_settings = 0
    targeted_diag_built = 0
    targeted_diag_skipped = 0
    leakage_examples = []

    shifts_out = []
    boundary_summary = []
    cluster_order_stats = {}

    # Baseline settings for direct cross-checks (curve-shift, s, profile index)
    direct_cross_queue = []

    for cid, E, N, G, fac in curves:
        prime_factors = [q for q, _e in fac]
        for label, num, den in SHIFT_SPECS:
            if N % den != 0:
                continue
            T = (N * num // den) % N
            # Exact order of the torsion shift point [T]G is den / gcd(num,den)
            torsion_order = den // math.gcd(num, den)
            shifts_out.append({
                "curve": cid, "label": label, "T": T,
                "torsion_order": torsion_order,
            })
            common_primes = [q for q in prime_factors if T % q == 0]
            assert common_primes, (cid, label, T, prime_factors)
            q_small = min(common_primes)
            q_large = max(common_primes)

            for s in (8, 10, 12):
                seed_base = E.p * 131 + (N % 100003) + (T % 997) + s * 977 + 10837
                rng = random.Random(seed_base)

                clusters = []
                clusters.append(("paired", paired_scalars(s, N, T)))
                clusters.append(("random", random_scalars(s, N, T, rng, mixed=False)))
                clusters.append(("random_mixed_nongenerator",
                                 random_scalars(s, N, T, rng, mixed=True)))
                clusters.append(("nongenerator_q_%d" % q_small,
                                 divisible_scalars(s, N, T, q_small, rng)))
                if q_large != q_small:
                    clusters.append(("nongenerator_q_%d" % q_large,
                                     divisible_scalars(s, N, T, q_large, rng)))

                # Validate and convert each cluster to affine points.
                cluster_pts = []
                for cname, mods in clusters:
                    mods = validate_scalars(mods, s, N, T)
                    orders_of_points = [N // math.gcd(x, N) for x in mods]
                    ng_count = sum(1 for o in orders_of_points if o < N)
                    if cname.startswith("nongenerator"):
                        assert ng_count == s, (cname, orders_of_points)
                    # check distinct points and y != 0
                    pts = []
                    xs = set()
                    for x in mods:
                        P = E.mul(x, G)
                        assert P is not None and E.is_on(P), (cid, cname, x)
                        assert P[1] % E.p != 0, ("y=0 point", cid, cname, x)
                        pts.append(P)
                    assert len(set(pts)) == s
                    cluster_pts.append((cname, mods, pts))
                    key = "%s|%s|%s|s%d" % (cid, label, cname, s)
                    cluster_order_stats[key] = {
                        "min_point_order": min(orders_of_points),
                        "max_point_order": max(orders_of_points),
                        "nongenerator_points": ng_count,
                        "all_points_nongenerator": ng_count == s,
                        "total_points": s,
                        "N": N,
                    }
                    feed(["cluster", cid, label, cname, s, mods,
                          min(orders_of_points), max(orders_of_points), ng_count])

                profiles = PROFILES[s]
                for pi, orders in enumerate(profiles):
                    assert len(orders) == s
                    assert all(1 <= o <= 5 for o in orders)
                    Tord = sum(orders)

                    # Start from the shared cluster constructions, then add
                    # profile-targeted clusters that force exact boundary ones.
                    profile_clusters = list(cluster_pts)
                    target_specs = [
                        ("targeted_offdiag", 1),
                        ("targeted_offdiag_nongenerator_q_%d" % q_large, q_large),
                    ]
                    for cname, q in target_specs:
                        if N % q != 0 or T % q != 0:
                            continue
                        Msmall = N // q
                        Usmall = T // q
                        small = targeted_offdiag_scalars(orders, Msmall, Usmall, rng)
                        mods_t = scale_cluster(small, q, N, T)
                        profile_clusters.append((cname, mods_t, None))
                        targeted_offdiag_settings += 1
                    if len(set(orders)) == 1:
                        small = targeted_diag_scalars(orders, N, T, rng)
                        if small is not None:
                            mods_t = validate_scalars(small, s, N, T)
                            profile_clusters.append(("targeted_diag",
                                                     mods_t, None))
                            targeted_diag_built += 1
                        else:
                            targeted_diag_skipped += 1

                    for cname, mods, pts in profile_clusters:
                        if pts is None:
                            orders_of_points = [N // math.gcd(x, N) for x in mods]
                            ng_count = sum(1 for o in orders_of_points if o < N)
                            if "nongenerator" in cname:
                                assert ng_count == s, (cname, orders_of_points)
                            pts = []
                            for x in mods:
                                P = E.mul(x, G)
                                assert P is not None and E.is_on(P), (cid, cname, x)
                                assert P[1] % E.p != 0, ("y=0 point", cid, cname, x)
                                pts.append(P)
                            assert len(set(pts)) == s
                            key = "%s|%s|%s|s%d|p%d" % (cid, label, cname, s, pi)
                            cluster_order_stats[key] = {
                                "min_point_order": min(orders_of_points),
                                "max_point_order": max(orders_of_points),
                                "nongenerator_points": ng_count,
                                "all_points_nongenerator": ng_count == s,
                                "total_points": s,
                                "N": N,
                            }
                            feed(["cluster_target", cid, label, cname, s, pi, mods,
                                  min(orders_of_points), max(orders_of_points), ng_count])
                        expected = principal_indicator(mods, orders, N)
                        for regime, d in (("boundary", 2), ("just_above", 3), ("deep", 6)):
                            M = Tord + d
                            D = compute_gram(pts, orders, M, E)
                            settings_count += 1
                            feed(["gram", cid, label, cname, s, pi, regime, M, D])
                            if regime == "boundary":
                                boundary_matrices += 1
                                boundary_entries_checked += s * s
                                if D != expected:
                                    boundary_mismatches += 1
                                    # locate mismatches
                                    for i in range(s):
                                        for j in range(s):
                                            if D[i][j] != expected[i][j]:
                                                leakage_examples.append({
                                                    "curve": cid, "shift": label,
                                                    "cluster": cname, "s": s,
                                                    "profile": pi,
                                                    "i": i, "j": j,
                                                    "computed": D[i][j],
                                                    "expected": expected[i][j],
                                                })
                                # queue selected direct full-matrix cross-checks
                                if s in (8, 12) and pi in (0, 4) and cname in (
                                        "paired", "nongenerator_q_%d" % q_large,
                                        "targeted_offdiag",
                                        "targeted_diag"):
                                    direct_cross_queue.append((
                                        cid, label, cname, s, pi, pts, orders, mods
                                    ))
                                n_ones = sum(D[i][j] for i in range(s) for j in range(s))
                                boundary_summary.append({
                                    "curve": cid,
                                    "shift_label": label,
                                    "torsion_order": torsion_order,
                                    "cluster": cname,
                                    "s": s,
                                    "profile": pi,
                                    "orders": orders,
                                    "M": M,
                                    "base_group_sum_mod_N": sum(
                                        orders[k] * mods[k] for k in range(s)
                                    ) % N,
                                    "n_ones": n_ones,
                                    "matches_indicator": D == expected,
                                    "matrix_digits": matrix_digits(D),
                                    "expected_digits": matrix_digits(expected),
                                })
                            elif regime == "just_above":
                                above_matrices += 1
                                if not is_all(D, 1):
                                    above_flat_failures += 1
                            else:
                                deep_matrices += 1
                                if not is_all(D, 4):
                                    deep_flat_failures += 1

    # Independent direct full-matrix nullity cross-checks on queued boundary entries.
    curve_map = {cid: (E, N, G) for cid, E, N, G, fac in curves}
    for (cid, label, cname, s, pi, pts, orders, mods) in direct_cross_queue:
        E, N, G = curve_map[cid]
        Tord = sum(orders)
        M = Tord + 2
        ind = principal_indicator(mods, orders, N)
        # Check one diagonal and two off-diagonal entries by direct elimination.
        entries = [(0, 0), (0, s - 1), (s // 2, s // 2)]
        for (i, j) in entries:
            val = direct_nullity_raised(pts, orders, i, j, M, E)
            direct_checks += 1
            if val != ind[i][j]:
                direct_mismatches += 1

    elapsed = round(time.time() - t0, 3)

    # Summary on non-generator point order coverage
    all_ng_clusters = [
        v for v in cluster_order_stats.values() if v["all_points_nongenerator"]
    ]
    mixed_ng_clusters = [
        v for v in cluster_order_stats.values() if not v["all_points_nongenerator"]
        and v["nongenerator_points"] > 0
    ]
    min_ng_order = min(v["min_point_order"] for v in all_ng_clusters)
    max_ng_order = max(v["max_point_order"] for v in all_ng_clusters)
    total_ng_points = sum(v["nongenerator_points"] for v in all_ng_clusters)
    mixed_ng_points = sum(v["nongenerator_points"] for v in mixed_ng_clusters)

    boundary_ok = boundary_mismatches == 0
    above_ok = above_flat_failures == 0
    deep_ok = deep_flat_failures == 0
    direct_ok = direct_mismatches == 0
    all_ok = bool(boundary_ok and above_ok and deep_ok and direct_ok)

    summary = {
        "curves": [c["id"] for c in curves_out],
        "cluster_sizes": [8, 10, 12],
        "base_profiles_per_size": 7,
        "uniform_profiles_per_size": 5,
        "nonuniform_profiles_per_size": 2,
        "available_shifts": shifts_out,
        "torsion_orders_beyond_2_and_3": sorted(set(
            sh["torsion_order"] for sh in shifts_out if sh["torsion_order"] not in (2, 3)
        )),
        "cluster_constructions": [
            "paired", "random", "random_mixed_nongenerator",
            "nongenerator_q_small", "nongenerator_q_large",
            "targeted_offdiag", "targeted_offdiag_nongenerator_q_large",
            "targeted_diag_uniform"
        ],
        "targeted_offdiag_settings": targeted_offdiag_settings,
        "targeted_diag_uniform_settings_built": targeted_diag_built,
        "targeted_diag_uniform_settings_skipped_no_valid_2torsion_diag":
            targeted_diag_skipped,
        "total_gram_settings": settings_count,
        "boundary_matrices": boundary_matrices,
        "boundary_entries_checked": boundary_entries_checked,
        "boundary_mismatch_matrices": boundary_mismatches,
        "boundary_matches_principal_indicator_all": boundary_ok,
        "just_above_matrices": above_matrices,
        "just_above_flat_entry_1_all": above_ok,
        "deep_matrices": deep_matrices,
        "deep_flat_entry_4_all": deep_ok,
        "direct_full_matrix_crosschecks": direct_checks,
        "direct_full_matrix_mismatches": direct_mismatches,
        "direct_crosschecks_all_ok": direct_ok,
        "all_nongenerator_clusters": len(all_ng_clusters),
        "all_nongenerator_points_total": total_ng_points,
        "all_nongenerator_min_point_order": min_ng_order,
        "all_nongenerator_max_point_order": max_ng_order,
        "mixed_nongenerator_clusters": len(mixed_ng_clusters),
        "mixed_nongenerator_points_total": mixed_ng_points,
        "higher_torsion_or_nongenerator_leakage": bool(
            not boundary_ok or leakage_examples
        ),
        "leakage_examples_count": len(leakage_examples),
        "full_census_sha256": hasher.hexdigest(),
        "elapsed_s": elapsed,
    }

    result = {
        "ok": all_ok,
        "task": "T-10837",
        "curves": curves_out,
        "summary": summary,
        "leakage_examples": leakage_examples[:10],
        "required_report_settings": boundary_summary,
    }
    with open("results_t10837.json", "w", encoding="ascii") as fh:
        json.dump(result, fh, sort_keys=True)

    print("T-10837 higher composite torsion shifts and non-uniform jet Gram census")
    for c in curves_out:
        print("curve %s: p=%d y^2=x^3+%d*x+%d N=%d G=%s" % (
            c["id"], c["p"], c["a"], c["b"], c["order_N"], c["generator"]))
    print("Available shifts:", shifts_out)
    print("Gram settings:", settings_count,
          "boundary matrices:", boundary_matrices,
          "boundary mismatches:", boundary_mismatches,
          "just_above flat failures:", above_flat_failures,
          "deep flat failures:", deep_flat_failures,
          "direct crosschecks:", direct_checks,
          "direct mismatches:", direct_mismatches)
    print("All-nongenerator point orders range:",
          min_ng_order, "..", max_ng_order, "over", total_ng_points, "points in",
          len(all_ng_clusters), "clusters")
    print("Elapsed seconds:", elapsed)
    print("Full census sha256:", summary["full_census_sha256"])
    # Compact reproduce payload: the full census artifact is written to
    # results_t10837.json; the stdout JSON must stay under the 65536-byte
    # reproduce result limit.
    compact = {
        "ok": all_ok,
        "task": "T-10837",
        "summary": summary,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(compact, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
