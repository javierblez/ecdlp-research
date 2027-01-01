#!/usr/bin/env python3
"""T-10961: Order-8 and order-23 jet boundary census on C20 and C24.

Pure-stdlib, deterministic reproduction script (Python 3.12, no third-party
packages).  It independently certifies the two curves and generators, then
computes exact second-difference jet Gram matrices

    Delta_{i,j} = dim ker R(orders + e_i + e_j)  at M = sum(orders) + d

for d = 2 (boundary), d = 3 (just above) and d = 6 (deep), on the four
available higher-torsion shifts T in {N/8, 3N/8, N/23, 2N/23}:

  C20: y^2 = x^3 + x + 2 over F_999983, N = 999384 = 8*3*41641,
       G = (53726, 299185); shifts N/8, 3N/8 (torsion order 8).
  C24: y^2 = x^3 + x + 1 over F_16777199,
       N = 16780386 = 2*3*7*23*29*599, G = (8709662, 1768708);
       shifts N/23, 2N/23 (torsion order 23).

Cluster tests cover sizes s in {8, 10, 12}, the five uniform and two
non-uniform base jet profiles with entries in {1,2,3,4,5}, all-generator
clusters, all-non-generator clusters divisible by prime factors of gcd(N,T)
and mixed clusters, plus targeted clusters that force at least one boundary
indicator entry to equal 1.

Boundary prediction checked entry by entry:
    Delta_{i,j} = 1  iff  sum_k m_k n_k + c_{i,j} = 0 (mod N),
with c_{i,i} = 2 n_i and c_{i,j} = n_i + n_j for i != j.
Just-above matrices must be uniformly 1 and deep matrices uniformly 4.

The final stdout line is ECDLP_RESULT_JSON with ok true on success.
"""
import hashlib
import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Curve arithmetic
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
            lam = (3 * x1 * x1 + self.a) * pow((2 * y1) % p, p - 2, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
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


def factor_int(n):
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
# Exact jet restriction linear algebra over F_p
# ---------------------------------------------------------------------------
def rr_basis(M):
    basis = []
    for j in (0, 1):
        i = 0
        while 2 * i + 3 * j <= M:
            basis.append((i, j))
            i += 1
    assert len(basis) == M, (M, len(basis))
    return basis


def y_series(x0, y0, K, a, b, p):
    assert y0 % p != 0
    fx = [
        (x0 * x0 * x0 + a * x0 + b) % p,
        (3 * x0 * x0 + a) % p,
        (3 * x0) % p,
        1 % p,
    ] + [0] * max(0, K - 3)
    Y = [0] * (K + 1)
    Y[0] = y0 % p
    inv2y = pow((2 * y0) % p, p - 2, p)
    for k in range(1, K + 1):
        acc = 0
        for i in range(1, k):
            acc = (acc + Y[i] * Y[k - i]) % p
        Y[k] = (fx[k] - acc) * inv2y % p
    return Y


def jet_rows(x0, y0, M, K, a, b, p):
    """Rows of t^0..t^K coefficients of the RR basis of L(M*O)."""
    bs = rr_basis(M)
    Y = y_series(x0, y0, K, a, b, p)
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
                acc = 0
                for t in range(k + 1):
                    acc += xpow[i][t] * Y[k - t]
                rows[k][idx] = acc % p
    return rows


def row_nullspace(matrix, ncols, p):
    """Forward elimination plus free-column basis; returns (rank, basis)."""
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
    pset = set(pivots)
    free = [c for c in range(ncols) if c not in pset]
    basis = []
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
        basis.append(v)
    return r, basis


def rank_two(a, b, p):
    if b is None:
        return 1 if any(x % p for x in a) else 0
    ia = -1
    for i, v in enumerate(a):
        if v % p:
            ia = i
            break
    if ia == -1:
        return 1 if any(x % p for x in b) else 0
    inv = pow(a[ia] % p, p - 2, p)
    scale = (b[ia] % p) * inv % p
    for i in range(len(a)):
        if (b[i] - scale * a[i]) % p:
            return 2
    return 1


def compute_gram(points, orders, M, E):
    p, a, b = E.p, E.a, E.b
    s = len(points)
    Tord = sum(orders)
    assert M > Tord
    K = max(orders) + 1
    evals = [jet_rows(x, y, M, K, a, b, p) for (x, y) in points]
    base_rows = []
    for i in range(s):
        for k in range(orders[i]):
            base_rows.append(evals[i][k][:])
    rank_base, null_basis = row_nullspace(base_rows, M, p)
    assert rank_base == Tord, (rank_base, Tord)
    d_null = M - rank_base
    proj0 = []
    proj1 = []
    for i in range(s):
        r0 = evals[i][orders[i]]
        r1 = evals[i][orders[i] + 1]
        proj0.append([sum(r0[c] * v[c] for c in range(M)) % p for v in null_basis])
        proj1.append([sum(r1[c] * v[c] for c in range(M)) % p for v in null_basis])
    Delta = [[0] * s for _ in range(s)]
    for i in range(s):
        for j in range(s):
            if i == j:
                extra = rank_two(proj0[i], proj1[i], p)
            else:
                extra = rank_two(proj0[i], proj0[j], p)
            Delta[i][j] = d_null - extra
    return Delta


def direct_nullity(points, orders, i, j, M, E):
    """Direct full-matrix M - rank of R(orders + e_i + e_j)."""
    p, a, b = E.p, E.a, E.b
    ord2 = list(orders)
    ord2[i] += 1
    ord2[j] += 1
    K = max(ord2) + 1
    evals = [jet_rows(x, y, M, K, a, b, p) for (x, y) in points]
    rows = []
    for idx in range(len(points)):
        for k in range(ord2[idx]):
            rows.append(evals[idx][k][:])
    rank, _ = row_nullspace(rows, M, p)
    return M - rank


# ---------------------------------------------------------------------------
# Scalar cluster builders
# ---------------------------------------------------------------------------
def validate_cluster(mods, s, N, T):
    assert len(mods) == s, (len(mods), s)
    mods = [x % N for x in mods]
    assert len(set(mods)) == s, ("duplicate scalar", mods)
    assert all(x != 0 for x in mods), ("zero scalar", mods)
    if N % 2 == 0:
        assert all(x != N // 2 for x in mods), ("2-torsion scalar", mods)
    assert sum(mods) % N == T % N, (sum(mods) % N, T % N)
    return mods


def allowed_res(v, M):
    v %= M
    if v == 0:
        return False
    if M % 2 == 0 and v == M // 2:
        return False
    return True


def choose_sum_residues(count, M, S, rng, forbidden=()):
    S %= M
    if count == 0:
        return [] if S == 0 else None
    forb = set(x % M for x in forbidden)
    forb.add(0)
    if M % 2 == 0:
        forb.add(M // 2)
    for _ in range(30000):
        vals = []
        used = set(forb)
        ok = True
        while len(vals) < count - 1:
            if len(used) >= M:
                ok = False
                break
            v = rng.randrange(1, M)
            if v in used:
                continue
            vals.append(v)
            used.add(v)
        if not ok:
            continue
        last = (S - sum(vals)) % M
        if last in used:
            continue
        vals.append(last)
        if len(set(vals)) != count or sum(vals) % M != S:
            continue
        return vals
    return None


def paired_generator_scalars(s, N, T, rng):
    assert s % 2 == 0
    for _attempt in range(10000):
        used = set()
        vals = []
        ok = True
        for _ in range(s // 2 - 1):
            found = False
            for _try in range(2000):
                a = rng.randrange(2, N - 1)
                if math.gcd(a, N) != 1:
                    continue
                b = N - a
                if a == b or a in used or b in used:
                    continue
                vals.extend([a, b])
                used.add(a)
                used.add(b)
                found = True
                break
            if not found:
                ok = False
                break
        if not ok:
            continue
        for _try in range(4000):
            b = rng.randrange(1, N)
            c = (T - b) % N
            if b == 0 or c == 0 or b == c:
                continue
            if math.gcd(b, N) != 1 or math.gcd(c, N) != 1:
                continue
            if b in used or c in used:
                continue
            if N % 2 == 0 and (b == N // 2 or c == N // 2):
                continue
            vals.extend([b, c])
            mods = [x % N for x in vals]
            if len(set(mods)) == s and sum(mods) % N == T % N:
                return mods
    raise RuntimeError("paired_generator_scalars failed")


def all_generator_feasible(s, N, T):
    """Parity obstruction: for even N and even s, s coprime scalars sum even.

    Every unit mod an even N is odd, so the sum of an even number of
    all-generator scalars is even modulo the even modulus N.  It can equal
    T (mod N) only when T is even.
    """
    if N % 2 == 0 and s % 2 == 0 and (T % 2) == 1:
        return False
    return True


def random_generator_scalars(s, N, T, rng):
    assert all_generator_feasible(s, N, T)
    for _attempt in range(200000):
        vals = []
        used = set()
        while len(vals) < s - 1:
            v = rng.randrange(1, N)
            if v in used or not allowed_res(v, N):
                continue
            if math.gcd(v, N) != 1:
                continue
            vals.append(v)
            used.add(v)
        last = (T - sum(vals)) % N
        if last == 0 or last in used:
            continue
        if N % 2 == 0 and last == N // 2:
            continue
        if math.gcd(last, N) != 1:
            continue
        mods = vals + [last]
        if len(set(mods)) == s and sum(mods) % N == T % N:
            return mods
    raise RuntimeError("random_generator_scalars failed")


def generator_majority_scalars(s, N, T, rng):
    """Exactly s-1 generator scalars and one non-generator scalar."""
    for _attempt in range(200000):
        vals = []
        used = set()
        while len(vals) < s - 1:
            v = rng.randrange(1, N)
            if v in used or not allowed_res(v, N):
                continue
            if math.gcd(v, N) != 1:
                continue
            vals.append(v)
            used.add(v)
        last = (T - sum(vals)) % N
        if last == 0 or last in used or not allowed_res(last, N):
            continue
        if math.gcd(last, N) <= 1:
            continue
        mods = vals + [last]
        if len(set(mods)) != s or sum(mods) % N != T % N:
            continue
        ng = sum(1 for x in mods if math.gcd(x, N) > 1)
        if ng == 1:
            return mods
    raise RuntimeError("generator_majority_scalars failed")


def random_mixed_scalars(s, N, T, rng):
    for _attempt in range(200000):
        vals = []
        used = set()
        while len(vals) < s - 1:
            v = rng.randrange(1, N)
            if v in used or not allowed_res(v, N):
                continue
            vals.append(v)
            used.add(v)
        last = (T - sum(vals)) % N
        if last == 0 or last in used or not allowed_res(last, N):
            continue
        mods = vals + [last]
        if len(set(mods)) != s or sum(mods) % N != T % N:
            continue
        ng = sum(1 for x in mods if math.gcd(x, N) > 1)
        if ng == 0 or ng == s:
            continue
        return mods
    raise RuntimeError("random_mixed_scalars failed")


def divisible_scalars(s, N, T, q, rng):
    assert N % q == 0 and T % q == 0
    Nq = N // q
    Tq = T // q
    for _attempt in range(100000):
        vals = []
        used = set()
        ok = True
        while len(vals) < s - 1:
            if len(used) >= Nq - 1:
                ok = False
                break
            m = rng.randrange(1, Nq)
            n = q * m
            if n in used or not allowed_res(n, N):
                continue
            vals.append(n)
            used.add(n)
        if not ok:
            continue
        mlast = (Tq - sum(vals) // q) % Nq
        nlast = q * mlast
        if nlast == 0 or nlast in used or not allowed_res(nlast, N):
            continue
        mods = vals + [nlast]
        if len(set(mods)) != s or sum(mods) % N != T % N:
            continue
        if any(math.gcd(x, N) <= 1 for x in mods):
            continue
        return mods
    raise RuntimeError("divisible_scalars failed")


def targeted_offdiag_scalars(orders, M, U, rng):
    """Distinct allowed residues mod M, sum U, with base + x_p + x_q = 0 mod M.

    Returns (vals, (p, q)) where p != q.
    """
    s = len(orders)
    U %= M
    pair = None
    for i in range(s):
        for j in range(i + 1, s):
            if orders[i] == orders[j]:
                continue
            key = (math.gcd(abs(orders[i] - orders[j]), M),
                   abs(orders[i] - orders[j]), i, j)
            if pair is None or key < pair[0]:
                pair = (key, i, j)

    if pair is not None:
        _, p, q = pair
        d = orders[p] - orders[q]
        g = math.gcd(abs(d), M)
        for _attempt in range(50000):
            vals = [None] * s
            used = set()
            ok = True
            for k in range(s):
                if k in (p, q):
                    continue
                found = None
                for _try in range(300):
                    v = rng.randrange(1, M)
                    if v in used or not allowed_res(v, M):
                        continue
                    found = v
                    break
                if found is None:
                    ok = False
                    break
                vals[k] = found
                used.add(found)
            if not ok:
                continue
            S_others = sum(vals[k] for k in range(s) if k not in (p, q)) % M
            A = (U - S_others) % M
            B = sum(orders[k] * vals[k] for k in range(s)
                    if k not in (p, q)) % M
            R = (-B - (orders[q] + 1) * A) % M
            if R % g != 0:
                continue
            M1 = M // g
            if M1 == 1:
                x0 = 0
            else:
                x0 = (R // g) * pow((d // g) % M1, -1, M1) % M1
            for t in range(g):
                x = (x0 + t * M1) % M
                y = (A - x) % M
                if not allowed_res(x, M) or not allowed_res(y, M):
                    continue
                if x == y or x in used or y in used:
                    continue
                vals[p] = x
                vals[q] = y
                if len(set(vals)) != s or sum(vals) % M != U:
                    continue
                base = sum(orders[k] * vals[k] for k in range(s)) % M
                if (base + x + y) % M != 0:
                    continue
                return vals, (p, q)
        raise RuntimeError("targeted_offdiag_scalars (nonuniform) failed")

    # Uniform orders: base = m*U, so x + y = -m*U and others sum = (m+1)*U.
    m = orders[0]
    S_others = ((m + 1) * U) % M
    for _attempt in range(100000):
        others = choose_sum_residues(s - 2, M, S_others, rng)
        if others is None:
            continue
        A = (U - sum(others)) % M
        used = set(others)
        for _try in range(500):
            x = rng.randrange(1, M)
            y = (A - x) % M
            if not allowed_res(x, M) or not allowed_res(y, M):
                continue
            if x == y or x in used or y in used:
                continue
            vals = list(others) + [x, y]
            if len(set(vals)) != s or sum(vals) % M != U:
                continue
            base = sum(orders[k] * vals[k] for k in range(s)) % M
            if (base + x + y) % M != 0:
                continue
            return vals, (s - 2, s - 1)
    raise RuntimeError("targeted_offdiag_scalars (uniform) failed")


def targeted_diag_scalars(orders, M, U, rng):
    """Uniform orders: base + 2*x_0 = 0 mod M, sum U. Returns (vals, 0) or None."""
    if len(set(orders)) != 1:
        return None
    s = len(orders)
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
        x0 = (R // g) * pow((2 // g) % M1, -1, M1) % M1
    sols = [(x0 + t * M1) % M for t in range(g)]
    for _attempt in range(30000):
        x = sols[rng.randrange(len(sols))]
        if not allowed_res(x, M):
            continue
        others = choose_sum_residues(s - 1, M, (U - x) % M, rng,
                                     forbidden=[x])
        if others is None:
            continue
        vals = [x] + others
        if len(set(vals)) != s or sum(vals) % M != U:
            continue
        base = sum(orders[k] * vals[k] for k in range(s)) % M
        if (base + 2 * x) % M != 0:
            continue
        return vals, 0
    return None


def principal_indicator(mods, orders, N):
    s = len(mods)
    base = sum(orders[i] * mods[i] for i in range(s)) % N
    out = [[0] * s for _ in range(s)]
    for i in range(s):
        for j in range(s):
            coeff = 2 * mods[i] if i == j else mods[i] + mods[j]
            out[i][j] = 1 if (base + coeff) % N == 0 else 0
    return out


def is_all(mat, value):
    return all(v == value for row in mat for v in row)


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------
CURVE_SPECS = [
    ("C20", 999983, 1, 2, 999384, (53726, 299185),
     [(2, 3), (3, 1), (41641, 1)]),
    ("C24", 16777199, 1, 1, 16780386, (8709662, 1768708),
     [(2, 1), (3, 1), (7, 1), (23, 1), (29, 1), (599, 1)]),
]

SHIFT_SPECS = [
    ("N/8", 1, 8),
    ("3N/8", 3, 8),
    ("N/23", 1, 23),
    ("2N/23", 2, 23),
]

PROFILES = {
    8: [
        [1] * 8, [2] * 8, [3] * 8, [4] * 8, [5] * 8,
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
    hasher = hashlib.sha256()

    def feed(obj):
        hasher.update(json.dumps(obj, sort_keys=True,
                                 separators=(",", ":")).encode("ascii"))
        hasher.update(b"\n")

    # Certification of both curves and generators.
    curves = []
    curves_out = []
    for cid, p, a, b, N, G, expected_fac in CURVE_SPECS:
        assert is_prime(p), (cid, p)
        E = Curve(p, a, b)
        assert (4 * a * a * a + 27 * b * b) % p != 0, cid
        assert E.is_on(G), cid
        fac = factor_int(N)
        assert fac == expected_fac, (cid, fac, expected_fac)
        assert E.mul(N, G) is None, (cid, "N*G != O")
        for q, _e in fac:
            assert E.mul(N // q, G) is not None, (cid, "order lacks", q)
        # Hasse: |N - (p+1)| <= 2 sqrt(p), and interval length < N so N is
        # the unique multiple of N in the Hasse interval.
        hasse_ok = (N - (p + 1)) ** 2 <= 4 * p
        root = math.isqrt(p)
        lo = p + 1 - 2 * root - 2
        hi = p + 1 + 2 * root + 2
        unique_mult = lo <= N <= hi and 2 * N > hi
        assert hasse_ok and unique_mult, (cid, hasse_ok, unique_mult)
        curves_out.append({
            "id": cid, "p": p, "a": a, "b": b, "order_N": N,
            "prime_factors": [[q, e] for q, e in fac],
            "generator": [G[0], G[1]],
            "is_prime": True,
            "nonsingular": True,
            "generator_on_curve": True,
            "generator_order_exact_N": True,
            "hasse_interval_agreement": True,
            "unique_multiple_of_N_in_hasse_interval": True,
        })
        curves.append((cid, E, N, G, fac))

    shift_rows = []
    total_boundary = 0
    total_boundary_mismatches = 0
    total_above = 0
    total_above_failures = 0
    total_deep = 0
    total_deep_failures = 0
    total_entries = 0
    total_targeted = 0
    total_forced_ones = 0
    total_direct = 0
    total_direct_mismatch = 0
    mismatch_examples = []
    above_fail_examples = []
    deep_fail_examples = []
    cluster_order_stats = {}

    for cid, E, N, G, fac in curves:
        primes_N = [q for q, _e in fac]
        for label, num, den in SHIFT_SPECS:
            if N % den != 0:
                continue
            T = (N * num // den) % N
            torsion_order = den // math.gcd(num, den)
            common_primes = [q for q in primes_N if T % q == 0]
            assert common_primes
            row = {
                "curve": cid,
                "label": label,
                "T": T,
                "torsion_order": torsion_order,
                "common_primes": common_primes,
                "all_generator_clusters_feasible": all_generator_feasible(
                    8, N, T),
                "all_generator_parity_obstruction": (
                    N % 2 == 0 and (T % 2) == 1),
                "all_generator_boundary_matrices": 0,
                "generator_majority_boundary_matrices": 0,
                "all_nongenerator_boundary_matrices": 0,
                "boundary_matrices": 0,
                "boundary_entries": 0,
                "boundary_mismatches": 0,
                "nonzero_boundary_matrices": 0,
                "boundary_ones_total": 0,
                "targeted_clusters": 0,
                "targeted_forced_ones": 0,
                "just_above_matrices": 0,
                "just_above_failures": 0,
                "deep_matrices": 0,
                "deep_failures": 0,
                "direct_checks": 0,
                "direct_mismatches": 0,
            }
            direct_queue = []

            for s in (8, 10, 12):
                seed = (E.p * 1000003 + N * 131 + T * 101 + s * 7919 + 10961) \
                    & ((1 << 64) - 1)
                rng = random.Random(seed)

                # Base cluster constructions shared across profiles for this s.
                base_clusters = []
                if all_generator_feasible(s, N, T):
                    base_clusters.append(
                        ("paired_generator",
                         paired_generator_scalars(s, N, T, rng)))
                    base_clusters.append(
                        ("random_generator",
                         random_generator_scalars(s, N, T, rng)))
                # Exactly s-1 generator scalars and one non-generator scalar.
                # On C20 order-8 shifts (even N, odd T, even s) this is the
                # maximal generator content possible, since all-generator
                # clusters are excluded by parity.
                base_clusters.append(
                    ("generator_majority_one_nongenerator",
                     generator_majority_scalars(s, N, T, rng)))
                base_clusters.append(
                    ("random_mixed_nongenerator",
                     random_mixed_scalars(s, N, T, rng)))
                for q in common_primes:
                    base_clusters.append(
                        ("nongenerator_q_%d" % q,
                         divisible_scalars(s, N, T, q, rng)))

                base_pts = []
                for cname, mods in base_clusters:
                    mods = validate_cluster(mods, s, N, T)
                    orders_of_pts = [N // math.gcd(x, N) for x in mods]
                    ng = sum(1 for o in orders_of_pts if o < N)
                    if cname in ("paired_generator", "random_generator"):
                        assert ng == 0, (cname, ng)
                    if cname == "generator_majority_one_nongenerator":
                        assert ng == 1, (cname, ng)
                    if cname.startswith("nongenerator"):
                        assert ng == s, (cname, ng)
                    pts = []
                    for x in mods:
                        P = E.mul(x, G)
                        assert P is not None and E.is_on(P)
                        assert P[1] % E.p != 0
                        pts.append(P)
                    assert len(set(pts)) == s
                    base_pts.append((cname, mods, pts))
                    cluster_order_stats[(cid, label, cname, s)] = {
                        "min_order": min(orders_of_pts),
                        "max_order": max(orders_of_pts),
                        "nongenerator_points": ng,
                        "all_nongenerator": ng == s,
                        "all_generator": ng == 0,
                    }
                    feed(["base_cluster", cid, label, cname, s, mods,
                          min(orders_of_pts), max(orders_of_pts), ng])

                for pi, orders in enumerate(PROFILES[s]):
                    assert len(orders) == s and all(1 <= o <= 5 for o in orders)
                    Tord = sum(orders)
                    profile_clusters = list(base_pts)

                    # Targeted off-diagonal cluster with full modulus N.
                    small, forced = targeted_offdiag_scalars(orders, N, T, rng)
                    mods_t = validate_cluster(small, s, N, T)
                    assert len(set(mods_t)) == s
                    pts_t = []
                    for x in mods_t:
                        P = E.mul(x, G)
                        assert P is not None and E.is_on(P) and P[1] % E.p != 0
                        pts_t.append(P)
                    assert len(set(pts_t)) == s
                    profile_clusters.append(
                        ("targeted_offdiag", mods_t, pts_t, forced))

                    # Targeted off-diagonal cluster all divisible by a prime q
                    # of gcd(N,T), forcing an indicator 1 modulo N/q.
                    chosen_q = None
                    for q in sorted(common_primes, reverse=True):
                        Mq = N // q
                        Uq = T // q
                        try:
                            small_q, forced_q = targeted_offdiag_scalars(
                                orders, Mq, Uq, rng)
                        except RuntimeError:
                            continue
                        mods_q = validate_cluster([q * x for x in small_q],
                                                  s, N, T)
                        assert all(math.gcd(x, N) > 1 for x in mods_q)
                        pts_q = []
                        for x in mods_q:
                            P = E.mul(x, G)
                            assert P is not None and E.is_on(P)
                            assert P[1] % E.p != 0
                            pts_q.append(P)
                        assert len(set(pts_q)) == s
                        profile_clusters.append(
                            ("targeted_offdiag_nongenerator_q_%d" % q,
                             mods_q, pts_q, forced_q))
                        chosen_q = q
                        break
                    assert chosen_q is not None

                    # Targeted diagonal cluster for uniform profiles when solvable.
                    if len(set(orders)) == 1:
                        diag_res = targeted_diag_scalars(orders, N, T, rng)
                        if diag_res is not None:
                            small_d, forced_d = diag_res
                            mods_d = validate_cluster(small_d, s, N, T)
                            pts_d = []
                            for x in mods_d:
                                P = E.mul(x, G)
                                assert P is not None and E.is_on(P)
                                assert P[1] % E.p != 0
                                pts_d.append(P)
                            assert len(set(pts_d)) == s
                            profile_clusters.append(
                                ("targeted_diag", mods_d, pts_d,
                                 (forced_d, forced_d)))

                    for entry in profile_clusters:
                        if len(entry) == 3:
                            cname, mods, pts = entry
                            forced = None
                        else:
                            cname, mods, pts, forced = entry
                        expected = principal_indicator(mods, orders, N)
                        if forced is not None:
                            assert expected[forced[0]][forced[1]] == 1, (
                                cid, label, cname, s, pi, forced, orders, mods)

                        for regime, d in (("boundary", 2),
                                          ("just_above", 3),
                                          ("deep", 6)):
                            M = Tord + d
                            D = compute_gram(pts, orders, M, E)
                            feed(["gram", cid, label, cname, s, pi,
                                  regime, M, D])
                            if regime == "boundary":
                                row["boundary_matrices"] += 1
                                total_boundary += 1
                                row["boundary_entries"] += s * s
                                total_entries += s * s
                                if cname in ("paired_generator",
                                             "random_generator"):
                                    row["all_generator_boundary_matrices"] += 1
                                if cname == "generator_majority_one_nongenerator":
                                    row["generator_majority_boundary_matrices"] += 1
                                if cname.startswith("nongenerator"):
                                    row["all_nongenerator_boundary_matrices"] += 1
                                n_ones = sum(D[i][j] for i in range(s)
                                             for j in range(s))
                                row["boundary_ones_total"] += n_ones
                                if n_ones > 0:
                                    row["nonzero_boundary_matrices"] += 1
                                if forced is not None:
                                    row["targeted_clusters"] += 1
                                    total_targeted += 1
                                    if D[forced[0]][forced[1]] == 1:
                                        row["targeted_forced_ones"] += 1
                                        total_forced_ones += 1
                                if D != expected:
                                    row["boundary_mismatches"] += 1
                                    total_boundary_mismatches += 1
                                    if len(mismatch_examples) < 20:
                                        for i in range(s):
                                            for j in range(s):
                                                if D[i][j] != expected[i][j]:
                                                    mismatch_examples.append({
                                                        "curve": cid,
                                                        "shift": label,
                                                        "cluster": cname,
                                                        "s": s, "profile": pi,
                                                        "i": i, "j": j,
                                                        "computed": D[i][j],
                                                        "expected": expected[i][j],
                                                    })
                                # Queue direct full-matrix cross-checks.
                                if (s in (8, 12) and pi in (0, 5) and
                                        (cname in (
                                            "paired_generator",
                                            "random_generator",
                                            "generator_majority_one_nongenerator",
                                            "targeted_offdiag") or
                                         cname == "nongenerator_q_%d"
                                         % max(common_primes))):
                                    direct_queue.append(
                                        (cid, label, cname, s, pi,
                                         pts, orders, mods))
                            elif regime == "just_above":
                                row["just_above_matrices"] += 1
                                total_above += 1
                                if not is_all(D, 1):
                                    row["just_above_failures"] += 1
                                    total_above_failures += 1
                                    if len(above_fail_examples) < 10:
                                        above_fail_examples.append({
                                            "curve": cid, "shift": label,
                                            "cluster": cname, "s": s,
                                            "profile": pi, "matrix": D,
                                        })
                            else:
                                row["deep_matrices"] += 1
                                total_deep += 1
                                if not is_all(D, 4):
                                    row["deep_failures"] += 1
                                    total_deep_failures += 1
                                    if len(deep_fail_examples) < 10:
                                        deep_fail_examples.append({
                                            "curve": cid, "shift": label,
                                            "cluster": cname, "s": s,
                                            "profile": pi, "matrix": D,
                                        })

            # Independent direct full-matrix nullity cross-checks.
            curve_map = {cid0: (E0, N0) for cid0, E0, N0, _G, _f in curves}
            for (cid0, label0, cname, s, pi, pts, orders, mods) in direct_queue:
                E0, N0 = curve_map[cid0]
                M = sum(orders) + 2
                ind = principal_indicator(mods, orders, N0)
                for (i, j) in ((0, 0), (0, s - 1), (s // 2, s // 2)):
                    val = direct_nullity(pts, orders, i, j, M, E0)
                    row["direct_checks"] += 1
                    total_direct += 1
                    if val != ind[i][j]:
                        row["direct_mismatches"] += 1
                        total_direct_mismatch += 1

            assert row["nonzero_boundary_matrices"] > 0, (cid, label)
            assert row["targeted_forced_ones"] > 0, (cid, label)
            shift_rows.append(row)

    elapsed = round(time.time() - t0, 3)
    boundary_ok = total_boundary_mismatches == 0
    above_ok = total_above_failures == 0
    deep_ok = total_deep_failures == 0
    direct_ok = total_direct_mismatch == 0
    all_shifts_nonzero = all(r["nonzero_boundary_matrices"] > 0
                             for r in shift_rows)
    all_targeted_ok = all(r["targeted_forced_ones"] > 0
                          for r in shift_rows)
    all_ok = bool(boundary_ok and above_ok and deep_ok and direct_ok and
                  all_shifts_nonzero and all_targeted_ok and
                  len(shift_rows) == 4)

    # Non-generator / generator coverage statistics.
    all_ng = [v for v in cluster_order_stats.values()
              if v["all_nongenerator"]]
    all_gen = [v for v in cluster_order_stats.values()
               if v["all_generator"]]
    gen_majority = [v for v in cluster_order_stats.values()
                    if v["nongenerator_points"] == 1]
    parity_obstructed_shifts = [
        {"curve": r["curve"], "label": r["label"], "T": r["T"]}
        for r in shift_rows if r["all_generator_parity_obstruction"]
    ]

    summary = {
        "curves": curves_out,
        "shifts": shift_rows,
        "total_boundary_matrices": total_boundary,
        "total_boundary_entries": total_entries,
        "total_boundary_mismatches": total_boundary_mismatches,
        "boundary_matches_indicator_all": boundary_ok,
        "total_just_above_matrices": total_above,
        "total_just_above_failures": total_above_failures,
        "just_above_uniform_1_all": above_ok,
        "total_deep_matrices": total_deep,
        "total_deep_failures": total_deep_failures,
        "deep_uniform_4_all": deep_ok,
        "total_targeted_clusters": total_targeted,
        "total_targeted_forced_ones": total_forced_ones,
        "all_shifts_have_nonzero_boundary": all_shifts_nonzero,
        "all_shifts_have_targeted_forced_ones": all_targeted_ok,
        "direct_full_matrix_checks": total_direct,
        "direct_full_matrix_mismatches": total_direct_mismatch,
        "direct_checks_all_ok": direct_ok,
        "all_nongenerator_clusters": len(all_ng),
        "all_nongenerator_min_point_order": min(
            v["min_order"] for v in all_ng),
        "all_nongenerator_max_point_order": max(
            v["max_order"] for v in all_ng),
        "all_generator_clusters": len(all_gen),
        "all_generator_feasible_shifts": [
            {"curve": r["curve"], "label": r["label"]}
            for r in shift_rows if r["all_generator_clusters_feasible"]
        ],
        "all_generator_parity_obstructed_shifts": parity_obstructed_shifts,
        "generator_majority_one_nongenerator_clusters": len(gen_majority),
        "profile_count_per_size": 7,
        "cluster_sizes": [8, 10, 12],
        "higher_torsion_orders_tested": [8, 23],
        "no_leakage_outside_principal_indicator": boundary_ok,
        "full_census_sha256": hasher.hexdigest(),
        "elapsed_s": elapsed,
    }

    result = {
        "ok": all_ok,
        "task": "T-10961",
        "summary": summary,
        "mismatch_examples": mismatch_examples,
        "just_above_failure_examples": above_fail_examples,
        "deep_failure_examples": deep_fail_examples,
    }
    with open("results_t10961.json", "w", encoding="ascii") as fh:
        json.dump(result, fh, sort_keys=True)

    print("T-10961 order-8 and order-23 jet boundary census on C20 and C24")
    for c in curves_out:
        print("curve %s: p=%d y^2=x^3+%d*x+%d N=%d G=%s"
              % (c["id"], c["p"], c["a"], c["b"], c["order_N"],
                 c["generator"]))
    for r in shift_rows:
        print("%s %s T=%d order=%d: boundary=%d nonzero=%d mismatches=%d "
              "just_above_fail=%d deep_fail=%d targeted=%d forced=%d direct=%d/%d"
              % (r["curve"], r["label"], r["T"], r["torsion_order"],
                 r["boundary_matrices"], r["nonzero_boundary_matrices"],
                 r["boundary_mismatches"], r["just_above_failures"],
                 r["deep_failures"], r["targeted_clusters"],
                 r["targeted_forced_ones"], r["direct_checks"],
                 r["direct_mismatches"]))
    print("Elapsed seconds:", elapsed)
    print("Full census sha256:", summary["full_census_sha256"])
    print("ECDLP_RESULT_JSON: " + json.dumps(
        {"ok": all_ok, "task": "T-10961", "summary": summary},
        sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
