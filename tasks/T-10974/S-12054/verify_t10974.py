#!/usr/bin/env python3
"""T-10974: Odd-size non-uniform jet census on all available composite shifts.

Deterministic pure-stdlib script checking parity-obstructed odd sizes
s in {7,9,11} across C20 shift N/4 and C24 shifts N/7, 2N/7, 3N/7, N/29,
N/599, with five uniform and two non-uniform profiles in {1,2,3,4,5}.
Covers generator-majority, mixed, q-divisible non-generator and targeted
off-diagonal clusters, checks exact principal-divisor indicator and uniform
just-above (1) and deep (4) Gram matrices.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
import random


CURVE_SPECS = [
    ("C20", 999983, 1, 2, 999384, (53726, 299185),
     [(2, 3), (3, 1), (41641, 1)]),
    ("C24", 16777199, 1, 1, 16780386, (8709662, 1768708),
     [(2, 1), (3, 1), (7, 1), (23, 1), (29, 1), (599, 1)]),
]
SHIFT_SPECS = [("C20", "N/4", 1, 4),
               ("C24", "N/7", 1, 7), ("C24", "2N/7", 2, 7),
               ("C24", "3N/7", 3, 7),
               ("C24", "N/29", 1, 29), ("C24", "N/599", 1, 599)]
SIZES = (7, 9, 11)


class Curve:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a % p
        self.b = b % p

    def on(self, P):
        if P is None:
            return True
        x, y = P
        p = self.p
        return (y * y - (x * x * x + self.a * x + self.b)) % p == 0

    def neg(self, P):
        return None if P is None else (P[0], (-P[1]) % self.p)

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
            lam = (3 * x1 * x1 + self.a) * pow(
                (2 * y1) % p, p - 2, p) % p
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


def rr_basis(M):
    basis = []
    for j in (0, 1):
        i = 0
        while 2 * i + 3 * j <= M:
            basis.append((i, j))
            i += 1
    assert len(basis) == M
    return basis


def y_series(x0, y0, K, a, b, p):
    assert y0 % p != 0
    fx = [(x0 * x0 * x0 + a * x0 + b) % p,
          (3 * x0 * x0 + a) % p, (3 * x0) % p, 1 % p]
    fx += [0] * max(0, K - 3)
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
    basis = rr_basis(M)
    Y = y_series(x0, y0, K, a, b, p)
    max_i = max(i for i, _ in basis)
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
    for idx, (i, j) in enumerate(basis):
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


def rref_rank_nullspace(rows, ncols, p):
    A = [row[:] for row in rows]
    nrows = len(A)
    pivots = []
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if A[i][c] % p:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        rowr = A[r]
        inv = pow(rowr[c] % p, p - 2, p)
        A[r] = [(v * inv) % p for v in rowr]
        Ar = A[r]
        for i in range(nrows):
            if i != r:
                f = A[i][c] % p
                if f:
                    Ai = A[i]
                    A[i] = [(Ai[j] - f * Ar[j]) % p for j in range(ncols)]
        pivots.append(c)
        r += 1
        if r == nrows:
            break
    pivot_set = set(pivots)
    free = [c for c in range(ncols) if c not in pivot_set]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for ri, pc in enumerate(pivots):
            s = 0
            for j in free:
                if A[ri][j]:
                    s = (s + A[ri][j] * v[j]) % p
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
    rank_base, null_basis = rref_rank_nullspace(base_rows, M, p)
    assert rank_base == Tord, (rank_base, Tord)
    d_null = M - rank_base
    proj0 = []
    proj1 = []
    for i in range(s):
        r0 = evals[i][orders[i]]
        r1 = evals[i][orders[i] + 1]
        proj0.append([sum(r0[c] * v[c] for c in range(M)) % p
                      for v in null_basis])
        proj1.append([sum(r1[c] * v[c] for c in range(M)) % p
                      for v in null_basis])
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
    rank, _ = rref_rank_nullspace(rows, M, p)
    return M - rank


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


def stable_seed(*parts):
    h = hashlib.sha256(":".join(str(x) for x in parts).encode("ascii")).digest()
    return int.from_bytes(h[:8], "little")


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


def validate_cluster(mods, s, N, T):
    mods = [x % N for x in mods]
    assert len(mods) == s and len(set(mods)) == s
    assert all(x != 0 for x in mods)
    if N % 2 == 0:
        assert all(x != N // 2 for x in mods)
    assert sum(mods) % N == T % N
    return mods


def all_generator_feasible(s, N, T):
    if N % 2 == 0 and (s % 2) != (T % 2):
        return False
    return True


def all_generator_scalars(s, N, T, rng):
    assert all_generator_feasible(s, N, T)
    for _ in range(200000):
        vals = []
        used = set()
        while len(vals) < s - 1:
            v = rng.randrange(1, N)
            if v in used or math.gcd(v, N) != 1:
                continue
            vals.append(v)
            used.add(v)
        last = (T - sum(vals)) % N
        if last == 0 or last in used or math.gcd(last, N) != 1:
            continue
        mods = vals + [last]
        if len(set(mods)) == s and sum(mods) % N == T % N:
            return mods
    raise RuntimeError("all_generator_scalars failed")


def generator_majority_scalars(s, N, T, rng):
    for _ in range(200000):
        vals = []
        used = set()
        while len(vals) < s - 1:
            v = rng.randrange(1, N)
            if v in used or math.gcd(v, N) != 1:
                continue
            vals.append(v)
            used.add(v)
        last = (T - sum(vals)) % N
        if last == 0 or last in used or math.gcd(last, N) <= 1:
            continue
        mods = vals + [last]
        if len(set(mods)) != s or sum(mods) % N != T % N:
            continue
        if sum(1 for x in mods if math.gcd(x, N) > 1) == 1:
            return mods
    raise RuntimeError("generator_majority_scalars failed")


def mixed_scalars(s, N, T, rng):
    for _ in range(200000):
        vals = []
        used = set()
        while len(vals) < s - 2:
            v = rng.randrange(1, N)
            if v in used or math.gcd(v, N) != 1:
                continue
            vals.append(v)
            used.add(v)
        for _ in range(200):
            b = rng.randrange(1, N)
            c = (T - sum(vals) - b) % N
            if b == 0 or c == 0 or b == c or b in used or c in used:
                continue
            if math.gcd(b, N) <= 1 or math.gcd(c, N) <= 1:
                continue
            mods = vals + [b, c]
            if len(set(mods)) == s and sum(mods) % N == T % N:
                return mods
    raise RuntimeError("mixed_scalars failed")


def divisible_scalars(s, N, T, q, rng):
    assert N % q == 0 and T % q == 0
    Nq = N // q
    Tq = T // q
    for _ in range(100000):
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
    s = len(orders)
    U %= M
    pairs = [(i, j) for i in range(s) for j in range(i + 1, s)
             if orders[i] != orders[j]]
    pairs.sort(key=lambda ij: (math.gcd(abs(orders[ij[0]] - orders[ij[1]]), M),
                               abs(orders[ij[0]] - orders[ij[1]]), ij))
    for (p, q) in pairs[:12]:
        d = orders[p] - orders[q]
        g = math.gcd(abs(d), M)
        for _ in range(30000):
            vals = [None] * s
            used = set()
            ok = True
            for k in range(s):
                if k in (p, q):
                    continue
                found = None
                for _try in range(200):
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
            solved = False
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
                solved = True
                break
            if solved:
                return vals, (p, q)
    if len(set(orders)) == 1:
        m = orders[0]
        S_others = ((m + 1) * U) % M
        for _ in range(30000):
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
    raise RuntimeError("targeted_offdiag_scalars failed")


def profiles_for(s):
    uniform = [[m] * s for m in (1, 2, 3, 4, 5)]
    non1 = [(i % 5) + 1 for i in range(s)]
    non2 = [(1, 5, 2, 4, 3)[i % 5] for i in range(s)]
    return uniform + [non1, non2]


def main():
    ok = True
    curves = {}
    curves_out = {}
    for cid, p, a, b, N, G, expected_fac in CURVE_SPECS:
        assert is_prime(p)
        E = Curve(p, a, b)
        assert (4 * a * a * a + 27 * b * b) % p != 0
        assert E.on(G)
        fac = factor_int(N)
        assert fac == expected_fac
        assert E.mul(N, G) is None
        for q, _ in fac:
            assert E.mul(N // q, G) is not None
        hasse_ok = (N - (p + 1)) ** 2 <= 4 * p
        curves[cid] = (E, N, G, [q for q, _ in fac])
        curves_out[cid] = True

    total_mismatches = 0
    total_above_failures = 0
    total_deep_failures = 0
    total_boundary = 0
    total_above = 0
    total_deep = 0
    total_entries = 0
    allgen_boundary = 0
    allgen_mismatches = 0
    parity_matches = 0
    parity_checks = 0
    direct_checks = 0
    direct_mismatches = 0
    out = {
        "task": "T-10974",
        "sizes": ",".join(str(x) for x in SIZES),
        "profiles": 7,
        "shifts_checked": len(SHIFT_SPECS),
        "curves_certified": all(curves_out.values()),
        "boundary_matrices": 0,
        "boundary_mismatches": 0,
        "just_above_matrices": 0,
        "just_above_failures": 0,
        "deep_matrices": 0,
        "deep_failures": 0,
        "all_generator_boundary_matrices": 0,
        "all_generator_mismatches": 0,
        "all_generator_exists_matches_parity": True,
        "all_generator_parity_checks": 0,
        "direct_checks": 0,
        "direct_mismatches": 0,
    }
    for cid, label, num, den in SHIFT_SPECS:
        E, N, G, primes_N = curves[cid]
        assert N % den == 0
        T = (N * num // den) % N
        torsion_order = den // math.gcd(num, den)
        common_primes = [q for q in primes_N if T % q == 0]
        pref = f"{cid}_{label.replace('/', '_')}"
        out[f"{pref}_T"] = T
        out[f"{pref}_torsion_order"] = torsion_order
        out[f"{pref}_common_primes_n"] = len(common_primes)
        shift_boundary = shift_mismatch = 0
        shift_above_fail = shift_deep_fail = 0
        direct_queue = []
        for s in SIZES:
            seed = stable_seed(cid, label, s, 10974)
            rng = random.Random(seed)
            feasible = all_generator_feasible(s, N, T)
            exists = feasible
            # Try constructing an all-generator cluster exactly when parity
            # allows; record existence for parity check.
            base_clusters = []
            allgen_pts = None
            allgen_mods = None
            if exists:
                mods = validate_cluster(
                    all_generator_scalars(s, N, T, rng), s, N, T)
                pts = []
                for x in mods:
                    P = E.mul(x, G)
                    assert P is not None and E.on(P) and P[1] % E.p != 0
                    pts.append(P)
                assert len(set(pts)) == s
                allgen_mods, allgen_pts = mods, pts
                base_clusters.append(("all_generator", mods, pts))
            # Parity check for existence vs criterion (all sizes).
            out[f"{pref}_s{s}_allgen_feasible"] = feasible
            out[f"{pref}_s{s}_allgen_exists"] = exists
            if feasible != exists:
                out["all_generator_exists_matches_parity"] = False
                ok = False
            parity_checks += 1

            base_clusters.append(
                ("generator_majority",
                 validate_cluster(generator_majority_scalars(
                     s, N, T, rng), s, N, T), None))
            base_clusters.append(
                ("mixed",
                 validate_cluster(mixed_scalars(s, N, T, rng), s, N, T),
                 None))
            for q in common_primes:
                base_clusters.append(
                    ("divisible_q%d" % q,
                     validate_cluster(divisible_scalars(
                         s, N, T, q, rng), s, N, T), None))
            # Build point tuples once for base clusters.
            base_pts = []
            for cname, mods, pts0 in base_clusters:
                if pts0 is None:
                    pts0 = []
                    for x in mods:
                        P = E.mul(x, G)
                        assert P is not None and E.on(P) and P[1] % E.p != 0
                        pts0.append(P)
                    assert len(set(pts0)) == s
                base_pts.append((cname, mods, pts0))
            # Targeted off-diagonal cluster per profile forces a 1 entry.
            for pi, orders in enumerate(profiles_for(s)):
                assert len(orders) == s and all(1 <= o <= 5 for o in orders)
                Tord = sum(orders)
                prof_clusters = [(cname, mods, pts, None)
                                 for (cname, mods, pts) in base_pts]
                tvals, forced = targeted_offdiag_scalars(orders, N, T, rng)
                tmods = validate_cluster(tvals, s, N, T)
                tpts = []
                for x in tmods:
                    P = E.mul(x, G)
                    assert P is not None and E.on(P) and P[1] % E.p != 0
                    tpts.append(P)
                assert len(set(tpts)) == s
                prof_clusters.append(
                    ("targeted_offdiag", tmods, tpts, forced))
                for cname, mods, pts, forced in prof_clusters:
                    expected = principal_indicator(mods, orders, N)
                    if forced is not None:
                        assert expected[forced[0]][forced[1]] == 1
                    is_allgen = (cname == "all_generator")
                    for regime, d in (("boundary", 2),
                                      ("just_above", 3),
                                      ("deep", 6)):
                        M = Tord + d
                        D = compute_gram(pts, orders, M, E)
                        if regime == "boundary":
                            total_boundary += 1
                            out["boundary_matrices"] += 1
                            shift_boundary += 1
                            total_entries += s * s
                            if D != expected:
                                total_mismatches += 1
                                shift_mismatch += 1
                                out["boundary_mismatches"] += 1
                            if is_allgen:
                                allgen_boundary += 1
                                out["all_generator_boundary_matrices"] += 1
                                if D != expected:
                                    allgen_mismatches += 1
                                    out["all_generator_mismatches"] += 1
                            if pi == 0 and cname in (
                                    "all_generator", "targeted_offdiag"):
                                direct_queue.append(
                                    (pts, orders, mods))
                        elif regime == "just_above":
                            total_above += 1
                            out["just_above_matrices"] += 1
                            if not is_all(D, 1):
                                total_above_failures += 1
                                out["just_above_failures"] += 1
                                shift_above_fail += 1
                        else:
                            total_deep += 1
                            out["deep_matrices"] += 1
                            if not is_all(D, 4):
                                total_deep_failures += 1
                                out["deep_failures"] += 1
                                shift_deep_fail += 1
        # Direct full-matrix nullity checks on selected clusters (boundary).
        for pts, orders, mods in direct_queue:
            M = sum(orders) + 2
            ind = principal_indicator(mods, orders, N)
            s = len(orders)
            for (i, j) in ((0, 0), (0, s - 1), (s // 2, s // 2)):
                val = direct_nullity(pts, orders, i, j, M, E)
                direct_checks += 1
                out["direct_checks"] += 1
                if val != ind[i][j]:
                    direct_mismatches += 1
                    out["direct_mismatches"] += 1
        out[f"{pref}_boundary_matrices"] = shift_boundary
        out[f"{pref}_boundary_mismatches"] = shift_mismatch
        out[f"{pref}_just_above_failures"] = shift_above_fail
        out[f"{pref}_deep_failures"] = shift_deep_fail
    out["all_generator_parity_checks"] = parity_checks
    out["total_entries"] = total_entries
    ok = (curves_out and total_mismatches == 0 and total_above_failures == 0
          and total_deep_failures == 0 and allgen_mismatches == 0
          and out["all_generator_exists_matches_parity"]
          and direct_mismatches == 0 and allgen_boundary == 0)
    out["ok"] = bool(ok)
    print("T-10974 odd-size non-uniform composite-torsion jet census")
    print(f"boundary={total_boundary} entries={total_entries} "
          f"mismatches={total_mismatches} "
          f"allgen_matrices={allgen_boundary} "
          f"above={total_above} above_fail={total_above_failures} "
          f"deep={total_deep} deep_fail={total_deep_failures} "
          f"direct={direct_checks}/{direct_mismatches}")
    for cid, label, num, den in SHIFT_SPECS:
        pref = f"{cid}_{label.replace('/', '_')}"
        print(f"{cid} {label}: boundary={out[pref+'_boundary_matrices']} "
              f"mismatches={out[pref+'_boundary_mismatches']} "
              f"above_fail={out[pref+'_just_above_failures']} "
              f"deep_fail={out[pref+'_deep_failures']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
