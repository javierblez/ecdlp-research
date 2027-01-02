#!/usr/bin/env python3
"""T-11243: Larger-scale leaf-peeling and residual 2-core nullspace census
for internal 3-relation matrices.

Pure stdlib deterministic verifier. Certifies the same six explicit
prime-order curves as T-11012/T-11204, constructs interval-x F_x,
slope-pencil F_yx, and 100 SHA-256-seeded controls per curve using
T-11204-fu1 seeds (612 bases total), counts unordered collinear x-triples
and signed 3-relation rows over F_r, then iteratively peels degree-1
columns with their unique incident row and newly isolated columns,
recording P, I, K_core, M_core, R_core. Verifies rank(A)=P+R_core and tests
R_core=K_core-1 on every nonempty core. For every residual core exception
computes an exact F_r kernel basis, counts full-support vs proper-support
basis vectors, reports minimum kernel support, and tests the proper-support
explanation. Also verifies true normalized log vectors lie in every matrix
kernel (and every exception core kernel) by scalar multiplication and BSGS.
Process exits 0 with ok:true after completing all checks; the hypothesis
verdict is reported separately.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
import random

CURVES = [
    (2003, 1, 20, 2083, 68),
    (4001, 1, 27, 4019, 95),
    (6007, 1, 38, 6073, 116),
    (8009, 1, 77, 7919, 133),
    (10007, 1, 28, 9851, 148),
    (15013, 1, 35, 15073, 184),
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


def mod_sqrt(n, p):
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
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    rr = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        rr = rr * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return rr


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    if k < 0:
        k = -k
        P = ec_neg(P, p)
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        k >>= 1
    return R


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def all_x_coords(p, a, b):
    xs = []
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if mod_sqrt(rhs, p) is not None:
            xs.append(x)
    return xs


def build_Fx(curve):
    p, a, b, r, K = curve
    out = []
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if mod_sqrt(rhs, p) is not None:
            out.append(x)
            if len(out) == K:
                break
    return out


def build_Fyx(curve):
    p, a, b, r, K = curve
    cands = []
    for x in range(1, p):
        rhs = (x * x % p * x + a * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is None:
            continue
        invx = pow(x, -1, p)
        s1 = y * invx % p
        s2 = (-y) * invx % p
        cands.append((min(s1, s2), x))
    cands.sort(key=lambda t: (t[0], t[1]))
    return [x for _, x in cands[:K]]


def build_controls(curve, all_x):
    p, a, b, r, K = curve
    out = []
    for c in range(100):
        seed_str = f"T-11204-fu1|p={p}|a={a}|b={b}|r={r}|K={K}|control={c}"
        seed = hashlib.sha256(seed_str.encode()).digest()
        rng = random.Random(int.from_bytes(seed, "big"))
        out.append(rng.sample(all_x, K))
    return out


def canonical_points(xs, p, a, b):
    pts = []
    for x in xs:
        y = mod_sqrt((x * x % p * x + a * x + b) % p, p)
        pts.append((x, min(y, (-y) % p)))
    return pts


def find_relations(xs, points, p, a):
    """Enumerate all unordered pairs and both sum/difference targets.

    Returns (rows, pair_hits, degenerate_hits, triple_count).
    Each hit with k distinct from i,j is a pair-hit on an unordered
    collinear x-triple; every triple must be hit by its 3 unordered pairs.
    """
    x_to_idx = {x: i for i, x in enumerate(xs)}
    rows_by_triple = {}
    hits_by_triple = {}
    pair_hits = 0
    degenerate_hits = 0
    K = len(xs)
    for i in range(K):
        Pi = points[i]
        for j in range(i + 1, K):
            Pj = points[j]
            # Test Splus = Pi + Pj and Sminus = Pi - Pj.
            for S, ci, cj in (
                    (ec_add(Pi, Pj, p, a), 1, 1),
                    (ec_add(Pi, ec_neg(Pj, p), p, a), 1, -1)):
                if S is None:
                    continue
                k = x_to_idx.get(S[0])
                if k is None:
                    continue
                if k == i or k == j:
                    degenerate_hits += 1
                    continue
                pair_hits += 1
                if S == points[k]:
                    ck = -1
                else:
                    # S must be the negation of the canonical point at x_k.
                    assert S == ec_neg(points[k], p)
                    ck = 1
                key = tuple(sorted((i, j, k)))
                hits_by_triple[key] = hits_by_triple.get(key, 0) + 1
                if key not in rows_by_triple:
                    rows_by_triple[key] = (i, ci, j, cj, k, ck)
    rows = list(rows_by_triple.values())
    all_three_hits = all(c == 3 for c in hits_by_triple.values())
    return (rows, pair_hits, degenerate_hits, len(rows_by_triple),
            all_three_hits)


def sparse_echelon(rows, r):
    basis = {}
    for (i, si, j, sj, k, sk) in rows:
        row = {}
        for col, val in ((i, si), (j, sj), (k, sk)):
            nv = (row.get(col, 0) + val) % r
            if nv:
                row[col] = nv
            elif col in row:
                del row[col]
        while row:
            c = min(row)
            val = row[c]
            piv = basis.get(c)
            if piv is None:
                inv = pow(val, -1, r)
                for col in list(row):
                    row[col] = row[col] * inv % r
                basis[c] = row
                break
            f = val
            for col, v2 in piv.items():
                nv = (row.get(col, 0) - f * v2) % r
                if nv:
                    row[col] = nv
                elif col in row:
                    del row[col]
    return basis


def kernel_vector(basis, active_cols, r):
    free = [c for c in active_cols if c not in basis]
    if len(free) != 1:
        return None, free
    v = {c: 0 for c in active_cols}
    f = free[0]
    v[f] = 1
    for pcol in sorted(basis.keys(), reverse=True):
        row = basis[pcol]
        s = 0
        for col, val in row.items():
            if col != pcol and v.get(col, 0):
                s = (s + val * v[col]) % r
        v[pcol] = (-s) % r
    return v, free


class BSGSBase:
    def __init__(self, base, r, p, a):
        self.base = base
        self.r = r
        self.p = p
        self.a = a
        m = math.isqrt(r)
        if m * m < r:
            m += 1
        self.m = m
        table = {}
        cur = None
        for j in range(m):
            if cur not in table:
                table[cur] = j
            if j + 1 < m:
                cur = ec_add(cur, base, p, a)
        self.table = table
        self.factor = ec_neg(ec_mul(m, base, p, a), p)

    def dlog(self, target):
        gamma = target
        for i in range(self.m + 1):
            j = self.table.get(gamma)
            if j is not None:
                return (i * self.m + j) % self.r
            gamma = ec_add(gamma, self.factor, self.p, self.a)
        return None


def verify_kernel_vec(active_cols, points, v, r, p, a):
    """Exact check: normalize d_base=1 and verify [d_j]P_base = P_j."""
    base_pos = None
    for idx, col in enumerate(active_cols):
        if v[col] % r:
            base_pos = idx
            break
    if base_pos is None:
        return True, True
    base_col = active_cols[base_pos]
    inv = pow(v[base_col], -1, r)
    d = {col: v[col] * inv % r for col in active_cols}
    P_base = points[base_col]
    scalar_ok = True
    for col in active_cols:
        Pj = points[col]
        if ec_mul(d[col], P_base, p, a) != Pj:
            scalar_ok = False
    bsgs_ok = True
    solver = BSGSBase(P_base, r, p, a)
    for col in active_cols:
        Pj = points[col]
        dl = solver.dlog(Pj)
        if dl is None or dl != d[col]:
            bsgs_ok = False
    return scalar_ok, bsgs_ok


def true_kernel_vector(active_cols, points, r, p, a):
    """Construct normalized true-log vector for active points and verify
    exact scalar multiplication and BSGS consistency."""
    base_col = active_cols[0]
    P_base = points[base_col]
    solver = BSGSBase(P_base, r, p, a)
    d = {}
    scalar_ok = True
    bsgs_ok = True
    for col in active_cols:
        Pj = points[col]
        dl = solver.dlog(Pj)
        if dl is None:
            bsgs_ok = False
            scalar_ok = False
            d[col] = 0
            continue
        d[col] = dl
        if ec_mul(dl, P_base, p, a) != Pj:
            scalar_ok = False
    if d.get(base_col, 0) != 1:
        # Normalization at base point should return 1 from BSGS.
        bsgs_ok = False
    return d, scalar_ok, bsgs_ok


def peel_matrix(rows, active, r):
    cols = set(active)
    rem_rows = list(range(len(rows)))
    peeled_rows = 0
    isolated_cols = 0
    while True:
        deg = {c: 0 for c in cols}
        for ri in rem_rows:
            row = rows[ri]
            for c in (row[0], row[2], row[4]):
                if c in cols:
                    deg[c] += 1
        iso = [c for c in sorted(cols) if deg[c] == 0]
        if iso:
            for c in iso:
                cols.remove(c)
            isolated_cols += len(iso)
            continue
        leaves = [c for c in sorted(cols) if deg[c] == 1]
        if leaves:
            c = leaves[0]
            ri_hit = None
            for ri in rem_rows:
                row = rows[ri]
                if c in (row[0], row[2], row[4]):
                    ri_hit = ri
                    break
            rem_rows.remove(ri_hit)
            cols.remove(c)
            peeled_rows += 1
            continue
        break
    core_cols = sorted(cols)
    core_rows = [rows[ri] for ri in rem_rows]
    core_rank = len(sparse_echelon(core_rows, r)) if core_rows else 0
    return peeled_rows, isolated_cols, core_cols, core_rows, core_rank


def dense_nullspace_sparse(rows, cols, r):
    """Exact RREF kernel basis of the sparse 3-relation matrix restricted
    to the given ordered column list, over F_r."""
    n = len(cols)
    idx = {c: i for i, c in enumerate(cols)}
    A = []
    for row in rows:
        vec = [0] * n
        for c, coef in ((row[0], row[1]), (row[2], row[3]),
                        (row[4], row[5])):
            if c in idx:
                vec[idx[c]] = (vec[idx[c]] + coef) % r
        A.append(vec)
    m = len(A)
    pivots = []
    rr = 0
    for col in range(n):
        p0 = None
        for i in range(rr, m):
            if A[i][col] % r:
                p0 = i
                break
        if p0 is None:
            continue
        A[rr], A[p0] = A[p0], A[rr]
        invp = pow(A[rr][col], r - 2, r)
        A[rr] = [(x * invp) % r for x in A[rr]]
        for i in range(m):
            if i != rr and A[i][col] % r:
                f = A[i][col]
                A[i] = [(A[i][j] - f * A[rr][j]) % r for j in range(n)]
        pivots.append(col)
        rr += 1
        if rr == m:
            break
    pivset = set(pivots)
    free = [c for c in range(n) if c not in pivset]
    basis = []
    for f in free:
        v = [0] * n
        v[f] = 1
        for i, pcol in enumerate(pivots):
            v[pcol] = (-A[i][f]) % r
        basis.append(v)
    return basis


def core_kernel_stats(core_rows, core_cols, r):
    """Return (basis, dim_ok, kernel_failures, full_count, proper_count,
    min_support, max_support) for the residual core matrix."""
    basis = dense_nullspace_sparse(core_rows, core_cols, r)
    idx = {c: i for i, c in enumerate(core_cols)}
    kernel_failures = 0
    for v in basis:
        for row in core_rows:
            val = 0
            for c, coef in ((row[0], row[1]), (row[2], row[3]),
                            (row[4], row[5])):
                if c in idx:
                    val += coef * v[idx[c]]
            if val % r != 0:
                kernel_failures += 1
    supports = [sum(1 for x in v if x % r) for v in basis]
    full_count = sum(1 for s in supports if s == len(core_cols))
    proper_count = sum(1 for s in supports
                       if 0 < s < len(core_cols))
    min_support = min(supports) if supports else 0
    max_support = max(supports) if supports else 0
    return (basis, kernel_failures, full_count, proper_count,
            min_support, max_support)


def main():
    out = {
        "task": "T-11243",
        "curves_checked": len(CURVES),
        "structured_bases": 12,
        "control_bases": 600,
        "total_bases": 0,
        "all_curves_certified": True,
        "relation_pair_hits_equal_3_triples": True,
        "total_pair_hits": 0,
        "total_deduplicated_triples": 0,
        "total_degenerate_pair_hits": 0,
        "rank_expected_count": 0,
        "rank_kp_minus_1_ok_count": 0,
        "rank_below_kp_minus_1_count": 0,
        "peeling_decomposition_ok_count": 0,
        "core_rank_kp_minus_1_ok_count": 0,
        "core_exception_count": 0,
        "peeling_formula_matches_rank_count": 0,
        "nonempty_core_count": 0,
        "empty_core_count": 0,
        "total_peeled_rows": 0,
        "total_isolated_columns": 0,
        "rank_ok_kernel_checked_count": 0,
        "rank_ok_kernel_scalar_ok_count": 0,
        "rank_ok_kernel_bsgs_ok_count": 0,
        "rank_ok_kernel_failures": 0,
        "true_log_kernel_checked_count": 0,
        "true_log_in_kernel_count": 0,
        "true_log_scalar_ok_count": 0,
        "true_log_bsgs_ok_count": 0,
        "all_peeling_decomposition_ok": True,
        "core_nullspace_checked_count": 0,
        "core_nullspace_dim_ok_count": 0,
        "core_nullspace_kernel_failures": 0,
        "core_kernel_basis_vectors_total": 0,
        "core_kernel_full_support_vectors_total": 0,
        "core_kernel_proper_support_vectors_total": 0,
        "core_exceptions_with_proper_support": 0,
        "core_true_log_checked_count": 0,
        "core_true_log_in_kernel_count": 0,
        "min_core_kernel_support": 0,
        "max_core_kernel_support": 0,
    }
    below_counterexamples = []
    core_exceptions = []
    for (p, a, b, r, K) in CURVES:
        cert = (is_prime(p) and is_prime(r) and r != p
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and point_count(p, a, b) == r)
        if not cert:
            out["all_curves_certified"] = False
        out[f"p{p}_certified"] = bool(cert)
        all_x = all_x_coords(p, a, b)
        bases = [("F_x", build_Fx((p, a, b, r, K))),
                 ("F_yx", build_Fyx((p, a, b, r, K)))]
        for c, xs in enumerate(build_controls((p, a, b, r, K), all_x)):
            bases.append((f"control_{c}", xs))
        curve_rank_ok = 0
        curve_ce = 0
        curve_core_exc = 0
        for btype, xs in bases:
            out["total_bases"] += 1
            points = canonical_points(xs, p, a, b)
            (rows, pair_hits, degenerate_hits, triple_count,
             all_three_hits) = find_relations(xs, points, p, a)
            M = len(rows)
            out["total_pair_hits"] += pair_hits
            out["total_deduplicated_triples"] += triple_count
            out["total_degenerate_pair_hits"] += degenerate_hits
            if (M != triple_count or pair_hits != 3 * triple_count
                    or not all_three_hits):
                out["relation_pair_hits_equal_3_triples"] = False
            active = sorted({col for row in rows
                             for col in (row[0], row[2], row[4])})
            Kp = len(active)
            basis = sparse_echelon(rows, r)
            rank = len(basis)
            P, I, core_cols, core_rows, Rcore = peel_matrix(rows, active, r)
            Kcore = len(core_cols)
            Mcore = len(core_rows)
            out["total_peeled_rows"] += P
            out["total_isolated_columns"] += I
            if Kcore > 0:
                out["nonempty_core_count"] += 1
            else:
                out["empty_core_count"] += 1
            decomposition_ok = (rank == P + Rcore)
            if decomposition_ok:
                out["peeling_decomposition_ok_count"] += 1
            else:
                out["all_peeling_decomposition_ok"] = False
            core_exception_flag = False
            core_law_ok = (Kcore == 0 and Rcore == 0) or (
                Kcore > 0 and Rcore == Kcore - 1)
            if core_law_ok:
                out["core_rank_kp_minus_1_ok_count"] += 1
            else:
                core_exception_flag = True
                out["core_exception_count"] += 1
                curve_core_exc += 1
                out["core_nullspace_checked_count"] += 1
                if Kcore > 0:
                    (core_basis, core_kfail, core_full, core_proper,
                     core_min_supp, core_max_supp) = core_kernel_stats(
                        core_rows, core_cols, r)
                else:
                    core_basis = []
                    core_kfail = core_full = core_proper = 0
                    core_min_supp = core_max_supp = 0
                core_dim = len(core_basis)
                if core_dim == Kcore - Rcore:
                    out["core_nullspace_dim_ok_count"] += 1
                out["core_nullspace_kernel_failures"] += core_kfail
                out["core_kernel_basis_vectors_total"] += len(core_basis)
                out["core_kernel_full_support_vectors_total"] += core_full
                out["core_kernel_proper_support_vectors_total"] += core_proper
                has_proper = core_proper > 0
                if has_proper:
                    out["core_exceptions_with_proper_support"] += 1
                if out["core_exception_count"] == 1:
                    out["min_core_kernel_support"] = core_min_supp
                    out["max_core_kernel_support"] = core_max_supp
                else:
                    out["min_core_kernel_support"] = min(
                        out["min_core_kernel_support"], core_min_supp)
                    out["max_core_kernel_support"] = max(
                        out["max_core_kernel_support"], core_max_supp)
                core_exceptions.append(
                    f"{btype}@p={p},K={K},M={M},K'={Kp},rank={rank},"
                    f"P={P},I={I},Kcore={Kcore},Mcore={Mcore},"
                    f"Rcore={Rcore},expected_core={Kcore - 1 if Kcore > 0 else 0},"
                    f"kdim_core={core_dim},basis_full={core_full},"
                    f"basis_proper={core_proper},"
                    f"min_kernel_support={core_min_supp},"
                    f"proper_support_exists={has_proper}")
            pred_rank = (P + (Kcore - 1 if Kcore > 0 else 0))
            if rank == pred_rank:
                out["peeling_formula_matches_rank_count"] += 1
            if Kp == 0:
                expected = 0
                rank_ok = True
                kernel_dim = 0
            else:
                expected = Kp - 1
                rank_ok = (rank == expected)
                kernel_dim = Kp - rank
                # For every nonempty restricted matrix, verify the true
                # normalized log vector is in the kernel by direct scalar
                # multiplication and independent BSGS.
                true_d, true_scalar_ok, true_bsgs_ok = true_kernel_vector(
                    active, points, r, p, a)
                out["true_log_kernel_checked_count"] += 1
                if true_scalar_ok:
                    out["true_log_scalar_ok_count"] += 1
                if true_bsgs_ok:
                    out["true_log_bsgs_ok_count"] += 1
                in_kernel = all(
                    sum(ci * true_d[col] for col, ci in
                        ((row[0], row[1]), (row[2], row[3]), (row[4], row[5])))
                    % r == 0 for row in rows)
                if in_kernel:
                    out["true_log_in_kernel_count"] += 1
                if core_exception_flag:
                    out["core_true_log_checked_count"] += 1
                    core_in_kernel = all(
                        sum(ci * true_d[col] for col, ci in
                            ((row[0], row[1]), (row[2], row[3]),
                             (row[4], row[5]))) % r == 0
                        for row in core_rows)
                    if core_in_kernel:
                        out["core_true_log_in_kernel_count"] += 1
                if rank_ok:
                    v, free = kernel_vector(basis, active, r)
                    if v is None:
                        scalar_ok = bsgs_ok = False
                    else:
                        scalar_ok, bsgs_ok = verify_kernel_vec(
                            active, points, v, r, p, a)
                    out["rank_ok_kernel_checked_count"] += 1
                    if scalar_ok:
                        out["rank_ok_kernel_scalar_ok_count"] += 1
                    if bsgs_ok:
                        out["rank_ok_kernel_bsgs_ok_count"] += 1
                    if not (scalar_ok and bsgs_ok):
                        out["rank_ok_kernel_failures"] += 1
            out["rank_expected_count"] += 1
            if rank_ok:
                out["rank_kp_minus_1_ok_count"] += 1
                curve_rank_ok += 1
            else:
                out["rank_below_kp_minus_1_count"] += 1
                curve_ce += 1
                below_counterexamples.append(
                    f"{btype}@p={p},K={K},M={M},K'={Kp},rank={rank},"
                    f"expected={expected},kdim={kernel_dim},"
                    f"P={P},I={I},Kcore={Kcore},Rcore={Rcore}")
        out[f"p{p}_rank_ok_kp_minus_1"] = curve_rank_ok
        out[f"p{p}_rank_below_kp_minus_1"] = curve_ce
        out[f"p{p}_core_exceptions"] = curve_core_exc
    out["rank_below_kp_minus_1_examples"] = "; ".join(below_counterexamples)
    out["core_exceptions"] = "; ".join(core_exceptions)
    out["core_rank_formula_holds_all"] = (out["core_exception_count"] == 0)
    out["all_core_exceptions_have_proper_support"] = (
        out["core_exceptions_with_proper_support"] ==
        out["core_exception_count"])
    out["all_core_nullspace_checks_ok"] = bool(
        out["core_nullspace_checked_count"] == out["core_exception_count"]
        and out["core_nullspace_dim_ok_count"] ==
            out["core_nullspace_checked_count"]
        and out["core_nullspace_kernel_failures"] == 0
        and out["core_true_log_checked_count"] ==
            out["core_exception_count"]
        and out["core_true_log_in_kernel_count"] ==
            out["core_true_log_checked_count"])
    out["peeling_formula_matches_rank_all"] = (
        out["peeling_formula_matches_rank_count"] == out["total_bases"])
    out["all_rank_ok_kernel_checks_ok"] = (
        out["rank_ok_kernel_failures"] == 0)
    out["all_true_log_kernel_checks_ok"] = (
        out["true_log_in_kernel_count"] ==
            out["true_log_kernel_checked_count"]
        and out["true_log_scalar_ok_count"] ==
            out["true_log_kernel_checked_count"]
        and out["true_log_bsgs_ok_count"] ==
            out["true_log_kernel_checked_count"])
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["total_bases"] == 612
        and out["relation_pair_hits_equal_3_triples"]
        and out["all_peeling_decomposition_ok"]
        and out["all_rank_ok_kernel_checks_ok"]
        and out["all_true_log_kernel_checks_ok"]
        and out["all_core_nullspace_checks_ok"])
    out["verdict"] = (
        "supports" if out["all_core_exceptions_have_proper_support"]
        else "refutes")
    print("T-11243 larger-scale leaf-peeling / 2-core nullspace census")
    print(f"curves_certified={out['all_curves_certified']} "
          f"bases={out['total_bases']} "
          f"rank_kp_minus_1={out['rank_kp_minus_1_ok_count']}/612 "
          f"below_kp_minus_1={out['rank_below_kp_minus_1_count']} "
          f"pair_hits={out['total_pair_hits']} "
          f"triples={out['total_deduplicated_triples']} "
          f"deg_hits={out['total_degenerate_pair_hits']} "
          f"peeling_decomp_ok={out['peeling_decomposition_ok_count']} "
          f"core_ok={out['core_rank_kp_minus_1_ok_count']}/612 "
          f"core_exceptions={out['core_exception_count']} "
          f"proper_support_exc={out['core_exceptions_with_proper_support']} "
          f"nullspace_ok={out['all_core_nullspace_checks_ok']} "
          f"true_log_in_kernel={out['true_log_in_kernel_count']}/"
          f"{out['true_log_kernel_checked_count']} "
          f"verdict={out['verdict']}")
    for ex in core_exceptions:
        print("CORE_EXCEPTION:", ex)
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
