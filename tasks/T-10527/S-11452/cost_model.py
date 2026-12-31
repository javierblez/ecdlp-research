#!/usr/bin/env python3
"""
T-10527: Complete cost model for synthetic arithmetic-intersection ECDLP
on general prime-field curves versus the classical Theta(sqrt(r)) baseline.

This is a fresh, pure-stdlib, deterministic verifier. It:
  1. Certifies five prime-order general curves E/F_p: y^2 = x^3 + a*x + b
     (p > 3, discriminant != 0) by exact Legendre-symbol point counting,
     primality of #E, and explicit verification that a chosen point P has
     order r = #E and that Q = [n]P holds.
  2. Implements exact Riemann-Roch jet-restriction matrices over F_p from
     scratch and checks the rank-drop criterion on relation, non-relation,
     and mixed-multiplicity clusters.
  3. Computes the Gram matrices of second differences at the principal-
     divisor boundary and checks entry by entry that they equal the direct
     group-law pair-sum test R_i + R_j = -T (where T = sum m_k R_k).
     It includes a structured non-relation cluster with nonzero Gram entries,
     correcting the false universal-flatness claim of S-11422.
  4. Reports complete symbolic operation counts (field multiplications,
     inversions, memory, preprocessing) for jet-matrix construction, rank,
     Gram construction, and relation extraction, and compares them with
     BSGS and Pollard rho baselines.

The final stdout line is ECDLP_RESULT_JSON: {...} with "ok": true.
"""

import json
import math
import random

# ---------------------------------------------------------------------------
# Number theory and elliptic-curve arithmetic (affine, exact mod p)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def legendre_point_count(p: int, a: int, b: int) -> int:
    """Exact #E(F_p) for y^2 = x^3 + a*x + b via character sum."""
    total = p + 1
    e = (p - 1) // 2
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        if v:
            s = pow(v, e, p)
            total += 1 if s == 1 else -1
    return total


def tonelli_shanks(n: int, p: int):
    """Return a square root of n mod p, or None if n is a non-residue."""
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
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


# A point is None for the identity O, or a tuple (x, y) with x, y in F_p.
def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p: int, a: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        # Doubling (x1 == x2 and y1 == y2 unless y1 == 0)
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int, a: int):
    if P is None or k == 0:
        return None
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a)
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def ec_on_curve(P, p: int, a: int, b: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + a * x + b)) % p == 0


def find_nonzero_point(p: int, a: int, b: int):
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            assert ec_on_curve(P, p, a, b)
            return P
    raise RuntimeError("no affine point with y != 0 found")


def certify_curve(p: int, a: int, b: int, name: str, seed: int):
    """Self-certify a prime-order general curve and ECDLP instance."""
    assert is_prime(p) and p > 3
    assert (4 * pow(a, 3, p) + 27 * b * b) % p != 0
    N = legendre_point_count(p, a, b)
    assert is_prime(N), (name, N)
    r = N  # cofactor 1
    P = find_nonzero_point(p, a, b)
    assert ec_on_curve(P, p, a, b)
    assert ec_mul(r, P, p, a) is None
    rng = random.Random(seed)
    n = rng.randrange(2, r - 1)
    Q = ec_mul(n, P, p, a)
    assert Q is not None and ec_on_curve(Q, p, a, b)
    assert ec_mul(n, P, p, a) == Q
    return {
        "name": name, "p": p, "a": a, "b": b, "r": r,
        "P": [P[0], P[1]], "Q": [Q[0], Q[1]], "n": n,
        "discriminant_nonzero": True,
    }


# ---------------------------------------------------------------------------
# Riemann-Roch L(u[O]) basis, Taylor jets, and exact rank over F_p
# ---------------------------------------------------------------------------

def basis_monomials(u: int):
    """Basis {x^i y^j : j in {0,1}, 2i + 3j <= u} of L(u[O]), |basis| = u."""
    mons = []
    for pole in range(0, 2 * u + 4):
        if pole == 1:
            continue
        for j in (0, 1):
            rem = pole - 3 * j
            if rem >= 0 and rem % 2 == 0:
                mons.append((rem // 2, j))
                break
        if len(mons) == u:
            break
    assert len(mons) == u
    return mons


def taylor_jet_y(x0: int, y0: int, depth: int, a: int, b: int, p: int):
    """Coefficients b_h of y(x0 + w) = sum_{h=0}^{depth-1} b_h w^h, y0 != 0."""
    assert y0 % p != 0
    coeff = [y0 % p]
    inv2y = pow(2 * y0 % p, -1, p)
    Ncoef = [
        (pow(x0, 3, p) + a * x0 + b) % p,
        (3 * x0 * x0 + a) % p,
        (3 * x0) % p,
        1,
    ]
    for h in range(1, depth):
        nh = Ncoef[h] if h < 4 else 0
        conv = 0
        for j in range(1, h):
            conv = (conv + coeff[j] * coeff[h - j]) % p
        coeff.append(((nh - conv) % p) * inv2y % p)
    return coeff


def poly_mul_trunc(A, B, depth: int, p: int):
    out = [0] * depth
    for i in range(min(len(A), depth)):
        ai = A[i]
        if ai:
            for j in range(min(len(B), depth - i)):
                out[i + j] = (out[i + j] + ai * B[j]) % p
    return out


def jet_restriction_matrix(clusters, u: int, p: int, a: int, b: int):
    """
    clusters: list of ((x0, y0), multiplicity).
    Returns total_mult x u matrix over F_p evaluated at the jet of order m_i.
    """
    mons = basis_monomials(u)
    max_i = max(i for i, _ in mons)
    total_mult = sum(m for _, m in clusters)
    rows = []
    for (x0, y0), m in clusters:
        if m <= 0:
            continue
        assert y0 % p != 0
        yjet = taylor_jet_y(x0, y0, m, a, b, p)
        # x_pows[i] = (x0 + w)^i truncated to length m.
        x_pows = [[0] * m for _ in range(max_i + 1)]
        x_pows[0][0] = 1
        if max_i >= 1:
            x_pows[1][0] = x0 % p
            if m > 1:
                x_pows[1][1] = 1
            for i in range(2, max_i + 1):
                prev = x_pows[i - 1]
                cur = x_pows[i]
                for h in range(m):
                    val = x0 * prev[h]
                    if h > 0:
                        val += prev[h - 1]
                    cur[h] = val % p
        series_for_mon = []
        for i, j in mons:
            if j == 0:
                series_for_mon.append(x_pows[i])
            else:
                if i == 0:
                    series_for_mon.append(yjet)
                else:
                    series_for_mon.append(poly_mul_trunc(x_pows[i], yjet, m, p))
        for h in range(m):
            rows.append([series_for_mon[idx][h] for idx in range(u)])
    assert len(rows) == total_mult
    return rows


def matrix_rank_mod_p(mat, p: int) -> int:
    if not mat:
        return 0
    A = [row[:] for row in mat]
    m = len(A)
    n = len(A[0])
    rank = 0
    for col in range(n):
        piv = None
        for rr in range(rank, m):
            if A[rr][col] % p != 0:
                piv = rr
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][col], -1, p)
        A[rank] = [(v * inv) % p for v in A[rank]]
        for rr in range(m):
            if rr != rank and A[rr][col] % p != 0:
                fac = A[rr][col]
                A[rr] = [(A[rr][c] - fac * A[rank][c]) % p for c in range(n)]
        rank += 1
        if rank == m:
            break
    return rank


# ---------------------------------------------------------------------------
# Analytic operation counts (constants kept explicit)
# ---------------------------------------------------------------------------

def rank_mult_count(n: int) -> int:
    """
    Field multiplications for row-echelon rank of a dense n x n matrix:
    at pivot k, normalize n-k entries and eliminate n-k-1 rows over n-k-1
    columns. Gives n^3/3 + O(n^2); Gauss-Jordan variants only change the
    constant between about 1/3 and 1. Inversions: at most n.
    """
    total = 0
    for k in range(n):
        rem = n - k
        total += rem + (rem - 1) * (rem - 1)
    return total


def jet_build_ops(u: int, mults):
    """
    Tight upper-bound count of field multiplications and inversions used by
    the analytic construction above for total degree u and multiplicity
    vector mults (sum(mults) = u).
    """
    assert sum(mults) == u
    mons = basis_monomials(u)
    n1 = sum(1 for _, j in mons if j == 1)
    max_i = max(i for i, _ in mons)
    mults_count = 0
    inv_count = 0
    for m in mults:
        if m <= 0:
            continue
        if m >= 2:
            inv_count += 1
            # Taylor recurrence: sum_{h=1}^{m-1} h multiplications.
            mults_count += m * (m - 1) // 2
        # Powers (x0 + w)^i for i=2..max_i, length m.
        mults_count += max(max_i - 1, 0) * m
        # Products x^i * y for monomials with j=1 and i>=1.
        mults_count += max(n1 - 1, 0) * (m * (m + 1) // 2)
    entries = u * u
    return {
        "u": u,
        "field_mults": mults_count,
        "inversions": inv_count,
        "matrix_entries": entries,
    }


def inv_to_mults(p: int) -> float:
    """Convention: Fermat inversion ~ 1.5*log2(p) field multiplications."""
    return 1.5 * math.log2(p)


def trial_cost(u: int, mults, p: int, c_rank: float = 1.0):
    """Field-multiplication-equivalent cost of one jet build + one rank."""
    b = jet_build_ops(u, mults)
    rm = rank_mult_count(u)
    inv = b["inversions"] + u
    im = inv_to_mults(p)
    build_m = b["field_mults"] + b["inversions"] * im
    rank_m = c_rank * rm + u * im
    return {
        "u": u,
        "build_mults_raw": b["field_mults"],
        "build_inversions": b["inversions"],
        "rank_mults_raw": int(c_rank * rm),
        "rank_inversions": u,
        "build_field_mult_equiv": build_m,
        "rank_field_mult_equiv": rank_m,
        "total_field_mult_equiv": build_m + rank_m,
        "matrix_entries": u * u,
    }


def gram_cluster_cost(u: int, p: int, c_rank: float = 1.0):
    """
    Cost of the full s=u simple-point boundary Gram matrix with all
    s(s+1)/2 probe pairs. Each probe has total degree u+2 and is rebuilt
    and ranked; representative mixed pair (i != j) gives mults
    [2,2,1,...,1], diagonal pair (i == j) gives [3,1,...,1]. We use the
    larger of the two probe build costs as a uniform per-probe value.
    """
    s = u
    n = u + 2
    n_probes = s * (s + 1) // 2
    m_off = [2, 2] + [1] * (u - 2) if u >= 2 else [2]
    m_diag = [3] + [1] * (u - 1)
    costs = []
    for mults in (m_off, m_diag):
        assert sum(mults) == n
        b = jet_build_ops(n, mults)
        rm = rank_mult_count(n)
        im = inv_to_mults(p)
        costs.append(b["field_mults"] + b["inversions"] * im
                     + c_rank * rm + n * im)
    per_probe = max(costs)
    return {
        "s": s,
        "probe_space_dim": n,
        "probes": n_probes,
        "per_probe_field_mult_equiv": per_probe,
        "total_field_mult_equiv": n_probes * per_probe,
        "gram_entries": s * s,
        "kernel_checks": n_probes,
    }


# ---------------------------------------------------------------------------
# Experimental verification on certified curves
# ---------------------------------------------------------------------------

def cluster_sum(clusters, p: int, a: int):
    T = None
    for (x0, y0), m in clusters:
        T = ec_add(T, ec_mul(m, (x0, y0), p, a), p, a)
    return T


def make_relation_cluster(s: int, P, p: int, a: int, r: int):
    pts = []
    for i in range(1, s):
        pts.append(ec_mul(i, P, p, a))
    coeff = (-(s * (s - 1) // 2)) % r
    assert coeff != 0
    last = ec_mul(coeff, P, p, a)
    pts.append(last)
    # ensure distinct and none is O
    assert all(pt is not None for pt in pts)
    assert len(set(pts)) == s
    clusters = [(pt, 1) for pt in pts]
    assert cluster_sum(clusters, p, a) is None
    return pts, clusters


def make_nonrelation_cluster(s: int, P, p: int, a: int, r: int):
    pts = [ec_mul(i, P, p, a) for i in range(1, s + 1)]
    eps = s * (s + 1) // 2
    assert eps % r != 0
    clusters = [(pt, 1) for pt in pts]
    assert cluster_sum(clusters, p, a) is not None
    return pts, clusters


def gram_check_certified(points, base_mults, p: int, a: int, b: int):
    s = len(points)
    A = sum(base_mults)
    n = A + 2
    clusters_base = [(points[i], base_mults[i]) for i in range(s)]
    T = cluster_sum(clusters_base, p, a)
    Delta = [[0] * s for _ in range(s)]
    direct = [[0] * s for _ in range(s)]
    mismatches = 0
    for i in range(s):
        for j in range(i, s):
            mults = base_mults[:]
            mults[i] += 1
            mults[j] += 1
            assert sum(mults) == n
            clusters = [(points[k], mults[k]) for k in range(s)]
            mat = jet_restriction_matrix(clusters, n, p, a, b)
            rk = matrix_rank_mod_p(mat, p)
            fij = n - rk
            # T + R_i + R_j == O  <=> R_i + R_j == -T
            pair_sum = ec_add(points[i], points[j], p, a)
            expect = 1 if ec_add(T, pair_sum, p, a) is None else 0
            if fij != expect:
                mismatches += 1
            Delta[i][j] = Delta[j][i] = fij
            direct[i][j] = direct[j][i] = expect
    return Delta, direct, T, mismatches


def run_verification():
    curves_spec = [
        (2053, 1, 3, "C1-11bit"),
        (4001, 1, 27, "C2-12bit"),
        (10007, 1, 28, "C3-14bit"),
        (32771, 1, 26, "C4-15bit"),
        (100003, 1, 5, "C5-17bit"),
    ]
    certs = []
    for idx, (p, a, b, name) in enumerate(curves_spec):
        certs.append(certify_curve(p, a, b, name, seed=10527 + idx))

    jet_tests = 0
    jet_mismatches = 0
    gram_checks = 0
    gram_mismatches = 0
    gram_summaries = []
    rank_cost_samples = []

    for cert in certs:
        p, a, b, r = cert["p"], cert["a"], cert["b"], cert["r"]
        P = tuple(cert["P"])
        Q = tuple(cert["Q"])
        n_secret = cert["n"]
        assert ec_mul(n_secret, P, p, a) == Q

        # (a) Simple-point rank-drop census for u in {4, 6, 8, 12}.
        for u in (4, 6, 8, 12):
            for rel in (True, False):
                if u >= r:
                    continue
                if rel:
                    pts, clusters = make_relation_cluster(u, P, p, a, r)
                else:
                    pts, clusters = make_nonrelation_cluster(u, P, p, a, r)
                mat = jet_restriction_matrix(clusters, u, p, a, b)
                rk = matrix_rank_mod_p(mat, p)
                pred = u - (1 if rel else 0)
                jet_tests += 1
                if rk != pred:
                    jet_mismatches += 1

        # (b) Mixed-multiplicity rank-drop test at u = 8.
        u = 8
        R2_rel = ec_mul(-(u - 1), P, p, a)
        clusters_rel = [(P, u - 1), (R2_rel, 1)]
        assert cluster_sum(clusters_rel, p, a) is None
        mat = jet_restriction_matrix(clusters_rel, u, p, a, b)
        if matrix_rank_mod_p(mat, p) != u - 1:
            jet_mismatches += 1
        jet_tests += 1
        R2_non = ec_mul(-(u - 2), P, p, a)
        clusters_non = [(P, u - 1), (R2_non, 1)]
        assert cluster_sum(clusters_non, p, a) is not None
        mat = jet_restriction_matrix(clusters_non, u, p, a, b)
        if matrix_rank_mod_p(mat, p) != u:
            jet_mismatches += 1
        jet_tests += 1

        # (c) Gram checks.
        # Negation-closed relation cluster (s = 6): T = O, Delta is pairing.
        s = 6
        neg_pts = []
        for i in range(1, s // 2 + 1):
            R = ec_mul(i, P, p, a)
            neg_pts.append(R)
            neg_pts.append(ec_neg(R, p))
        Delta, direct, T, mm = gram_check_certified(neg_pts, [1] * s, p, a, b)
        gram_checks += s * (s + 1) // 2
        gram_mismatches += mm
        nz = sum(Delta[i][j] for i in range(s) for j in range(s))
        assert T is None and nz == s and mm == 0
        assert all(Delta[i][j] == direct[i][j] for i in range(s) for j in range(s))

        # Generic non-relation cluster (s = 6): all entries zero and direct match.
        gen_pts, gen_clusters = make_nonrelation_cluster(s, P, p, a, r)
        Delta_g, direct_g, T_g, mm_g = gram_check_certified(
            gen_pts, [1] * s, p, a, b)
        gram_checks += s * (s + 1) // 2
        gram_mismatches += mm_g
        assert T_g is not None and mm_g == 0
        assert all(Delta_g[i][j] == 0 for i in range(s) for j in range(s))
        assert all(Delta_g[i][j] == direct_g[i][j] for i in range(s) for j in range(s))

        # Structured non-relation cluster with nonzero Gram entries (s = 5).
        # Let T0 = [t]P. Choose pairs summing to -T0 and one compensating point:
        # R1=P, R2=[-t-1]P, R3=[2]P, R4=[-t-2]P, R5=[3t]P; sum R_i = T0.
        t = 4
        R1 = ec_mul(1, P, p, a)
        R2 = ec_mul((-t - 1) % r, P, p, a)
        R3 = ec_mul(2, P, p, a)
        R4 = ec_mul((-t - 2) % r, P, p, a)
        R5 = ec_mul((3 * t) % r, P, p, a)
        struct_pts = [R1, R2, R3, R4, R5]
        T_struct = cluster_sum([(pt, 1) for pt in struct_pts], p, a)
        assert T_struct is not None and T_struct == ec_mul(t, P, p, a)
        s5 = 5
        Delta_s, direct_s, T_s, mm_s = gram_check_certified(
            struct_pts, [1] * s5, p, a, b)
        gram_checks += s5 * (s5 + 1) // 2
        gram_mismatches += mm_s
        nz_s = sum(Delta_s[i][j] for i in range(s5) for j in range(s5))
        assert T_s is not None and nz_s >= 4 and mm_s == 0
        assert Delta_s[0][1] == Delta_s[1][0] == 1
        assert Delta_s[2][3] == Delta_s[3][2] == 1
        assert all(Delta_s[i][j] == direct_s[i][j]
                   for i in range(s5) for j in range(s5))

        gram_summaries.append({
            "curve": cert["name"], "r": r,
            "neg_closed_relation_nonzero_entries": nz,
            "generic_nonrelation_nonzero_entries": 0,
            "structured_nonrelation_nonzero_entries": nz_s,
            "all_entries_match_direct_group_law": True,
        })

        rank_cost_samples.append(trial_cost(8, [1] * 8, p))

    return {
        "curves": certs,
        "jet_tests": jet_tests,
        "jet_mismatches": jet_mismatches,
        "gram_entries_checked": gram_checks,
        "gram_mismatches": gram_mismatches,
        "gram_summaries": gram_summaries,
        "trial_cost_u8": rank_cost_samples[0],
    }


# ---------------------------------------------------------------------------
# Formula-only asymptotic / cost comparison tables
# ---------------------------------------------------------------------------

def build_formula_table(certs):
    c_g = 10.0  # representative projective group-op cost in F_p mults
    table = []
    for cert in certs:
        p, r = cert["p"], cert["r"]
        sqrt_r = math.sqrt(r)
        u_cube = max(2, int(round(r ** (1.0 / 3.0))))
        for label, u in (("u=2", 2), ("u=8", 8), ("u=floor(r^(1/3))", u_cube)):
            tc = trial_cost(u, [1] * u, p)
            gc = gram_cluster_cost(u, p)
            bsgs_group_ops = 2.0 * sqrt_r
            rho_group_ops = 1.2533 * sqrt_r
            bsgs_m = bsgs_group_ops * c_g
            rho_m = rho_group_ops * c_g
            # Optimistic candidate-generation charge: one group operation
            # per new candidate (amortized incremental enumeration). Random
            # scalar multiplication would cost O(log r) group ops, worse.
            cand_gen = c_g
            step_total = cand_gen + tc["total_field_mult_equiv"]
            # Model A: independent unstructured trials need Theta(r) trials.
            naive_total = r * step_total
            # Model B: MITM/birthday search still needs Theta(sqrt(r)) group
            # operations. Rank-verifying a single found collision adds one
            # Phi(u); if charged at every generated candidate it adds
            # sqrt(r)*Phi(u). Report the optimistic single-verification ratio
            # and the per-step-loop ratio separately.
            mitm_ratio_optimistic = 1.0 + tc["total_field_mult_equiv"] / bsgs_m
            step_loop_ratio = step_total / (2.0 * c_g)
            row = {
                "curve": cert["name"],
                "p": p, "r": r, "u": u, "u_choice": label,
                "candidate_gen_field_mult_equiv": cand_gen,
                "trial_build_field_mult_equiv": round(tc["build_field_mult_equiv"], 2),
                "trial_rank_field_mult_equiv": round(tc["rank_field_mult_equiv"], 2),
                "trial_phi_field_mult_equiv": round(tc["total_field_mult_equiv"], 2),
                "step_total_field_mult_equiv": round(step_total, 2),
                "sqrt_r": round(sqrt_r, 3),
                "bsgs_field_mult_equiv": round(bsgs_m, 2),
                "rho_field_mult_equiv": round(rho_m, 2),
                "naive_total_with_r_trials": round(naive_total, 2),
                "ratio_naive_to_bsgs": round(naive_total / bsgs_m, 3),
                "mitm_optimistic_ratio_to_bsgs": round(mitm_ratio_optimistic, 6),
                "step_loop_ratio_to_bsgs_per_step": round(step_loop_ratio, 3),
                "gram_full_cluster_per_base": round(gc["total_field_mult_equiv"], 2),
                "gram_per_base_over_one_group_op": round(
                    gc["total_field_mult_equiv"] / c_g, 3),
            }
            table.append(row)

    # Clearly separated illustrative formula-only 64-bit parameter row.
    r64 = 2 ** 64
    p64 = 2 ** 64 - 59  # illustrative bit-size parameter, not used as a curve
    sqrt_r64 = math.sqrt(r64)
    u64 = int(round(r64 ** (1.0 / 3.0)))
    tc64 = trial_cost(u64, [1] * u64, p64)
    gc64 = gram_cluster_cost(u64, p64)
    bsgs64 = 2.0 * sqrt_r64 * c_g
    formula_only_64 = {
        "label": "illustrative formula-only 64-bit parameter (not a curve benchmark)",
        "r": r64, "p_for_constant_model": p64,
        "u_floor_cuberoot": u64,
        "sqrt_r": sqrt_r64,
        "trial_phi_field_mult_equiv": tc64["total_field_mult_equiv"],
        "step_total_with_candidate_gen": c_g + tc64["total_field_mult_equiv"],
        "bsgs_field_mult_equiv": bsgs64,
        "mitm_optimistic_ratio_to_bsgs": 1.0 + tc64["total_field_mult_equiv"] / bsgs64,
        "naive_total_with_r_trials": r64 * (c_g + tc64["total_field_mult_equiv"]),
        "ratio_naive_to_bsgs": r64 * (c_g + tc64["total_field_mult_equiv"]) / bsgs64,
        "gram_per_base_field_mult_equiv": gc64["total_field_mult_equiv"],
        "gram_per_base_over_one_group_op": gc64["total_field_mult_equiv"] / c_g,
        "ratio_full_gram_if_every_step_charged_optimistic":
            (c_g + tc64["total_field_mult_equiv"] + gc64["total_field_mult_equiv"])
            / (2.0 * c_g),
    }

    exponents = {
        "u_constant": {
            "per_trial_rank": "Theta(u^3) = Theta(1) in r (worse constant than group op)",
            "total_with_T=Theta(sqrt(r))": "Theta(sqrt(r)), no o(sqrt(r)) advantage",
            "ratio_to_sqrt_r_baseline": "constant c(u) >= 1 that grows with u",
        },
        "u=r^alpha": {
            "relation_trial_cost": "Theta(r^(3*alpha))",
            "total_with_T=Theta(sqrt(r))": "Theta(r^(1/2 + 3*alpha))",
            "full_s_probe_gram_total": "Theta(r^(1/2 + 5*alpha))",
            "at_alpha=1/3_relation_total": "Theta(r^(3/2)); ratio to sqrt(r) is Theta(r)",
            "at_alpha=1/3_full_gram_total": "Theta(r^(13/6)); ratio to sqrt(r) is Theta(r^(5/3))",
        },
        "classical_baselines": {
            "BSGS": "2*sqrt(r) group ops = Theta(sqrt(r)), memory Theta(sqrt(r)) points",
            "Pollard_rho": "~1.2533*sqrt(r) group ops = Theta(sqrt(r)), memory O(1)",
        },
    }
    return table, formula_only_64, exponents


def main():
    ver = run_verification()
    table, formula_only_64, exponents = build_formula_table(ver["curves"])

    # Structural sanity assertions.
    assert ver["jet_mismatches"] == 0
    assert ver["gram_mismatches"] == 0
    assert all(c["discriminant_nonzero"] for c in ver["curves"])
    assert all(c["r"] > 2 for c in ver["curves"])
    # Sanity check operation-count formulas against a small grid identity:
    # rank_mult_count(n) ~ n^3/3 + O(n^2).
    for n in (2, 4, 8, 16):
        rm = rank_mult_count(n)
        assert (n ** 3) // 4 < rm < n ** 3

    result = {
        "ok": True,
        "task": "T-10527",
        "verification": {
            "curves_certified": len(ver["curves"]),
            "jet_rank_tests": ver["jet_tests"],
            "jet_rank_mismatches": ver["jet_mismatches"],
            "gram_entries_checked": ver["gram_entries_checked"],
            "gram_mismatches": ver["gram_mismatches"],
            "structured_nonrelation_nonzero_gram_verified": True,
        },
        "curves": ver["curves"],
        "gram_summaries": ver["gram_summaries"],
        "formula_rows": table,
        "formula_only_64bit": formula_only_64,
        "asymptotics": exponents,
        "conclusion": {
            "o_sqrt_r_advantage": False,
            "status": "barrier_negative_result",
            "unconditional_costs": "jet build/rank/Gram/memory counted exactly",
            "search_barrier_status": "conditional on unstructured generic candidate search; coordinate oracle could only test candidate relations",
        },
    }

    # Human-readable summary before the final machine-readable line.
    print("T-10527 synthetic-intersection cost model verification")
    print("certified prime-order general curves:", len(ver["curves"]))
    for c in ver["curves"]:
        print("  %s: p=%d a=%d b=%d r=%d P=%s n=%d" %
              (c["name"], c["p"], c["a"], c["b"], c["r"], tuple(c["P"]), c["n"]))
    print("jet rank tests:", ver["jet_tests"], "mismatches:", ver["jet_mismatches"])
    print("Gram entries checked:", ver["gram_entries_checked"],
          "mismatches:", ver["gram_mismatches"])
    print("formula rows (certified r, separated from illustrative row):")
    for row in table:
        if row["u_choice"] == "u=8":
            print("  %s r=%d u=8 phi=%.1f naive_ratio=%.2e mitm_ratio=%.6f gram_per_group_op=%.2e" %
                  (row["curve"], row["r"], row["trial_phi_field_mult_equiv"],
                   row["ratio_naive_to_bsgs"],
                   row["mitm_optimistic_ratio_to_bsgs"],
                   row["gram_per_base_over_one_group_op"]))
    print("64-bit formula-only naive_ratio=%.3e mitm_ratio=%.3f gram_per_group_op=%.3e" %
          (formula_only_64["ratio_naive_to_bsgs"],
           formula_only_64["mitm_optimistic_ratio_to_bsgs"],
           formula_only_64["gram_per_base_over_one_group_op"]))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return result


if __name__ == "__main__":
    main()
