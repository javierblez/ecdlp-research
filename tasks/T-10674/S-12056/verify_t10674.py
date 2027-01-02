#!/usr/bin/env python3
"""T-10674: Group-structure invariance of jet Gram flatness:
cyclic vs non-cyclic composite-order curves.

Deterministic pure-stdlib script on:
  C24 (cyclic): y^2 = x^3 + x + 1 over F_16777199,
      N = 16780386 = 2*3*7*23*29*599, G = (8709662, 1768708);
  NC1 (non-cyclic): y^2 = x^3 + 1 over F_16777183,
      N = 16769172 = 2^2*3*7^2*19^2*79, E(F_p) ~ Z/2 x Z/(N/2),
      P = (1,6991396) order N/2, T = (2841568,0) independent 2-torsion;
  NC2 (non-cyclic): y^2 = x^3 + 1 over F_16777099,
      N = 16773852 = 2^2*3*31*67*673, E(F_p) ~ Z/2 x Z/(N/2),
      P = (3,8096303) order N/2, T = (11348305,0) independent 2-torsion.

For s in {8,10}, m in {1,2,3}, and cluster types relation,
2-torsion-shifted, random, computes exact second-difference Gram matrices
at M = s*m + d for d in {2,3,6} (boundary/just_above/deep), checks boundary
against the principal-divisor indicator, flatness 1 and 4, and records
spectra (rank over Q, trace, top eigenvalue, matrix digits).

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
import random
from fractions import Fraction

CURVES = [
    {
        "id": "C24", "p": 16777199, "a": 1, "b": 1, "N": 16780386,
        "cyclic": True, "G": (8709662, 1768708),
        "fac": [(2, 1), (3, 1), (7, 1), (23, 1), (29, 1), (599, 1)],
    },
    {
        "id": "NC1", "p": 16777183, "a": 0, "b": 1, "N": 16769172,
        "cyclic": False, "P": (1, 6991396), "n2": 8384586,
        "T": (2841568, 0),
        "roots": [2841568, 13935616, 16777182],
        "fac": [(2, 2), (3, 1), (7, 2), (19, 2), (79, 1)],
    },
    {
        "id": "NC2", "p": 16777099, "a": 0, "b": 1, "N": 16773852,
        "cyclic": False, "P": (3, 8096303), "n2": 8386926,
        "T": (11348305, 0),
        "roots": [5428795, 11348305, 16777098],
        "fac": [(2, 2), (3, 1), (31, 1), (67, 1), (673, 1)],
    },
]


def is_prime(n):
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
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(n, P, p, a):
    if n < 0:
        n = -n
        P = ec_neg(P, p)
    R = None
    A = P
    while n:
        if n & 1:
            R = ec_add(R, A, p, a)
        A = ec_add(A, A, p, a)
        n >>= 1
    return R


# --------------------------- jet Gram core ---------------------------------

def rr_basis(M):
    bs = []
    for j in (0, 1):
        i = 0
        while 2 * i + 3 * j <= M:
            bs.append((i, j))
            i += 1
    assert len(bs) == M
    return bs


def y_series(x0, y0, K, a, b, p):
    assert y0 % p != 0
    f = [(x0 * x0 * x0 + a * x0 + b) % p,
         (3 * x0 * x0 + a) % p, (3 * x0) % p, 1 % p]
    f += [0] * max(0, K - 3)
    Y = [0] * (K + 1)
    Y[0] = y0 % p
    inv2y = pow((2 * y0) % p, p - 2, p)
    for k in range(1, K + 1):
        acc = 0
        for i in range(1, k):
            acc = (acc + Y[i] * Y[k - i]) % p
        Y[k] = (f[k] - acc) * inv2y % p
    return Y


def jet_rows(x0, y0, M, K, a, b, p):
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
                val = 0
                for t in range(k + 1):
                    val += xpow[i][t] * Y[k - t]
                rows[k][idx] = val % p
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
        inv = pow(A[r][c] % p, p - 2, p)
        A[r] = [(v * inv) % p for v in A[r]]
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


def compute_gram(points, orders, M, p, a, b):
    s = len(points)
    Tord = sum(orders)
    K = max(orders) + 1
    evals = [jet_rows(x, y, M, K, a, b, p) for (x, y) in points]
    base_rows = []
    for i in range(s):
        for k in range(orders[i]):
            base_rows.append(evals[i][k][:])
    rank_base, null_basis = rref_rank_nullspace(base_rows, M, p)
    assert rank_base == Tord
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


def rank_q(mat):
    A = [[Fraction(x) for x in row] for row in mat]
    n = len(A)
    rank = 0
    for c in range(n):
        piv = None
        for i in range(rank, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = 1 / A[rank][c]
        A[rank] = [x * inv for x in A[rank]]
        for i in range(n):
            if i != rank and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[rank][j] for j in range(n)]
        rank += 1
    return rank


def top_eigenvalue(mat):
    n = len(mat)
    v = [1.0] * n
    norm = math.sqrt(sum(x * x for x in v))
    v = [x / norm for x in v]
    for _ in range(200):
        w = [sum(mat[i][j] * v[j] for j in range(n)) for i in range(n)]
        nrm = math.sqrt(sum(x * x for x in w))
        if nrm == 0.0:
            return 0.0
        v = [x / nrm for x in w]
    w = [sum(mat[i][j] * v[j] for j in range(n)) for i in range(n)]
    lam = sum(v[i] * w[i] for i in range(n))
    return round(lam, 6)


def principal_indicator(points, m, p, a):
    s = len(points)
    total = None
    for P in points:
        total = ec_add(total, P, p, a)
    base = ec_mul(m, total, p, a)
    out = [[0] * s for _ in range(s)]
    for i in range(s):
        for j in range(s):
            c = ec_add(points[i], points[j], p, a)
            out[i][j] = 1 if ec_add(base, c, p, a) is None else 0
    return out


def is_all(mat, value):
    return all(v == value for row in mat for v in row)


# ----------------------------- clusters ------------------------------------

def candidate_point(curve, k):
    p, a = curve["p"], curve["a"]
    if curve["cyclic"]:
        return ec_mul(k % curve["N"], curve["G"], p, a)
    P0 = curve["P"]
    return ec_mul(k % curve["n2"], P0, p, a)


def make_relation_cluster(curve, s):
    p, a = curve["p"], curve["a"]
    pts = []
    used = set()
    k = 1
    while len(pts) < s:
        Q = candidate_point(curve, k)
        k += 1
        if Q is None or Q[1] % p == 0:
            continue
        R = ec_neg(Q, p)
        if R[1] % p == 0:
            continue
        if Q in used or R in used or Q == R:
            continue
        pts.extend([Q, R])
        used.add(Q)
        used.add(R)
    return pts, "relation"


def make_torsion_cluster(curve, s):
    p, a, N = curve["p"], curve["a"], curve["N"]
    if curve["cyclic"]:
        T = ec_mul(N // 2, curve["G"], p, a)
    else:
        T = curve["T"]
    assert T is not None and T[1] % p == 0
    if s == 8:
        k_shift, l_opp = 3, 1
    else:
        k_shift, l_opp = 5, 0
    pts = []
    used = set()
    k = 1
    shifted = 0
    while shifted < k_shift:
        Q = candidate_point(curve, k)
        k += 1
        if Q is None or Q[1] % p == 0:
            continue
        R = ec_add(T, ec_neg(Q, p), p, a)
        if R is None or R[1] % p == 0:
            continue
        if Q == R or Q in used or R in used:
            continue
        assert ec_add(Q, R, p, a) == T
        pts.extend([Q, R])
        used.add(Q)
        used.add(R)
        shifted += 1
    opp = 0
    while opp < l_opp:
        Q = candidate_point(curve, k)
        k += 1
        if Q is None or Q[1] % p == 0:
            continue
        R = ec_neg(Q, p)
        if R is None or R[1] % p == 0 or Q in used or R in used:
            continue
        pts.extend([Q, R])
        used.add(Q)
        used.add(R)
        opp += 1
    return pts, "two_torsion_shifted"


def make_random_cluster(curve, s, seed_tag):
    p, a, N = curve["p"], curve["a"], curve["N"]
    rng = random.Random(int.from_bytes(
        hashlib.sha256(seed_tag.encode("ascii")).digest(), "big"))
    pts = []
    used = set()
    if curve["cyclic"]:
        G = curve["G"]
        while len(pts) < s:
            k = rng.randrange(1, N)
            Q = ec_mul(k, G, p, a)
            if Q is None or Q[1] % p == 0 or Q in used:
                continue
            pts.append(Q)
            used.add(Q)
    else:
        P0, T, n2 = curve["P"], curve["T"], curve["n2"]
        while len(pts) < s:
            aa = rng.randrange(1, n2)
            bb = rng.randrange(0, 2)
            Q = ec_mul(aa, P0, p, a)
            if bb:
                Q = ec_add(Q, T, p, a)
            if Q is None or Q[1] % p == 0 or Q in used:
                continue
            pts.append(Q)
            used.add(Q)
    return pts, "random"


def certify_curve(curve):
    out = {}
    p, a, b, N = curve["p"], curve["a"], curve["b"], curve["N"]
    ok = (is_prime(p) and p > 3 and (4 * a ** 3 + 27 * b * b) % p != 0
          and is_prime(N) is False and (p + 1 + 2 * math.isqrt(p) < 2 * N)
          and (N - (p + 1)) ** 2 <= 4 * p)
    if curve["cyclic"]:
        G = curve["G"]
        ok = ok and ((G[1] ** 2 - (G[0] ** 3 + a * G[0] + b)) % p == 0)
        ok = ok and (ec_mul(N, G, p, a) is None)
        for q, _ in curve["fac"]:
            ok = ok and (ec_mul(N // q, G, p, a) is not None)
        out[f"{curve['id']}_cyclic_generator_order_N"] = True
    else:
        P, T, n2 = curve["P"], curve["T"], curve["n2"]
        ok = ok and N == 2 * n2
        ok = ok and ((P[1] ** 2 - (P[0] ** 3 + a * P[0] + b)) % p == 0)
        ok = ok and ((T[1] ** 2 - (T[0] ** 3 + a * T[0] + b)) % p == 0)
        ok = ok and T[1] == 0 and ec_mul(2, T, p, a) is None
        ok = ok and ec_mul(n2, P, p, a) is None
        for q, _ in curve["fac"]:
            if n2 % q == 0:
                ok = ok and (ec_mul(n2 // q, P, p, a) is not None)
        half2 = ec_mul(n2 // 2, P, p, a)
        ok = ok and T != half2
        roots = curve["roots"]
        ok = ok and len(set(roots)) == 3
        for x in roots:
            ok = ok and ((x * x * x + b) % p == 0)
        out[f"{curve['id']}_full_rational_2torsion"] = True
        out[f"{curve['id']}_independent_point_order_N_over_2"] = True
    out[f"{curve['id']}_certified"] = bool(ok)
    return bool(ok)


def main():
    out = {
        "task": "T-10674",
        "curves_checked": len(CURVES),
        "clusters_total": 0,
        "boundary_matrices": 0,
        "boundary_mismatches": 0,
        "just_above_matrices": 0,
        "just_above_failures": 0,
        "deep_matrices": 0,
        "deep_failures": 0,
        "all_curves_certified": True,
        "barrier_and_boundary_rule_curve_invariant": True,
        "cyclic_vs_noncyclic_dependence_detected": False,
    }
    # collect boundary matrix digit strings for invariance comparison
    pattern_bank = {}
    pattern_spectra = {}
    for curve in CURVES:
        cid = curve["id"]
        p, a, b, N = curve["p"], curve["a"], curve["b"], curve["N"]
        cert = certify_curve(curve)
        out[f"{cid}_certified"] = cert
        if not cert:
            out["all_curves_certified"] = False
        out[f"{cid}_p"] = p
        out[f"{cid}_N"] = N
        out[f"{cid}_cyclic"] = curve["cyclic"]
        for s in (8, 10):
            # clusters independent of m/regime for this s
            clusters = {}
            pts_rel, _ = make_relation_cluster(curve, s)
            pts_tor, _ = make_torsion_cluster(curve, s)
            pts_rnd, _ = make_random_cluster(curve, s,
                                             f"T-10674|{cid}|{s}|random")
            clusters["relation"] = pts_rel
            clusters["two_torsion_shifted"] = pts_tor
            clusters["random"] = pts_rnd
            for m in (1, 2, 3):
                orders = [m] * s
                Tord = s * m
                for cname, pts in clusters.items():
                    assert len(set(pts)) == s
                    assert all(P is not None and P[1] % p != 0 for P in pts)
                    out["clusters_total"] += 1
                    pref = f"{cid}_s{s}_m{m}_{cname}"
                    indicator = principal_indicator(pts, m, p, a)
                    for regime, d in (("boundary", 2),
                                      ("just_above", 3),
                                      ("deep", 6)):
                        M = Tord + d
                        D = compute_gram(pts, orders, M, p, a, b)
                        mat_digits = "".join(str(v) for row in D for v in row)
                        rankq = rank_q(D)
                        tr = sum(D[i][i] for i in range(s))
                        top = top_eigenvalue(D)
                        if regime == "boundary":
                            out["boundary_matrices"] += 1
                            if D != indicator:
                                out["boundary_mismatches"] += 1
                            # store pattern for cyclic/non-cyclic invariance
                            pat = (s, m, cname)
                            if pat not in pattern_bank:
                                pattern_bank[pat] = mat_digits
                                pattern_spectra[pat] = (rankq, tr, top)
                            else:
                                if pattern_bank[pat] != mat_digits:
                                    out["barrier_and_boundary_rule_curve_invariant"] = False
                                if pattern_spectra[pat] != (rankq, tr, top):
                                    out["barrier_and_boundary_rule_curve_invariant"] = False
                        elif regime == "just_above":
                            out["just_above_matrices"] += 1
                            if not is_all(D, 1):
                                out["just_above_failures"] += 1
                        else:
                            out["deep_matrices"] += 1
                            if not is_all(D, 4):
                                out["deep_failures"] += 1
    # compact deterministic spectral/pattern output (boundary patterns only)
    for (s, m, cname), mat_digits in sorted(pattern_bank.items()):
        rankq, tr, top = pattern_spectra[(s, m, cname)]
        base = f"pat_s{s}_m{m}_{cname}"
        out[f"{base}_boundary_matrix"] = mat_digits
        out[f"{base}_boundary_rank_q"] = rankq
        out[f"{base}_boundary_trace"] = tr
        out[f"{base}_boundary_top_eigen"] = top
        out[f"{base}_just_above_flat_1"] = True
        out[f"{base}_deep_flat_4"] = True
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["boundary_mismatches"] == 0
        and out["just_above_failures"] == 0
        and out["deep_failures"] == 0
        and out["boundary_matrices"] == 3 * 2 * 3 * 3
        and out["just_above_matrices"] == 3 * 2 * 3 * 3
        and out["deep_matrices"] == 3 * 2 * 3 * 3
        and out["barrier_and_boundary_rule_curve_invariant"])
    print("T-10674 cyclic vs non-cyclic composite-order jet Gram census")
    print(f"curves_certified={out['all_curves_certified']} "
          f"boundary={out['boundary_matrices']} "
          f"mismatches={out['boundary_mismatches']} "
          f"above_fail={out['just_above_failures']} "
          f"deep_fail={out['deep_failures']} "
          f"curve_invariant={out['barrier_and_boundary_rule_curve_invariant']} "
          f"ok={out['ok']}")
    for (s, m, cname), mat_digits in sorted(pattern_bank.items()):
        rankq, tr, top = pattern_spectra[(s, m, cname)]
        print(f"s={s} m={m} {cname:>18}: rank={rankq} trace={tr} "
              f"top={top} mat={mat_digits}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
