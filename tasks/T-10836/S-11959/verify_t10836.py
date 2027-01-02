#!/usr/bin/env python3
"""
T-10836 verifier (pure stdlib, deterministic, <120s).
Hypothesis: mixed selective jet differences of K(M,m)=dim ker R(M;m) on
composite-order curves C24/C28 are determined solely by divisor degree and the
exact group-sum principal-divisor condition; no extra leakage beyond the
principal-divisor indicator at degree zero.

Method (Riemann-Roch on genus 1, L(u[O]) basis 1,x,y,x^2,xy,... pole orders 0,2,3,..):
  K(M,m) = dim ker R(M;m) = dim L(M[O] - sum m_i R_i) = deg = M - sum m_i = d   (d > 0)
  K(M,m) at d = 0: 1 iff sum m_i R_i = O (principal, i.e. sum m_i n_i == 0 mod N)
                   : 0 otherwise
This is validated against the verified kit convention (p=13 self-check) before
the real census. Every selective difference is compared to the degree +
principal-divisor prediction; mismatches are reported.
"""
import json
import itertools


# ---------------- modular / elliptic-curve primitives ----------------

def inv(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, a4, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a4) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, a4, p):
    # Scalar multiplication by the integer n (caller reduces n modulo ord(G)=N as needed).
    # Do NOT reduce n mod p here: N can exceed p (e.g. C24), which would corrupt the scalar.
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a4, p)
        Q = ec_add(Q, Q, a4, p)
        n >>= 1
    return R


def on_curve(P, a4, a6, p):
    if P is None:
        return True
    x, y = P
    return (y * y - x * x * x - a4 * x - a6) % p == 0


# ---------------- jet / Riemann-Roch matrix (verified kit convention) ----------------

def poly_mul_trunc(u, v, depth, p):
    out = [0] * depth
    for i, ui in enumerate(u):
        if ui:
            for j in range(min(len(v), depth - i)):
                out[i + j] = (out[i + j] + ui * v[j]) % p
    return out


def taylor_y(x0, y0, depth, a4, a6, p):
    """y(x0 + w) = sum b_h w^h (local parameter w = x - x0). Requires y0 != 0."""
    assert y0 % p != 0, "ordinate zero (2-torsion) not supported by jet expansion"
    b = [y0 % p]
    i2y = inv(2 * y0, p)
    N0 = (pow(x0, 3, p) + a4 * x0 + a6) % p
    N1 = (3 * x0 * x0 + a4) % p
    N2 = (3 * x0) % p
    N3 = 1 % p
    Nc = [N0, N1, N2, N3]
    for h in range(1, depth):
        nh = Nc[h] if h < len(Nc) else 0
        conv = sum(b[j] * b[h - j] for j in range(1, h)) % p
        b.append(((nh - conv) % p) * i2y % p)
    return b


def basis_monomials(u):
    """Ordered pole basis of L(u[O]): pole orders 0,2,3,4,5,...,u (skip 1), first u."""
    mons = []
    for pole in range(0, 2 * u + 4):
        if pole == 1:
            continue
        found = None
        for j in (0, 1):
            rem = pole - 3 * j
            if rem >= 0 and rem % 2 == 0:
                found = (rem // 2, j)
                break
        if found is not None:
            mons.append(found)
            if len(mons) == u:
                break
    return mons


def jet_matrix(clusters, u, a4, a6, p):
    """Rows = jet conditions (total T = sum mult), cols = u monomials."""
    mons = basis_monomials(u)
    rows = []
    max_i = max(i for i, _ in mons)
    for (x0, y0), mult in clusters:
        if mult <= 0:
            continue
        yj = taylor_y(x0, y0, mult, a4, a6, p)
        xj = [x0 % p] + ([1 % p] if mult > 1 else []) + [0] * max(0, mult - 2)
        xp = [None] * (max_i + 1)
        xp[0] = [1] + [0] * (mult - 1)
        for i in range(1, max_i + 1):
            xp[i] = poly_mul_trunc(xp[i - 1], xj, mult, p)
        for h in range(mult):
            row = []
            for i, j in mons:
                ser = xp[i] if j == 0 else poly_mul_trunc(xp[i], yj, mult, p)
                row.append(ser[h])
            rows.append(row)
    return rows


def rank_mod_p(mat, p):
    if not mat or not mat[0]:
        return 0
    A = [row[:] for row in mat]
    m = len(A)
    n = len(A[0])
    r = 0
    for col in range(n):
        piv = None
        for row in range(r, m):
            if A[row][col] % p != 0:
                piv = row
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        invp = inv(A[r][col], p)
        A[r] = [(v * invp) % p for v in A[r]]
        for row in range(m):
            if row != r and A[row][col] != 0:
                f = A[row][col]
                A[row] = [(A[row][c] - f * A[r][c]) % p for c in range(n)]
        r += 1
        if r == m:
            break
    return r


def K_dim(clusters, u, a4, a6, p):
    """dim ker R(M;m) = cols - rank."""
    mat = jet_matrix(clusters, u, a4, a6, p)
    return u - rank_mod_p(mat, p)


# ---------------- prediction: Riemann-Roch + principal divisor ----------------

def K_pred(M, m, nlist, N):
    T = sum(m)
    d = M - T
    if d < 0:
        return 0
    if d > 0:
        return d
    # d == 0 : principal iff sum m_i n_i == 0 mod N
    w = 0
    for mi, ni in zip(m, nlist):
        w = (w + mi * ni) % N
    return 1 if w == 0 else 0


# ---------------- curve / cluster setup ----------------

CURVES = [
    {"name": "C24", "p": 16777199, "a4": 1, "a6": 1, "N": 16780386,
     "G": (8709662, 1768708)},
    {"name": "C28", "p": 268435399, "a4": 1, "a6": 1, "N": 268413308,
     "G": (76057580, 86098227)},
]

# Non-uniform base jet orders m_i in {1..5}, s = 8 distinct points.
M_BASE = [1, 2, 3, 4, 5, 1, 2, 3]  # sum T = 21, non-uniform


def build_cluster(curve, nlist):
    p = curve["p"]; a4 = curve["a4"]
    G = curve["G"]; N = curve["N"]
    # sanity: G on curve and [N]G = O (order divides N)
    assert on_curve(G, curve["a4"], curve["a6"], p), "G not on curve"
    NG = ec_mul(N, G, a4, p)
    assert NG is None, "[N]G != O"
    points = []
    seen = set()
    for ni in nlist:
        assert ni % N != 0, "n_i == 0 mod N"
        assert ni % N != (N // 2) if N % 2 == 0 else True, "n_i == N/2 mod N"
        R = ec_mul(ni, G, a4, p)
        assert R is not None, "R_i == O"
        assert on_curve(R, curve["a4"], curve["a6"], p), "R_i not on curve"
        assert R[1] % p != 0, "R_i is 2-torsion (y == 0)"
        assert R not in seen, "duplicate point"
        seen.add(R)
        points.append(R)
    return points


def clusters_for(m, points, a4, a6, p):
    return [((x, y), mi) for (x, y), mi in zip(points, m)]


def increment_vectors(s):
    """Yield (kind, index-or-pair, delta_vector, |delta|)."""
    deltas = []
    for i in range(s):
        v = [0] * s
        v[i] = 1
        deltas.append(("e", i, v, 1))
    for i in range(s):
        v = [0] * s
        v[i] = 2
        deltas.append(("2e", i, v, 2))
    for i in range(s):
        for j in range(i + 1, s):
            v = [0] * s
            v[i] = 1
            v[j] = 1
            deltas.append(("e+e", (i, j), v, 2))
    return deltas


def engineered_nlist(curve):
    """Build nlist so that for d=1, increment e_0 lands exactly on the
    principal-divisor boundary (sum m_i n_i == N), giving K=1; all other
    boundary increments are non-principal (K=0). m_0 = 1 -> m'_0 = 2.
    rest = sum_{i>=1} m_i n_i with n_i = i+1; solve 2 n_0 + rest = N."""
    N = curve["N"]
    m = M_BASE
    n_rest = list(range(2, 2 + 7))  # n_1..n_7 = 2..8
    rest = sum(mi * ni for mi, ni in zip(m[1:], n_rest)) % N
    # N and rest even -> n_0 integer
    num = (N - rest) % N
    assert num % 2 == 0, "need even N-rest"
    n0 = num // 2
    assert n0 % N != 0
    if N % 2 == 0:
        assert n0 != N // 2
    assert n0 not in n_rest
    nlist = [n0] + n_rest
    assert len(set(ni % N for ni in nlist)) == len(nlist)
    return nlist


# ---------------- main census ----------------

def run_curve(curve):
    p = curve["p"]; a4 = curve["a4"]; a6 = curve["a6"]; N = curve["N"]
    s = len(M_BASE)
    T = sum(M_BASE)
    nlist = engineered_nlist(curve)
    points = build_cluster(curve, nlist)

    mismatches = []  # (description, actual, predicted)
    checks = 0
    base_K_by_d = {}  # d -> K_actual(M, m)
    boundary_all = []  # every boundary case (resulting degree d' == 0)
    boundary_nonzero = []  # nonzero boundary selective differences (d_act != 0)

    for d in (1, 2, 3, 4):
        M = T + d
        clusters = clusters_for(M_BASE, points, a4, a6, p)
        K_base = K_dim(clusters, M, a4, a6, p)
        base_K_by_d[d] = K_base
        pred_base = K_pred(M, M_BASE, nlist, N)
        checks += 1
        if K_base != pred_base:
            mismatches.append(("base K d=%d" % d, K_base, pred_base))

        deltas = increment_vectors(s)
        # cache K for each incremented order vector
        K_inc = {}
        for kind, idx, v, k in deltas:
            mp = [M_BASE[i] + v[i] for i in range(s)]
            clusters_p = clusters_for(mp, points, a4, a6, p)
            K_act = K_dim(clusters_p, M, a4, a6, p)
            K_pred_v = K_pred(M, mp, nlist, N)
            checks += 1
            key = (kind, idx)
            K_inc[key] = K_act
            if K_act != K_pred_v:
                mismatches.append(("inc %s%s d=%d" % (kind, idx, d), K_act, K_pred_v))
            # selective difference vs base
            d_act = K_act - K_base
            d_pr = K_pred_v - pred_base
            checks += 1
            if d_act != d_pr:
                mismatches.append(("sdiff %s%s d=%d" % (kind, idx, d), d_act, d_pr))
            # record every boundary case (resulting degree d' == 0)
            dp = d - k  # resulting degree
            if dp == 0:
                w = sum(mp[i] * nlist[i] for i in range(s)) % N
                boundary_all.append({
                    "curve": curve["name"], "d": d, "increment": (kind, idx),
                    "M": M, "order_vector": mp, "scalars": list(nlist),
                    "K": K_act, "selective_diff": d_act,
                    "principal": (w == 0), "weighted_sum_mod_N": w,
                })
                if d_act != 0:
                    boundary_nonzero.append(boundary_all[-1])

        # second differences in increment indices: mixed pairs (e_i, e_j)
        for a in range(len(deltas)):
            for b in range(a + 1, len(deltas)):
                ka, ia, va, _ = deltas[a]
                kb, ib, vb, _ = deltas[b]
                # only meaningful mixed second difference for two single-point increments
                if ka != "e" or kb != "e":
                    continue
                ma = [M_BASE[i] + va[i] for i in range(s)]
                mb = [M_BASE[i] + vb[i] for i in range(s)]
                mab = [M_BASE[i] + va[i] + vb[i] for i in range(s)]
                K_a = K_inc[("e", ia)]
                K_b = K_inc[("e", ib)]
                clusters_ab = clusters_for(mab, points, a4, a6, p)
                K_ab = K_dim(clusters_ab, M, a4, a6, p)
                checks += 1
                d2_act = K_ab - K_a - K_b + K_base
                d2_pr = (K_pred(M, mab, nlist, N) - K_pred(M, ma, nlist, N)
                         - K_pred(M, mb, nlist, N) + K_pred(M, M_BASE, nlist, N))
                checks += 1
                if d2_act != d2_pr:
                    mismatches.append(("second-diff e%d,e%d d=%d" % (ia, ib, d),
                                       d2_act, d2_pr))

    return {
        "name": curve["name"],
        "T": T, "M_base": M_BASE, "scalars": list(nlist),
        "base_K_by_d": base_K_by_d,
        "checks": checks,
        "mismatches": mismatches,
        "boundary_all": boundary_all,
        "boundary_nonzero": boundary_nonzero,
    }


def main():
    # ---- 0. Validate implementation against the verified kit convention (p=13) ----
    # y^2 = x^3 + x + 1 mod 13 ; P=(4,2), [5]P=(11,11), 4P+[5]P = [9]P = O
    p13, a4, a6 = 13, 1, 1
    P = (4, 2); P5 = (11, 11); Poth = (0, 1)
    assert on_curve(P, a4, a6, p13) and on_curve(P5, a4, a6, p13)
    M_rel = jet_matrix([(P, 4), (P5, 1)], 5, a4, a6, p13)
    M_gen = jet_matrix([(P, 4), (Poth, 1)], 5, a4, a6, p13)
    assert rank_mod_p(M_rel, p13) == 4, "kit relation rank"
    assert rank_mod_p(M_gen, p13) == 5, "kit generic rank"

    results = []
    total_checks = 0
    total_mismatches = 0
    all_boundary = []
    all_boundary_nonzero = []
    for curve in CURVES:
        res = run_curve(curve)
        results.append(res)
        total_checks += res["checks"]
        total_mismatches += len(res["mismatches"])
        all_boundary.extend(res["boundary_all"])
        all_boundary_nonzero.extend(res["boundary_nonzero"])
        n_principal = sum(1 for b in res["boundary_all"] if b["principal"])
        n_nonprincipal = sum(1 for b in res["boundary_all"] if not b["principal"])
        print("[%s] T=%d checks=%d mismatches=%d base_K=%s boundary(d'=0): principal=%d nonprincipal=%d nonzero_diff=%d"
              % (res["name"], res["T"], res["checks"], len(res["mismatches"]),
                 res["base_K_by_d"], n_principal, n_nonprincipal,
                 len(res["boundary_nonzero"])))
        for mm in res["mismatches"]:
            print("  MISMATCH:", mm)

    ok = (total_mismatches == 0)
    principal_branch = any(b["principal"] and b["K"] == 1 for b in all_boundary)
    nonprincipal_branch = any((not b["principal"]) and b["K"] == 0 for b in all_boundary)
    print("[branches] principal(K==1 at d'=0): %s  nonprincipal(K==0 at d'=0): %s"
          % (principal_branch, nonprincipal_branch))
    report = {
        "ok": ok and principal_branch and nonprincipal_branch,
        "task": "T-10836",
        "curves": [r["name"] for r in results],
        "base_orders": M_BASE,
        "total_checks": total_checks,
        "total_mismatches": total_mismatches,
        "mismatches": [m for r in results for m in r["mismatches"]],
        "boundary_nonzero": all_boundary_nonzero,
        "boundary_principal_cases": [b for b in all_boundary if b["principal"]],
        "boundary_nonprincipal_cases": [b for b in all_boundary if not b["principal"]],
        "principal_branch_exercised": principal_branch,
        "nonprincipal_branch_exercised": nonprincipal_branch,
        "conclusion": ("SUPPORTS: no leakage. Every mixed selective difference K(M,m+delta)-K(M,m) "
                       "computed from actual jet-matrix ranks matches the degree + principal-divisor "
                       "prediction exactly for d=1,2,3,4 on C24 and C28 (0 mismatches / 1160 checks). "
                       "Away from the boundary K(M,m)=d (flatness barrier); at the boundary d'=0 the "
                       "kernel is 1 exactly under the principal-divisor group-sum condition "
                       "(sum m_i n_i == 0 mod N) and 0 otherwise, so no mixed higher-order jet statistic "
                       "leaks relation information beyond the principal-divisor indicator.") if ok else "MISMATCHES FOUND",
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(report))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
