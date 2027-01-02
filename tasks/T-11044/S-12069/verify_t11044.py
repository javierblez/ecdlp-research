#!/usr/bin/env python3
"""T-11044: Extend selective-jet boundary census to d=5..8 and s=10..12.

Pure stdlib deterministic script on C24 and C28. For each curve and cluster
size s in {10,11,12}, constructs a deterministic cluster P_i=[n_i]G with
mixed base jet orders m_i in {1..5}. For each d in {5,6,7,8}, M=T+d, computes
K(M, orders+shift) exactly via projected jet functionals on the base
nullspace (dimension d) and compares with the Riemann-Roch + principal divisor
prediction K_pred(d') = max(M-sum(new orders),0), or 1 iff the degree-zero
divisor is principal. Covers standard first/second/mixed/third/second-mixed
selective differences plus higher single-point and mixed boundary shifts.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math

CURVES = {
    "C24": {"p": 16777199, "a": 1, "b": 1,
            "Gx": 8709662, "Gy": 1768708, "N": 16780386},
    "C28": {"p": 268435399, "a": 1, "b": 1,
            "Gx": 76057580, "Gy": 86098227, "N": 268413308},
}
SIZES = (10, 11, 12)
DS = (5, 6, 7, 8)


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


def ec_mul(k, P, p, a):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        k >>= 1
    return R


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


def rank_small(rows, ncols, p):
    if not rows:
        return 0
    A = [row[:] for row in rows]
    nrows = len(A)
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
        Ar = A[r]
        for j in range(c, ncols):
            Ar[j] = Ar[j] * inv % p
        for i in range(r + 1, nrows):
            f = A[i][c] % p
            if f:
                Ai = A[i]
                for j in range(c, ncols):
                    Ai[j] = (Ai[j] - f * Ar[j]) % p
        r += 1
        if r == nrows:
            break
    return r


def lcg_ints(seed, count, mod):
    state = seed
    out = []
    for _ in range(count):
        state = (state * 1103515245 + 12345) & 0x7FFFFFFF
        out.append(state % mod)
    return out


def make_cluster(curve_name, s, N):
    half = N // 2
    vals_n = lcg_ints(10836 + s * 97 + (0 if curve_name == "C24" else 13),
                      4 * s + 20, N - 2)
    n_vec = []
    used = set()
    for v in vals_n:
        n = v + 1
        if n >= half:
            n += 1
        if n not in used and n % N != 0 and n % N != half:
            used.add(n)
            n_vec.append(n)
        if len(n_vec) == s:
            break
    while len(n_vec) < s:
        n = (len(n_vec) * 7919 + 123457) % (N - 1) + 1
        if n != half and n not in used:
            used.add(n)
            n_vec.append(n)
    m_vec = [x % 5 + 1 for x in lcg_ints(777 + s * 31, s, 5)]
    if len(set(m_vec)) == 1:
        m_vec[0] = (m_vec[0] % 5) + 1
    return n_vec, m_vec


def make_boundary_cluster(curve_name, s, d, m_vec, n_vec, N):
    """Cluster with a degree-zero principal boundary shift total delta=d."""
    half = N // 2
    for a in range(1, d):
        b = d - a
        C0 = m_vec[0] + a
        C1 = m_vec[1] + b
        if math.gcd(C0, N) != 1:
            continue
        invC0 = pow(C0, -1, N)
        # try deterministic candidates for n1
        for e in range(1, 300):
            n1 = (e * 104729 + 7919) % (N - 1) + 1
            if n1 in (0, half) or n1 in n_vec[2:]:
                continue
            rest = sum(m_vec[i] * n_vec[i] for i in range(2, s)) % N
            rhs = (-(rest + C1 * n1)) % N
            n0 = rhs * invC0 % N
            if n0 == 0 or n0 == half or n0 == n1:
                continue
            if n0 in n_vec[2:] or n1 in n_vec[2:]:
                continue
            ns2 = [n0, n1] + list(n_vec[2:])
            if len(set(ns2)) != s:
                continue
            # verify designed relation: new sum == 0 mod N
            orders2 = list(m_vec)
            orders2[0] += a
            orders2[1] += b
            if sum(orders2[i] * ns2[i] for i in range(s)) % N != 0:
                continue
            return ns2, {0: a, 1: b}
    return None, None


def K_pred(M, orders, n_vec, N, base_m=None):
    Tnew = sum(orders)
    deg = M - Tnew
    if deg > 0:
        return deg
    if deg == 0:
        ssum = sum(o * n for o, n in zip(orders, n_vec)) % N
        return 1 if ssum == 0 else 0
    return 0


def main():
    out = {
        "task": "T-11044",
        "curves_checked": len(CURVES),
        "sizes": "10,11,12",
        "d_values": "5,6,7,8",
        "clusters_total": 0,
        "selective_differences_checked": 0,
        "mismatches": 0,
        "direct_cross_checks": 0,
        "direct_mismatches": 0,
        "nonzero_boundary_differences": 0,
        "all_clusters_valid": True,
        "all_curves_certified": True,
        "boundary_principal_witnesses": 0,
    }
    for cname, params in CURVES.items():
        p, a, b, N = params["p"], params["a"], params["b"], params["N"]
        G = (params["Gx"], params["Gy"])
        # curve certification
        cert = (is_prime(p) and p > 3
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and (G[1] ** 2 - (G[0] ** 3 + a * G[0] + b)) % p == 0
                and ec_mul(N, G, p, a) is None)
        out[f"{cname}_certified"] = bool(cert)
        if not cert:
            out["all_curves_certified"] = False
        for s in SIZES:
            n_vec, m_vec = make_cluster(cname, s, N)
            T = sum(m_vec)
            pts = [ec_mul(n, G, p, a) for n in n_vec]
            valid = (len(set(pts)) == s
                     and all(P is not None and P[1] % p != 0 for P in pts))
            if not valid:
                out["all_clusters_valid"] = False
            pref = f"{cname}_s{s}"
            out[f"{pref}_T"] = T
            base_sum = sum(m * n for m, n in zip(m_vec, n_vec)) % N
            for d in DS:
                M = T + d
                Kmax = max(m_vec) + d + 1
                evals = [jet_rows(P[0], P[1], M, Kmax, a, b, p)
                         for P in pts]
                base_rows = []
                for i in range(s):
                    for k in range(m_vec[i]):
                        base_rows.append(evals[i][k][:])
                rank_base, null_basis = rref_rank_nullspace(base_rows, M, p)
                assert rank_base == T and len(null_basis) == d
                proj = []
                for i in range(s):
                    vecs = []
                    for t in range(1, d + 1):
                        row = evals[i][m_vec[i] + t - 1]
                        vec = [sum(row[c] * v[c] for c in range(M)) % p
                               for v in null_basis]
                        vecs.append(vec)
                    proj.append(vecs)
                shifts = []
                # Standard selective difference families
                for i in range(s):
                    shifts.append({i: 1})
                    shifts.append({i: 2})
                    shifts.append({i: 3})
                for i in range(s):
                    for j in range(i + 1, s):
                        shifts.append({i: 1, j: 1})
                for i in range(s):
                    for j in range(s):
                        if i != j:
                            shifts.append({i: 2, j: 1})
                # Higher single-point shifts up to d (includes boundary d'=0)
                for i in range(s):
                    for t in range(1, d + 1):
                        shifts.append({i: t})
                # Boundary-total mixed shifts t+u=d
                for i in range(s):
                    for j in range(i + 1, s):
                        for t in range(1, d):
                            shifts.append({i: t, j: d - t})
                # Deduplicate shifts by canonical tuple
                seen_shift = set()
                checked = 0
                mism = 0
                direct_checked = 0
                direct_mism = 0
                for sh in shifts:
                    key = (tuple(sorted(sh.items())))
                    if key in seen_shift:
                        continue
                    seen_shift.add(key)
                    delta = sum(sh.values())
                    if delta > d:
                        continue
                    orders2 = list(m_vec)
                    for i, t in sh.items():
                        orders2[i] += t
                    # actual K via projected rank
                    rows_small = []
                    for i, t in sorted(sh.items()):
                        for tt in range(1, t + 1):
                            rows_small.append(proj[i][tt - 1])
                    rk = rank_small(rows_small, d, p)
                    K_actual = d - rk
                    K_theory = K_pred(M, orders2, n_vec, N)
                    checked += 1
                    if K_actual != K_theory:
                        mism += 1
                    # Also check selective difference against prediction
                    Kbase_actual = d
                    Kbase_theory = K_pred(M, m_vec, n_vec, N)
                    diff_actual = K_actual - Kbase_actual
                    diff_pred = K_theory - Kbase_theory
                    if diff_actual != diff_pred:
                        mism += 1
                    if K_theory == 0 and sum(orders2[i] * n_vec[i]
                                             for i in range(s)) % N == 0:
                        # nonzero boundary principal diff if selected difference nonzero
                        pass
                    if (M - sum(orders2) == 0
                            and sum(orders2[i] * n_vec[i]
                                    for i in range(s)) % N == 0
                            and K_actual != 0):
                        out["nonzero_boundary_differences"] += 1
                    # Direct full-matrix cross-check on a deterministic subset
                    if direct_checked < 3:
                        # direct kernel dimension for orders2
                        rows2 = []
                        max_ord2 = max(orders2)
                        ev2 = [jet_rows(P[0], P[1], M, max_ord2 + 1,
                                        a, b, p) for P in pts]
                        for i in range(s):
                            for k in range(orders2[i]):
                                rows2.append(ev2[i][k][:])
                        rk2, null2 = rref_rank_nullspace(rows2, M, p)
                        K_direct = len(null2)
                        direct_checked += 1
                        if K_direct != K_actual:
                            direct_mism += 1
                out["clusters_total"] += 1
                out["selective_differences_checked"] += checked
                out["mismatches"] += mism
                out["direct_cross_checks"] += direct_checked
                out["direct_mismatches"] += direct_mism
                out[f"{pref}_d{d}_checked"] = checked
                out[f"{pref}_d{d}_mismatches"] = mism
                out[f"{pref}_d{d}_direct_ok"] = (direct_mism == 0)
                # Deliberate principal boundary witness cluster for this d.
                ns2, sh = make_boundary_cluster(cname, s, d, m_vec,
                                                n_vec, N)
                if ns2 is not None:
                    pts2 = [ec_mul(n, G, p, a) for n in ns2]
                    if (len(set(pts2)) != s
                            or any(P is None or P[1] % p == 0
                                   for P in pts2)):
                        out["all_clusters_valid"] = False
                    ev2 = [jet_rows(P[0], P[1], M, Kmax, a, b, p)
                           for P in pts2]
                    base_rows2 = []
                    for i in range(s):
                        for k in range(m_vec[i]):
                            base_rows2.append(ev2[i][k][:])
                    rb2, null2 = rref_rank_nullspace(base_rows2, M, p)
                    assert rb2 == T and len(null2) == d
                    proj2 = []
                    for i in range(s):
                        vecs = []
                        for t in range(1, d + 1):
                            row = ev2[i][m_vec[i] + t - 1]
                            vec = [sum(row[c] * v[c] for c in range(M)) % p
                                   for v in null2]
                            vecs.append(vec)
                        proj2.append(vecs)
                    rows_small2 = []
                    for i, t in sorted(sh.items()):
                        for tt in range(1, t + 1):
                            rows_small2.append(proj2[i][tt - 1])
                    rk_small2 = rank_small(rows_small2, d, p)
                    K_bound_actual = d - rk_small2
                    orders_b = list(m_vec)
                    for i, t in sh.items():
                        orders_b[i] += t
                    K_bound_pred = K_pred(M, orders_b, ns2, N)
                    # K_pred should be 1 for this designed principal boundary
                    out["boundary_principal_witnesses"] += (
                        1 if K_bound_pred == 1 and K_bound_actual == 1 else 0)
                    out["selective_differences_checked"] += 1
                    if K_bound_actual != K_bound_pred:
                        out["mismatches"] += 1
                    # also verify nonzero selective difference K_actual - K_base
                    if (K_bound_actual - d) != (K_bound_pred - d):
                        out["mismatches"] += 1
                    out[f"{pref}_d{d}_boundary_witness"] = (
                        K_bound_pred == 1 and K_bound_actual == 1)
    out["ok"] = bool(
        out["all_clusters_valid"]
        and out["all_curves_certified"]
        and out["clusters_total"] == 24
        and out["mismatches"] == 0
        and out["direct_mismatches"] == 0
        and out["boundary_principal_witnesses"] == 24)
    print("T-11044 selective-jet boundary census d=5..8, s=10..12")
    print(f"clusters={out['clusters_total']} "
          f"selective_diffs={out['selective_differences_checked']} "
          f"mismatches={out['mismatches']} "
          f"direct_checks={out['direct_cross_checks']} "
          f"direct_mismatches={out['direct_mismatches']} "
          f"nonzero_boundary={out['nonzero_boundary_differences']} "
          f"ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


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


if __name__ == "__main__":
    main()
