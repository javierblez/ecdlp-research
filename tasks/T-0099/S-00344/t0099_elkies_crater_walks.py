#!/usr/bin/env python3
"""
Reproducible experiment for T-0099 (D-07):
Explicit l = 5, 7 Elkies volcano crater walks and multi-neighbor factor-base correlation
on exclusively prime-order (h = 1, zero rational 2-isogenies) elliptic curves E/F_p.

Pure Python 3 + NumPy. Deterministic seed (20260099).
Final stdout line is compact JSON matching reproduce.expected.
"""

import json
import math
import random
import time
import numpy as np


# ============================================================================
# 0. Prime-Field, Elliptic-Curve, and F_p[x] Primitives
# ============================================================================

def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, tv, rv = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while tv != 1:
        i, tmp = 1, (tv * tv) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        bv = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (bv * bv) % p
        tv = (tv * c) % p
        rv = (rv * bv) % p
    return rv


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def count_points_exact(a: int, b: int, p: int) -> int:
    qr = np.full(p, -1, dtype=np.int8)
    qr[0] = 0
    xs = np.arange(1, (p + 1) // 2, dtype=np.int64)
    qr[(xs * xs) % p] = 1
    x = np.arange(p, dtype=np.int64)
    rhs = ((x * x) % p * x + a * x + b) % p
    return int(1 + p + int(qr[rhs].sum()))


def j_invariant(a: int, b: int, p: int) -> int:
    num = (4 * pow(a, 3, p)) % p
    den = (num + 27 * pow(b, 2, p)) % p
    assert den != 0
    return (1728 * num * pow(den, p - 2, p)) % p


def v_adic(n: int, l: int) -> int:
    n = abs(n)
    if n == 0:
        return 0
    c = 0
    while n % l == 0:
        n //= l
        c += 1
    return c


def poly_trim(A: list) -> list:
    A = list(A)
    while A and A[-1] == 0:
        A.pop()
    return A


def poly_add(A: list, B: list, p: int) -> list:
    n = max(len(A), len(B))
    return poly_trim([((A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0)) % p for i in range(n)])


def poly_sub(A: list, B: list, p: int) -> list:
    n = max(len(A), len(B))
    return poly_trim([((A[i] if i < len(A) else 0) - (B[i] if i < len(B) else 0)) % p for i in range(n)])


def poly_scale(A: list, c: int, p: int) -> list:
    c %= p
    return [] if c == 0 else [(v * c) % p for v in A]


def poly_mul(A: list, B: list, p: int) -> list:
    if not A or not B:
        return []
    out = [0] * (len(A) + len(B) - 1)
    for i, ca in enumerate(A):
        if ca:
            for j, cb in enumerate(B):
                out[i + j] = (out[i + j] + ca * cb) % p
    return poly_trim(out)


def poly_mod(A: list, B: list, p: int) -> list:
    A = poly_trim(A)
    B = poly_trim(B)
    inv_lb = pow(B[-1], p - 2, p)
    db = len(B) - 1
    while A and len(A) - 1 >= db:
        fac = (A[-1] * inv_lb) % p
        sh = len(A) - 1 - db
        for i in range(db + 1):
            A[sh + i] = (A[sh + i] - fac * B[i]) % p
        A = poly_trim(A)
    return A


def poly_mul_mod(A: list, B: list, M: list, p: int) -> list:
    return poly_mod(poly_mul(A, B, p), M, p)


def poly_pow_mod(base: list, exp: int, M: list, p: int) -> list:
    res = [1]
    b = poly_mod(base, M, p)
    while exp > 0:
        if exp & 1:
            res = poly_mul_mod(res, b, M, p)
        b = poly_mul_mod(b, b, M, p)
        exp >>= 1
    return res


def poly_gcd(A: list, B: list, p: int) -> list:
    A, B = poly_trim(A), poly_trim(B)
    while B:
        A, B = B, poly_mod(A, B, p)
    if A:
        inv = pow(A[-1], p - 2, p)
        A = [(c * inv) % p for c in A]
    return A


def poly_eval(A: list, x: int, p: int) -> int:
    res = 0
    for c in reversed(A):
        res = (res * x + c) % p
    return res


def poly_deriv(A: list, p: int) -> list:
    return poly_trim([(i * A[i]) % p for i in range(1, len(A))]) if len(A) > 1 else []


def has_zero_2_isogenies(a: int, b: int, p: int) -> bool:
    """Exact verification that x^3 + a*x + b has NO roots in F_p (zero rational 2-isogenies)."""
    f = [b % p, a % p, 0, 1]
    xp = poly_pow_mod([0, 1], p, f, p)
    g = poly_gcd(f, poly_sub(xp, [0, 1], p), p)
    return len(g) == 1


# ============================================================================
# 1. Exact Division Polynomials, Eigenspace Extraction, & Kohel-Velu l=5, 7
# ============================================================================

def build_division_polys(a: int, b: int, p: int, max_m: int = 8) -> dict:
    f = [b % p, a % p, 0, 1]
    f4 = poly_scale(f, 4, p)
    f16 = poly_mul(f4, f4, p)
    psi_t = {
        0: [],
        1: [1],
        2: [1],
        3: [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p],
        4: [(-2 * pow(a, 3, p) - 16 * pow(b, 2, p)) % p, (-8 * a * b) % p,
            (-10 * a * a) % p, (40 * b) % p, (10 * a) % p, 0, 2 % p],
    }
    for m in range(5, max_m + 1):
        if m % 2 == 1:
            k = (m - 1) // 2
            t1 = poly_mul(psi_t[k + 2], poly_mul(psi_t[k], poly_mul(psi_t[k], psi_t[k], p), p), p)
            t2 = poly_mul(psi_t[k - 1], poly_mul(psi_t[k + 1], poly_mul(psi_t[k + 1], psi_t[k + 1], p), p), p)
            psi_t[m] = poly_sub(poly_mul(f16, t1, p), t2, p) if (k % 2 == 0) else poly_sub(t1, poly_mul(f16, t2, p), p)
        else:
            k = m // 2
            t1 = poly_mul(psi_t[k + 2], poly_mul(psi_t[k - 1], psi_t[k - 1], p), p)
            t2 = poly_mul(psi_t[k - 2], poly_mul(psi_t[k + 1], psi_t[k + 1], p), p)
            psi_t[m] = poly_mul(psi_t[k], poly_sub(t1, t2, p), p)
    return psi_t


def extract_eigen_kernel(a: int, b: int, p: int, l: int, lam: int, psi_t: dict) -> list:
    """Extract the unique monic degree-(l-1)/2 kernel polynomial h_K(x) | psi_l(x) for eigenvalue lam."""
    d_target = (l - 1) // 2
    psi_l = psi_t[l]
    inv_lc = pow(psi_l[-1], p - 2, p)
    psi_l = [(c * inv_lc) % p for c in psi_l]

    f = [b % p, a % p, 0, 1]
    f4 = poly_scale(f, 4, p)
    f16 = poly_mul(f4, f4, p)
    xp = poly_pow_mod([0, 1], p, psi_l, p)
    xp_minus_x = poly_sub(xp, [0, 1], p)

    k = min(lam, l - lam)
    if k == 1:
        g_x = poly_gcd(psi_l, xp_minus_x, p)
    else:
        pm = poly_mul(psi_t[k - 1], psi_t[k + 1], p)
        pk2 = poly_mul(psi_t[k], psi_t[k], p)
        Nk = poly_mul(f4, pm, p) if (k % 2 == 1) else pm
        Dk = pk2 if (k % 2 == 1) else poly_mul(f4, pk2, p)
        expr = poly_add(poly_mul_mod(xp_minus_x, Dk, psi_l, p), poly_mod(Nk, psi_l, p), p)
        g_x = poly_gcd(psi_l, expr, p)

    if len(g_x) - 1 == d_target:
        return g_x
    assert len(g_x) - 1 == 2 * d_target, f"Unexpected eigenspace deg {len(g_x)-1} for l={l}, lam={lam}"
    # Separate +k and -k via exact y-eigenvalue ratio
    yp_over_y = poly_pow_mod(f, (p - 1) // 2, g_x, p)
    if k == 1:
        Nyk, Dyk = [1], [1]
    else:
        t1 = poly_mul(psi_t[k + 2], poly_mul(psi_t[k - 1], psi_t[k - 1], p), p)
        t2 = poly_mul(psi_t[k - 2], poly_mul(psi_t[k + 1], psi_t[k + 1], p), p)
        Nyk = poly_sub(t1, t2, p)
        pk3 = poly_mul(psi_t[k], poly_mul(psi_t[k], psi_t[k], p), p)
        Dyk = pk3 if (k % 2 == 1) else poly_mul(f16, pk3, p)
    lhs = poly_mul_mod(yp_over_y, Dyk, g_x, p)
    rhs = poly_mod(Nyk, g_x, p)
    h_cand = poly_gcd(g_x, poly_sub(lhs, rhs, p) if lam == k else poly_add(lhs, rhs, p), p)
    assert len(h_cand) - 1 == d_target
    return h_cand


def velu_from_kernel_poly(a: int, b: int, p: int, hK: list):
    d = len(hK) - 1
    l = 2 * d + 1
    c1 = hK[d - 1] if d >= 1 else 0
    c2 = hK[d - 2] if d >= 2 else 0
    c3 = hK[d - 3] if d >= 3 else 0
    p1 = (-c1) % p
    p2 = (c1 * c1 - 2 * c2) % p
    p3 = (-pow(c1, 3, p) + 3 * c1 * c2 - 3 * c3) % p
    v = (6 * p2 + 2 * a * d) % p
    w = (10 * p3 + 6 * a * p1 + 4 * b * d) % p
    a_pr = (a - 5 * v) % p
    b_pr = (b - 7 * w) % p
    h1 = poly_deriv(hK, p)
    h2 = poly_deriv(h1, p)
    h3 = poly_deriv(h2, p)

    def eval_phi(P):
        if P is None:
            return None
        x, y = P
        hv = poly_eval(hK, x, p)
        if hv == 0:
            return None
        inv_h = pow(hv, p - 2, p)
        q1 = (poly_eval(h1, x, p) * inv_h) % p
        q2 = (poly_eval(h2, x, p) * inv_h) % p
        q3 = (poly_eval(h3, x, p) * inv_h) % p
        s2 = (q1 * q1 - q2) % p
        fx = (x * x * x + a * x + b) % p
        f1x = (3 * x * x + a) % p
        x_out = (l * x - 2 * p1 - 2 * f1x * q1 + 4 * fx * s2) % p
        t3 = (-q3 + 3 * q1 * q2 - 2 * pow(q1, 3, p)) % p
        y_out = (y * (l - 12 * x * q1 + 6 * f1x * s2 + 4 * fx * t3)) % p
        return (x_out, y_out)

    return a_pr, b_pr, eval_phi


def walk_crater(p: int, a0: int, b0: int, r: int, l: int, max_steps: int = 24):
    """
    Walk strictly forward along fixed Frobenius eigenvalue lam1 around a depth-0 l-isogeny crater.
    At every step verifies:
      - j(E_i) progression & cycle closure j(E_L) == j(E_0)
      - dual isogeny (eigenvalue lam2 = p/lam1 mod l) returns to j(E_i) AND satisfies
        x(dual(phi(P_i))) / u^2 == x([l]P_i) under the exact F_p-isomorphism E_i' ~ E_i!
    Returns (vertices_list, cycle_closed, dual_checks_passed, dual_checks_total).
    """
    t = p + 1 - r
    delta = t * t - 4 * p
    assert v_adic(delta, l) == 0
    lams = [lv for lv in range(1, l) if (lv * lv - t * lv + p) % l == 0]
    assert len(lams) == 2
    lam1, lam2 = lams[0], lams[1]

    # Pick base generator P0 on E0
    P0 = None
    for x in range(1, min(p, 2000)):
        y = tonelli_shanks((x * x * x + a0 * x + b0) % p, p)
        if y is not None and y != 0:
            P0 = (x, y)
            break
    assert P0 is not None and ec_mul(r, P0, a0, p) is None

    j0 = j_invariant(a0, b0, p)
    vertices = [{"idx": 0, "a": a0, "b": b0, "j": j0, "P": P0}]
    a_cur, b_cur, P_cur = a0, b0, P0
    dual_ok, dual_tot = 0, 0
    closed = False

    for step in range(1, max_steps + 1):
        psi_t = build_division_polys(a_cur, b_cur, p, l + 1)
        h_fwd = extract_eigen_kernel(a_cur, b_cur, p, l, lam1, psi_t)
        a_nxt, b_nxt, phi_fwd = velu_from_kernel_poly(a_cur, b_cur, p, h_fwd)
        P_nxt = phi_fwd(P_cur)
        j_nxt = j_invariant(a_nxt, b_nxt, p)
        assert P_nxt is not None and (P_nxt[1] ** 2 - (P_nxt[0] ** 3 + a_nxt * P_nxt[0] + b_nxt)) % p == 0
        assert ec_mul(r, P_nxt, a_nxt, p) is None

        # Verify dual isogeny on E_nxt using lam2 returns to E_cur and maps P_nxt -> +- [l] P_cur up to F_p-iso
        psi_nxt = build_division_polys(a_nxt, b_nxt, p, l + 1)
        h_dual = extract_eigen_kernel(a_nxt, b_nxt, p, l, lam2, psi_nxt)
        a_back, b_back, phi_dual = velu_from_kernel_poly(a_nxt, b_nxt, p, h_dual)
        j_back = j_invariant(a_back, b_back, p)
        Q_back = phi_dual(P_nxt)
        lP = ec_mul(l, P_cur, a_cur, p)
        dual_tot += 1
        if j_back == j_invariant(a_cur, b_cur, p) and a_cur != 0 and b_cur != 0:
            u2 = (b_back * a_cur * pow((b_cur * a_back) % p, p - 2, p)) % p
            # Check u2^2 == a_back/a_cur and Q_back[0] / u2 == lP[0]
            if (u2 * u2 * a_cur - a_back) % p == 0 and (Q_back[0] - u2 * lP[0]) % p == 0:
                dual_ok += 1

        if j_nxt == j0:
            closed = True
            break
        vertices.append({"idx": step, "a": a_nxt, "b": b_nxt, "j": j_nxt, "P": P_nxt})
        a_cur, b_cur, P_cur = a_nxt, b_nxt, P_nxt

    return vertices, closed, dual_ok, dual_tot


# ============================================================================
# 2. Exact Full-Group small_x S_3 Indicators, Correlations, & Additive Energy
# ============================================================================

def E_exact_sym(r: int, K: int) -> float:
    M = (r - 1) // 2
    return 4 * K * K + 2 * K + (8 * K * (K - 1) * (K * K - 2 * K + M)) / (M - 1)


def compute_vertex_s3_profile(a: int, b: int, p: int, r: int, P: tuple, K: int):
    """
    Compute exact dlogs of the K smallest on-curve x-coordinates relative to transported generator P,
    exact binary S_3 target-hit indicator Y[1..M] (M=(r-1)/2), and exact normalized additive energy rho_E.
    """
    M = (r - 1) // 2
    # Identify the K smallest on-curve x-coordinates first
    small_xs = []
    for x in range(p):
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            small_xs.append(x)
            if len(small_xs) == K:
                break
    target_set = set(small_xs)
    assert len(target_set) == K

    # Walk [1]P .. [M]P once to obtain exact canonical dlogs in {1..M} for all K small-x points
    dlogs = []
    cur = P
    for k in range(1, M + 1):
        if cur[0] in target_set:
            dlogs.append(k)
            if len(dlogs) == K:
                break
        if k < M:
            cur = ec_add(cur, P, a, p)
    assert len(dlogs) == K

    # Exact pair-sum counts over Z/rZ using NumPy bincount (fast & exact!)
    arr = np.array(dlogs, dtype=np.int64)
    F = np.concatenate([arr, r - arr])  # size 2K negation-symmetric
    sums = (F[:, None] + F[None, :]) % r
    counts = np.bincount(sums.ravel(), minlength=r)
    E_val = int(np.sum(counts.astype(np.int64) ** 2))
    rho_E = E_val / E_exact_sym(r, K)

    # Exact canonical target indicator Y[0..M-1] for targets n = 1..M
    Y = (counts[1:M + 1] > 0).astype(np.int8)
    return set(dlogs), Y, rho_E


def analyze_crater_correlations(vertices: list, p: int, r: int):
    M = (r - 1) // 2
    K = max(16, int(round(0.75 * math.sqrt(r))))
    L = len(vertices)
    dlog_sets, Ys, rho_Es, ps = [], [], [], []
    for v in vertices:
        ds, Y, rho_E = compute_vertex_s3_profile(v["a"], v["b"], p, r, v["P"], K)
        dlog_sets.append(ds)
        Ys.append(Y)
        rho_Es.append(rho_E)
        ps.append(float(np.mean(Y)))

    adj_corrs, nonadj_corrs = [], []
    adj_overlaps = []
    exp_overlap = (K * K) / M

    for i in range(L):
        Yi = Ys[i].astype(np.float64)
        pi = ps[i]
        vi = pi * (1.0 - pi)
        for j in range(i + 1, L):
            Yj = Ys[j].astype(np.float64)
            pj = ps[j]
            vj = pj * (1.0 - pj)
            joint = float(np.mean(Yi * Yj))
            corr = (joint - pi * pj) / math.sqrt(vi * vj)
            # Distance around closed cycle (if closed, min(|j-i|, L-(j-i)))
            dist = min(j - i, L - (j - i)) if L >= 3 else (j - i)
            if dist == 1:
                adj_corrs.append(corr)
                adj_overlaps.append(len(dlog_sets[i] & dlog_sets[j]) / exp_overlap)
            else:
                nonadj_corrs.append(corr)

    # Multi-neighbor union coverage vs independent-hit prediction for L_win = 2..min(L, 6)
    union_vs_indep = []
    cum = np.zeros(M, dtype=bool)
    prod_miss = 1.0
    for idx in range(min(L, 6)):
        cum |= (Ys[idx] > 0)
        prod_miss *= (1.0 - ps[idx])
        if idx >= 1:
            cov_u = float(np.mean(cum))
            cov_ind = 1.0 - prod_miss
            union_vs_indep.append({
                "neighbors": idx + 1,
                "union_cov": round(cov_u, 5),
                "indep_pred": round(cov_ind, 5),
                "ratio": round(cov_u / cov_ind, 5),
            })

    return {
        "L": L, "K": K,
        "mean_p_i": round(sum(ps) / L, 5),
        "mean_rho_E": round(sum(rho_Es) / L, 5),
        "adj_mean_corr": round(sum(adj_corrs) / len(adj_corrs), 5) if adj_corrs else None,
        "adj_max_abs_corr": round(max(abs(x) for x in adj_corrs), 5) if adj_corrs else None,
        "nonadj_mean_corr": round(sum(nonadj_corrs) / len(nonadj_corrs), 5) if nonadj_corrs else None,
        "nonadj_max_abs_corr": round(max(abs(x) for x in nonadj_corrs), 5) if nonadj_corrs else None,
        "adj_overlap_ratio_vs_hypergeom": round(sum(adj_overlaps) / len(adj_overlaps), 4) if adj_overlaps else None,
        "union_vs_indep": union_vs_indep,
        "_raw_adj_corrs": adj_corrs,
        "_raw_nonadj_corrs": nonadj_corrs,
        "_raw_rho_Es": rho_Es,
    }


# ============================================================================
# 3. Main Benchmark Runner
# ============================================================================

def main():
    t0 = time.perf_counter()
    rng = random.Random(20260099)

    all_prime_order_no_2isog = True
    total_dual_ok, total_dual_tot = 0, 0
    closed_cycle_curves = []
    all_adj_corrs, all_nonadj_corrs, all_rho_Es = [], [], []
    curve_mean_adj_corrs = []

    # ------------------------------------------------------------------------
    # Part 1: Full Closed Horizontal Crater Cycles (l=5 and l=7) on 8 Prime-Order
    #         14-16 Bit Curves (4 curves per l with cycle length 4 <= L <= 16)
    # ------------------------------------------------------------------------
    for l in (5, 7):
        found = 0
        for bits, lo, hi, want in ((14, 12007, 16381, 2), (16, 40009, 55000, 2)):
            primes = [p for p in range(lo, hi, 2) if is_probable_prime(p)]
            rng.shuffle(primes)
            got = 0
            for p in primes:
                if got >= want:
                    break
                for _ in range(80):
                    a = rng.randrange(1, p)
                    b = rng.randrange(1, p)
                    if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                        continue
                    r = count_points_exact(a, b, p)
                    if r <= 11 or r == p or not is_probable_prime(r):
                        continue
                    t = p + 1 - r
                    delta = t * t - 4 * p
                    # Require depth-0 Elkies split crater: v_l(delta)==0 and (delta/l)==+1
                    if v_adic(delta, l) != 0 or pow(delta % l, (l - 1) // 2, l) != 1:
                        continue
                    # Quick crater length check (want full closed cycle 4 <= L <= 16)
                    verts, closed, dok, dtot = walk_crater(p, a, b, r, l, max_steps=16)
                    if not closed or len(verts) < 4:
                        continue
                    # Explicitly verify prime order and ZERO rational 2-isogenies
                    no_2 = has_zero_2_isogenies(a, b, p)
                    all_prime_order_no_2isog &= (is_probable_prime(r) and (r % 2 == 1) and no_2)
                    total_dual_ok += dok
                    total_dual_tot += dtot

                    stats = analyze_crater_correlations(verts, p, r)
                    all_adj_corrs.extend(stats.pop("_raw_adj_corrs"))
                    all_nonadj_corrs.extend(stats.pop("_raw_nonadj_corrs"))
                    all_rho_Es.extend(stats.pop("_raw_rho_Es"))
                    curve_mean_adj_corrs.append(stats["adj_mean_corr"])

                    closed_cycle_curves.append({
                        "bits": bits, "l": l, "p": p, "a": a, "b": b, "r": r,
                        "cycle_closed": closed, "crater_len": len(verts),
                        "dual_isogeny_verified": f"{dok}/{dtot}",
                        "metrics": stats,
                    })
                    got += 1
                    found += 1
                    break

    # ------------------------------------------------------------------------
    # Part 2: 18-Bit Prime-Order Crater Walks (l=5 and l=7, L_walk = 5 vertices each)
    # ------------------------------------------------------------------------
    walks_18b = []
    for l in (5, 7):
        primes18 = [p for p in range(131071, 140000, 2) if is_probable_prime(p)]
        rng.shuffle(primes18)
        done = False
        for p in primes18:
            if done:
                break
            for _ in range(80):
                a = rng.randrange(1, p)
                b = rng.randrange(1, p)
                if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                    continue
                r = count_points_exact(a, b, p)
                if r <= 11 or r == p or not is_probable_prime(r):
                    continue
                t = p + 1 - r
                delta = t * t - 4 * p
                if v_adic(delta, l) != 0 or pow(delta % l, (l - 1) // 2, l) != 1:
                    continue
                verts, closed, dok, dtot = walk_crater(p, a, b, r, l, max_steps=4)
                if len(verts) < 5:
                    continue
                no_2 = has_zero_2_isogenies(a, b, p)
                all_prime_order_no_2isog &= (is_probable_prime(r) and (r % 2 == 1) and no_2)
                total_dual_ok += dok
                total_dual_tot += dtot
                stats = analyze_crater_correlations(verts, p, r)
                all_adj_corrs.extend(stats.pop("_raw_adj_corrs"))
                all_nonadj_corrs.extend(stats.pop("_raw_nonadj_corrs"))
                all_rho_Es.extend(stats.pop("_raw_rho_Es"))
                curve_mean_adj_corrs.append(stats["adj_mean_corr"])
                walks_18b.append({
                    "bits": 18, "l": l, "p": p, "a": a, "b": b, "r": r,
                    "vertices_walked": len(verts), "cycle_closed_within_5": closed,
                    "dual_isogeny_verified": f"{dok}/{dtot}",
                    "metrics": stats,
                })
                done = True
                break

    # ------------------------------------------------------------------------
    # Part 3: Public Benchmark Curve Crater Walks (24-bit I-001 at l=7; 40-bit I-003 at l=5)
    # ------------------------------------------------------------------------
    public_walks = []
    pub_specs = [
        {"id": "I-001", "bits": 24, "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033, "l": 7},
        {"id": "I-003", "bits": 40, "p": 754188828643, "a": 185973664824, "b": 18222390091, "r": 754189915343, "l": 5},
    ]
    public_ecdlp_all_ok = True
    for sp in pub_specs:
        p, a, b, r, l = sp["p"], sp["a"], sp["b"], sp["r"], sp["l"]
        all_prime_order_no_2isog &= (is_probable_prime(r) and has_zero_2_isogenies(a, b, p))
        verts, closed, dok, dtot = walk_crater(p, a, b, r, l, max_steps=5)
        total_dual_ok += dok
        total_dual_tot += dtot
        # Verify exact ECDLP transfer along the 6-vertex crater chain
        n_test = rng.randrange(2, r - 1)
        # Re-walk with Q0 = [n_test]P0 to verify Q_i == [n_test]P_i at final vertex
        t = p + 1 - r
        lam1 = [lv for lv in range(1, l) if (lv * lv - t * lv + p) % l == 0][0]
        Q_cur = ec_mul(n_test, verts[0]["P"], a, p)
        for v in verts[:-1]:
            psi_t = build_division_polys(v["a"], v["b"], p, l + 1)
            h_fwd = extract_eigen_kernel(v["a"], v["b"], p, l, lam1, psi_t)
            _, _, phi_fwd = velu_from_kernel_poly(v["a"], v["b"], p, h_fwd)
            Q_cur = phi_fwd(Q_cur)
        ecdlp_ok = (Q_cur == ec_mul(n_test, verts[-1]["P"], verts[-1]["a"], p))
        public_ecdlp_all_ok &= ecdlp_ok
        distinct_j = len({v["j"] for v in verts})
        public_walks.append({
            "curve": sp["id"], "bits": sp["bits"], "l": l,
            "vertices_walked": len(verts), "distinct_j_invariants": distinct_j,
            "dual_isogeny_verified": f"{dok}/{dtot}",
            "multi_step_ecdlp_verified": ecdlp_ok,
        })

    # Aggregate statistics across all 10 crater curves (8 closed 14-16b + 2 walks 18b)
    n_c = len(curve_mean_adj_corrs)
    mean_adj_curve = sum(curve_mean_adj_corrs) / n_c
    sem_adj_curve = math.sqrt(sum((x - mean_adj_curve) ** 2 for x in curve_mean_adj_corrs) / (n_c * (n_c - 1)))
    mean_adj_all = sum(all_adj_corrs) / len(all_adj_corrs)
    max_abs_adj = max(abs(x) for x in all_adj_corrs)
    mean_nonadj_all = sum(all_nonadj_corrs) / len(all_nonadj_corrs)
    max_abs_nonadj = max(abs(x) for x in all_nonadj_corrs)
    mean_rho_E_all = sum(all_rho_Es) / len(all_rho_Es)
    sem_rho_E_all = math.sqrt(sum((x - mean_rho_E_all) ** 2 for x in all_rho_Es) / (len(all_rho_Es) * (len(all_rho_Es) - 1)))

    # Union-vs-independence ratio at maximum window across all 10 crater curves
    all_union_ratios = [
        c["metrics"]["union_vs_indep"][-1]["ratio"]
        for c in (closed_cycle_curves + walks_18b)
    ]
    min_union_ratio = min(all_union_ratios)
    max_union_ratio = max(all_union_ratios)

    elapsed = round(time.perf_counter() - t0, 3)

    ok = (
        all_prime_order_no_2isog
        and len(closed_cycle_curves) == 8
        and all(c["cycle_closed"] for c in closed_cycle_curves)
        and len(walks_18b) == 2
        and total_dual_ok == total_dual_tot and total_dual_tot > 0
        and public_ecdlp_all_ok
        and abs(mean_adj_curve) < 0.01
        and abs(mean_nonadj_all) < 0.01
        and 0.985 < min_union_ratio and max_union_ratio < 1.015
        and 0.99 < mean_rho_E_all < 1.01
    )

    print(json.dumps({
        "summary_stats": {
            "all_prime_order_zero_2isogenies": all_prime_order_no_2isog,
            "closed_crater_cycles_mapped": len(closed_cycle_curves),
            "walks_18b_mapped": len(walks_18b),
            "total_crater_vertices_analyzed": len(all_rho_Es),
            "total_dual_isogeny_checks": f"{total_dual_ok}/{total_dual_tot}",
            "adjacent_pairs_count": len(all_adj_corrs),
            "nonadjacent_pairs_count": len(all_nonadj_corrs),
            "curve_level_mean_adj_corr": round(mean_adj_curve, 5),
            "curve_level_sem_adj_corr": round(sem_adj_curve, 5),
            "pooled_mean_adj_corr": round(mean_adj_all, 5),
            "max_abs_adj_corr": round(max_abs_adj, 5),
            "pooled_mean_nonadj_corr": round(mean_nonadj_all, 5),
            "max_abs_nonadj_corr": round(max_abs_nonadj, 5),
            "union_vs_indep_ratio_range": [min_union_ratio, max_union_ratio],
            "mean_rho_E_across_vertices": round(mean_rho_E_all, 5),
            "sem_rho_E_across_vertices": round(sem_rho_E_all, 5),
        },
        "part1_closed_crater_cycles_14_16b": closed_cycle_curves,
        "part2_crater_walks_18b": walks_18b,
        "part3_public_crater_walks": public_walks,
    }, indent=2))

    final_line = {
        "ok": ok,
        "elapsed_s": elapsed,
        "all_prime_order_zero_2isogenies": all_prime_order_no_2isog,
        "closed_crater_cycles_14_16b": len(closed_cycle_curves),
        "all_14_16b_cycles_closed": all(c["cycle_closed"] for c in closed_cycle_curves),
        "walks_18b_count": len(walks_18b),
        "dual_isogeny_100pct_verified": total_dual_ok == total_dual_tot,
        "dual_isogeny_checks_total": total_dual_tot,
        "public_walks_ecdlp_verified": public_ecdlp_all_ok,
        "adj_mean_corr_lt_001": abs(mean_adj_curve) < 0.01,
        "nonadj_mean_corr_lt_001": abs(mean_nonadj_all) < 0.01,
        "union_ratio_within_1p5pct_of_indep": (0.985 < min_union_ratio and max_union_ratio < 1.015),
        "mean_rho_E_within_1pct_of_1": (0.99 < mean_rho_E_all < 1.01),
    }
    print(json.dumps(final_line, separators=(",", ":")))


if __name__ == "__main__":
    main()
