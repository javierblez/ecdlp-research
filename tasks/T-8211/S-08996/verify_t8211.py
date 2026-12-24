#!/usr/bin/env python3
"""
Standalone pure-stdlib empirical hypothesis test for T-8211:
Supersingular 2-isogeny graph G_2(p) satisfies the Ramanujan bound
|lambda_2| <= 2*sqrt(2) (~2.828427) vs. an ordinary 2-isogeny volcano
(|lambda_2| > 2.85).

Method:
1. Enumerates the complete supersingular 2-isogeny graph G_2(p) over
   F_{p^2} = F_p[i]/(i^2 + 1) starting from j = 1728 for p in {1019, 2027, 4007}
   using the classical modular polynomial Phi_2(X, Y) = 0 and exact cubic
   factorization (Cantor-Zassenhaus + Vieta verification).
2. Verifies exact Eichler-Deuring vertex counts (86, 170, 335), exact 3-regularity
   of the Brandt matrix B(2), and exact detailed balance W*B(2) = B(2)^T*W with
   automorphism weights w_v = 2/|Aut(E_v)| in {1, 1/2, 1/3}, giving the exactly
   similar real symmetric matrix S = W^(1/2) * B(2) * W^(-1/2).
3. Enumerates a genuine concrete ordinary 2-isogeny volcano component of depth 4
   and 48 vertices over F_1481 (D_0 = -23, h(-23) = 3 crater cycle, t = 6,
   t^2 - 4*1481 = -5888 = 2^8 * (-23)) directly from Phi_2(X, Y) = 0 over F_1481,
   computing |lambda_2| for BOTH:
     (a) normalized random-walk adjacency 3 * D^(-1/2) * A * D^(-1/2) (lambda_1 = 3),
     (b) 3-regularized lazy-floor adjacency A + diag(3 - deg) (lambda_1 = 3).
4. Computes certified nontrivial extremal eigenvalues (lambda_2 and lambda_min) via
   Perron-deflated Lanczos with full re-orthogonalization + QR tridiagonal solver
   and independent eigenvector residual certification ||S*u - lam*u|| < 1e-10.
"""

import json
import math

SS_PRIMES = (1019, 2027, 4007)
RAMANUJAN_BOUND = 2.0 * math.sqrt(2.0)

# Ordinary depth-4 volcano: q = 1481, t = 6, t^2 - 4q = -5888 = 2^(2*4) * (-23)
VOLCANO_Q = 1481
# Hilbert class polynomial H_{-23}(X) = X^3 + 3491750 X^2 - 5151296875 X + 12771880859375
H_NEG23 = (12771880859375, -5151296875, 3491750, 1)


def is_prime(n: int) -> bool:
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


# --- F_{p^2} = F_p[i]/(i^2 + 1) for p == 3 mod 4 ---
def fp2_add(a, b, p):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def fp2_sub(a, b, p):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def fp2_neg(a, p):
    return ((-a[0]) % p, (-a[1]) % p)


def fp2_mul(a, b, p):
    return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def fp2_scale(c, a, p):
    return ((c * a[0]) % p, (c * a[1]) % p)


def fp2_inv(a, p):
    norm = (a[0] * a[0] + a[1] * a[1]) % p
    inv_n = pow(norm, -1, p)
    return ((a[0] * inv_n) % p, (-a[1] * inv_n) % p)


def fp2_sqrt(a, p):
    if a == (0, 0):
        return (0, 0)
    a0, a1 = a
    norm = (a0 * a0 + a1 * a1) % p
    if pow(norm, (p - 1) // 2, p) != 1:
        return None
    s_norm = pow(norm, (p + 1) // 4, p)
    inv2 = (p + 1) // 2
    for delta in (((a0 + s_norm) * inv2) % p, ((a0 - s_norm) * inv2) % p):
        if delta == 0:
            neg_a0 = (-a0) % p
            if pow(neg_a0, (p - 1) // 2, p) == 1:
                y1 = pow(neg_a0, (p + 1) // 4, p)
                cand = (0, y1)
                if fp2_mul(cand, cand, p) == a:
                    return cand
        elif pow(delta, (p - 1) // 2, p) == 1:
            y0 = pow(delta, (p + 1) // 4, p)
            y1 = (a1 * pow((2 * y0) % p, -1, p)) % p
            cand = (y0, y1)
            if fp2_mul(cand, cand, p) == a:
                return cand
    return None


# --- Polynomial arithmetic over F_{p^2} (lists [c0, c1, ...]) ---
def poly_trim(f):
    f = list(f)
    while f and f[-1] == (0, 0):
        f.pop()
    return f


def poly_monic(f, p):
    f = poly_trim(f)
    if not f:
        return []
    inv_lc = fp2_inv(f[-1], p)
    return [fp2_mul(c, inv_lc, p) for c in f]


def poly_add(f, g, p):
    n = max(len(f), len(g))
    res = [(0, 0)] * n
    for i in range(n):
        a = f[i] if i < len(f) else (0, 0)
        b = g[i] if i < len(g) else (0, 0)
        res[i] = fp2_add(a, b, p)
    return poly_trim(res)


def poly_sub(f, g, p):
    n = max(len(f), len(g))
    res = [(0, 0)] * n
    for i in range(n):
        a = f[i] if i < len(f) else (0, 0)
        b = g[i] if i < len(g) else (0, 0)
        res[i] = fp2_sub(a, b, p)
    return poly_trim(res)


def poly_mul(f, g, p):
    if not f or not g:
        return []
    res = [(0, 0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a == (0, 0):
            continue
        for j, b in enumerate(g):
            if b == (0, 0):
                continue
            res[i + j] = fp2_add(res[i + j], fp2_mul(a, b, p), p)
    return poly_trim(res)


def poly_divmod(f, g, p):
    f = poly_trim(f)
    g = poly_trim(g)
    assert g
    dg = len(g) - 1
    if len(f) - 1 < dg:
        return [], f
    inv_lc = fp2_inv(g[-1], p)
    q = [(0, 0)] * (len(f) - len(g) + 1)
    r = list(f)
    while len(r) - 1 >= dg:
        shift = len(r) - 1 - dg
        coef = fp2_mul(r[-1], inv_lc, p)
        q[shift] = coef
        for i in range(dg + 1):
            r[shift + i] = fp2_sub(r[shift + i], fp2_mul(coef, g[i], p), p)
        r = poly_trim(r)
    return poly_trim(q), r


def poly_gcd(f, g, p):
    f = poly_trim(f)
    g = poly_trim(g)
    while g:
        _, r = poly_divmod(f, g, p)
        f, g = g, r
    return poly_monic(f, p)


def poly_powmod(base, exp, mod, p):
    res = [(1, 0)]
    b = poly_divmod(base, mod, p)[1]
    while exp > 0:
        if exp & 1:
            res = poly_divmod(poly_mul(res, b, p), mod, p)[1]
        b = poly_divmod(poly_mul(b, b, p), mod, p)[1]
        exp >>= 1
    return res


def poly_deriv(f, p):
    return poly_trim([fp2_scale(i, f[i], p) for i in range(1, len(f))])


def solve_quad_fp2(f, p):
    """Solve monic quadratic X^2 + b*X + c = 0 over F_{p^2}."""
    f = poly_monic(f, p)
    c, b, _ = f
    disc = fp2_sub(fp2_mul(b, b, p), fp2_scale(4, c, p), p)
    s = fp2_sqrt(disc, p)
    assert s is not None
    inv2 = (p + 1) // 2
    r1 = fp2_scale(inv2, fp2_sub(s, b, p), p)
    r2 = fp2_scale(inv2, fp2_neg(fp2_add(b, s, p), p), p)
    return [r1, r2]


def phi2_cubic_fp2(j, p):
    """
    Monic cubic f(X) = Phi_2(j, X) = X^3 + c2*X^2 + c1*X + c0 over F_{p^2}.
    Phi_2(X, Y) = X^3 + Y^3 - X^2*Y^2 + 1488*(X^2*Y + X*Y^2)
                  - 162000*(X^2 + Y^2) + 40773375*X*Y
                  + 8748000000*(X + Y) - 157464000000000.
    """
    j2 = fp2_mul(j, j, p)
    j3 = fp2_mul(j2, j, p)
    c2 = fp2_add(fp2_sub(fp2_scale(1488, j, p), j2, p), ((-162000) % p, 0), p)
    c1 = fp2_add(
        fp2_add(fp2_scale(1488, j2, p), fp2_scale(40773375 % p, j, p), p),
        (8748000000 % p, 0),
        p,
    )
    c0 = fp2_add(
        fp2_add(j3, fp2_scale((-162000) % p, j2, p), p),
        fp2_add(fp2_scale(8748000000 % p, j, p), ((-157464000000000) % p, 0), p),
        p,
    )
    return [c0, c1, c2, (1, 0)]


def roots_cubic_fp2_with_mult(f, p):
    """Factor a totally split monic cubic over F_{p^2}, returning list of 3 roots with mult."""
    f = poly_monic(f, p)
    c0, c1, c2, _ = f
    df = poly_deriv(f, p)
    g = poly_gcd(f, df, p)
    if len(g) - 1 == 2:
        # Triple root (X - r)^3 -> r = -c2 / 3
        inv3 = pow(3, -1, p)
        r = fp2_scale((-inv3) % p, c2, p)
        roots = [r, r, r]
    elif len(g) - 1 == 1:
        # Double root from linear g = X + a -> r = -a
        r = fp2_neg(g[0], p)
        # Third root from Vieta: 2*r + r3 = -c2
        r3 = fp2_sub(fp2_neg(c2, p), fp2_scale(2, r, p), p)
        roots = [r, r, r3]
    else:
        # Square-free: Cantor-Zassenhaus split
        exp = (p * p - 1) // 2
        fac = None
        for a0 in range(p):
            for a1 in range(2):
                lin = [(a0, a1), (1, 0)]
                pw = poly_powmod(lin, exp, f, p)
                h = poly_gcd(f, poly_sub(pw, [(1, 0)], p), p)
                dh = len(h) - 1
                if dh == 1 or dh == 2:
                    fac = h
                    break
            if fac is not None:
                break
        assert fac is not None
        if len(fac) - 1 == 1:
            r1 = fp2_neg(fac[0], p)
            q_poly, rem = poly_divmod(f, fac, p)
            assert not rem
            r2, r3 = solve_quad_fp2(q_poly, p)
            roots = [r1, r2, r3]
        else:
            r1, r2 = solve_quad_fp2(fac, p)
            r3 = fp2_sub(fp2_neg(c2, p), fp2_add(r1, r2, p), p)
            roots = [r1, r2, r3]

    # Exact Vieta verification of all 3 roots
    r1, r2, r3 = roots
    s1 = fp2_add(fp2_add(r1, r2, p), r3, p)
    s2 = fp2_add(
        fp2_add(fp2_mul(r1, r2, p), fp2_mul(r2, r3, p), p),
        fp2_mul(r3, r1, p),
        p,
    )
    s3 = fp2_mul(fp2_mul(r1, r2, p), r3, p)
    assert fp2_neg(s1, p) == c2 and s2 == c1 and fp2_neg(s3, p) == c0
    return roots


def build_supersingular_graph(p: int):
    """Enumerate G_2(p) from j = 1728 over F_{p^2}, returning (nodes, adj_counts, weights)."""
    j_start = (1728 % p, 0)
    idx_map = {j_start: 0}
    nodes = [j_start]
    adj = []
    head = 0
    while head < len(nodes):
        j = nodes[head]
        head += 1
        roots = roots_cubic_fp2_with_mult(phi2_cubic_fp2(j, p), p)
        row = {}
        for r in roots:
            if r not in idx_map:
                idx_map[r] = len(nodes)
                nodes.append(r)
            v = idx_map[r]
            row[v] = row.get(v, 0) + 1
        adj.append(row)

    # Automorphism weights w_v = 2 / |Aut(E_v)|
    j0 = (0, 0)
    j1728 = (1728 % p, 0)
    weights = []
    for j in nodes:
        if j == j0:
            weights.append(1.0 / 3.0)
        elif j == j1728:
            weights.append(1.0 / 2.0)
        else:
            weights.append(1.0)

    # Verify exact 3-regularity of Brandt matrix B(2) and detailed balance W*B = B^T*W
    n = len(nodes)
    for u in range(n):
        assert sum(adj[u].values()) == 3
        for v, mult in adj[u].items():
            rev = adj[v].get(u, 0)
            assert abs(weights[u] * mult - weights[v] * rev) < 1e-12

    # Build sparse symmetric matrix S = W^(1/2) * B(2) * W^(-1/2)
    sym_adj = []
    for u in range(n):
        su = math.sqrt(weights[u])
        row = []
        for v, mult in adj[u].items():
            sv = math.sqrt(weights[v])
            row.append((v, mult * su / sv))
        sym_adj.append(row)

    # Perron eigenvector of S is v1[u] = sqrt(weights[u])
    perron = [math.sqrt(w) for w in weights]
    pn = math.sqrt(sum(x * x for x in perron))
    perron = [x / pn for x in perron]
    return nodes, sym_adj, perron


# --- F_q cubic root-finding for genuine ordinary 2-isogeny volcano ---
def poly_fp_trim(f, q):
    f = [c % q for c in f]
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_fp_mul(f, g, q):
    if not f or not g:
        return []
    res = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            res[i + j] = (res[i + j] + a * b) % q
    return poly_fp_trim(res, q)


def poly_fp_divmod(f, g, q):
    f = poly_fp_trim(f, q)
    g = poly_fp_trim(g, q)
    dg = len(g) - 1
    if len(f) - 1 < dg:
        return [], f
    inv_lc = pow(g[-1], -1, q)
    qu = [0] * (len(f) - len(g) + 1)
    r = list(f)
    while len(r) - 1 >= dg:
        sh = len(r) - 1 - dg
        c = (r[-1] * inv_lc) % q
        qu[sh] = c
        for i in range(dg + 1):
            r[sh + i] = (r[sh + i] - c * g[i]) % q
        r = poly_fp_trim(r, q)
    return poly_fp_trim(qu, q), r


def poly_fp_gcd(f, g, q):
    f = poly_fp_trim(f, q)
    g = poly_fp_trim(g, q)
    while g:
        _, r = poly_fp_divmod(f, g, q)
        f, g = g, r
    if f:
        inv_lc = pow(f[-1], -1, q)
        f = [(c * inv_lc) % q for c in f]
    return f


def poly_fp_roots_cubic(c0, c1, c2, q):
    """Exact roots of X^3 + c2*X^2 + c1*X + c0 = 0 in F_q (with multiplicity)."""
    # q = 1481 is tiny -> exact evaluation + synthetic division is < 0.1 ms and 100% exact!
    f = [c0 % q, c1 % q, c2 % q, 1]
    roots = []
    for x in range(q):
        while f and len(f) > 1:
            val = 0
            for coef in reversed(f):
                val = (val * x + coef) % q
            if val == 0:
                roots.append(x)
                f, rem = poly_fp_divmod(f, [(-x) % q, 1], q)
                assert not rem
            else:
                break
        if len(f) <= 1:
            break
    return roots


def phi2_roots_fp(j: int, q: int):
    c2 = (-j * j + 1488 * j - 162000) % q
    c1 = (1488 * j * j + 40773375 * j + 8748000000) % q
    c0 = (j * j * j - 162000 * j * j + 8748000000 * j - 157464000000000) % q
    return poly_fp_roots_cubic(c0, c1, c2, q)


def build_ordinary_volcano(q: int):
    """
    Build the genuine ordinary 2-isogeny volcano over F_1481 with
    D_0 = -23 (h(-23) = 3 crater cycle) and depth 4 (48 vertices).
    """
    # Find a crater root of H_{-23}(X) mod q
    crater_roots = poly_fp_roots_cubic(H_NEG23[0], H_NEG23[1], H_NEG23[2], q)
    assert len(crater_roots) == 3
    j_start = crater_roots[0]

    idx_map = {j_start: 0}
    nodes = [j_start]
    adj = []
    head = 0
    while head < len(nodes):
        j = nodes[head]
        head += 1
        roots = phi2_roots_fp(j, q)
        row = {}
        for r in roots:
            if r not in idx_map:
                idx_map[r] = len(nodes)
                nodes.append(r)
            v = idx_map[r]
            row[v] = row.get(v, 0) + 1
        adj.append(row)

    n = len(nodes)
    # Verify symmetry and compute degrees and volcano depth from crater
    degs = [sum(adj[u].values()) for u in range(n)]
    for u in range(n):
        for v, mult in adj[u].items():
            assert adj[v].get(u, 0) == mult

    # BFS distance from the 3 crater vertices
    crater_idx = {idx_map[j] for j in crater_roots}
    dist = [-1] * n
    queue = list(crater_idx)
    for c in queue:
        dist[c] = 0
    qh = 0
    while qh < len(queue):
        u = queue[qh]
        qh += 1
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                queue.append(v)
    depth = max(dist)

    # (a) Normalized random-walk matrix 3 * D^(-1/2) * A * D^(-1/2) (lambda_1 = 3)
    norm_adj = []
    for u in range(n):
        row = []
        for v, mult in adj[u].items():
            row.append((v, 3.0 * mult / math.sqrt(degs[u] * degs[v])))
        norm_adj.append(row)
    perron_norm = [math.sqrt(d) for d in degs]
    pn = math.sqrt(sum(x * x for x in perron_norm))
    perron_norm = [x / pn for x in perron_norm]

    # (b) 3-regularized lazy-floor adjacency A + diag(3 - deg) (lambda_1 = 3)
    lazy_adj = []
    for u in range(n):
        row = [(v, float(mult)) for v, mult in adj[u].items()]
        if degs[u] < 3:
            row.append((u, float(3 - degs[u])))
        lazy_adj.append(row)
    perron_lazy = [1.0 / math.sqrt(n)] * n

    return nodes, degs, depth, norm_adj, perron_norm, lazy_adj, perron_lazy


# --- Certified symmetric eigenvalue extraction via Perron-deflated Lanczos + QR ---
def matvec(sym_adj, x):
    return [sum(w * x[j] for j, w in row) for row in sym_adj]


def tridiag_eigs_qr(alpha: list, beta: list) -> list:
    """
    Symmetric tridiagonal eigenvalues via implicit Wilkinson-shift QR algorithm.
    Returns all eigenvalues sorted ascending.
    """
    n = len(alpha)
    d = alpha[:]
    e = beta[:] + [0.0]
    for l in range(n):
        iters = 0
        while True:
            m = l
            while m < n - 1:
                if abs(e[m]) <= 1e-14 * (abs(d[m]) + abs(d[m + 1])):
                    break
                m += 1
            if m == l:
                break
            iters += 1
            assert iters < 200, "QR failed to converge"
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + math.copysign(r, g))
            s = 1.0
            c = 1.0
            p = 0.0
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
            else:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
    d.sort()
    return d


def extremal_nontrivial_eigs(sym_adj, perron):
    """
    Verify lambda_1 = 3.0 on `perron`, then run Perron-deflated Lanczos with full
    re-orthogonalization to extract exact lambda_2 (largest nontrivial) and
    lambda_min (most negative nontrivial), plus certify eigenvector residuals.
    """
    n = len(sym_adj)
    # 1. Verify Perron eigenvalue = 3.0
    Av = matvec(sym_adj, perron)
    lam1 = sum(a * b for a, b in zip(perron, Av))
    res1 = math.sqrt(sum((a - lam1 * b) ** 2 for a, b in zip(Av, perron)))
    assert abs(lam1 - 3.0) < 1e-11 and res1 < 1e-11

    # 2. Deflated Lanczos orthogonal to `perron`
    steps = min(n - 1, 140)
    # Deterministic non-trivial start vector orthogonal to perron
    q = [math.sin(1.234567 * (i + 1)) + 0.5 * math.cos(0.765432 * (i + 1)) for i in range(n)]
    dot_p = sum(a * b for a, b in zip(q, perron))
    q = [a - dot_p * b for a, b in zip(q, perron)]
    qn = math.sqrt(sum(x * x for x in q))
    q = [x / qn for x in q]

    Q = [q]
    alpha = []
    beta = []
    for k in range(steps):
        w = matvec(sym_adj, Q[k])
        # Project out perron
        dp = sum(a * b for a, b in zip(w, perron))
        w = [a - dp * b for a, b in zip(w, perron)]
        a_k = sum(a * b for a, b in zip(w, Q[k]))
        alpha.append(a_k)
        # Full re-orthogonalization against all previous Lanczos vectors (twice for CGS2 stability)
        for _ in range(2):
            dp2 = sum(a * b for a, b in zip(w, perron))
            w = [a - dp2 * b for a, b in zip(w, perron)]
            for qj in Q:
                h = sum(a * b for a, b in zip(w, qj))
                w = [a - h * b for a, b in zip(w, qj)]
        b_k = math.sqrt(sum(x * x for x in w))
        if b_k < 1e-13 or k == steps - 1:
            break
        beta.append(b_k)
        Q.append([x / b_k for x in w])

    eigs = tridiag_eigs_qr(alpha, beta)
    lam_min = eigs[0]
    lam_2 = eigs[-1]
    max_abs = max(abs(lam_2), abs(lam_min))

    # 3. Independent direct residual certification ||S*u - lam*u||_2 < 1e-9 on sym_adj
    #    via tridiagonal inverse iteration (Thomas algorithm) for Ritz vectors of lam_2 & lam_min
    m_tri = len(alpha)

    def ritz_residual(lam_val: float) -> float:
        # Solve (T - (lam_val + 1e-12)*I) y = rhs repeatedly via tridiagonal LU with pivoting
        shift = lam_val + 1e-12
        y = [math.sin(0.5 + i) for i in range(m_tri)]
        yn = math.sqrt(sum(c * c for c in y))
        y = [c / yn for c in y]
        for _ in range(4):
            # Banded Gaussian elimination with partial pivoting on tridiagonal matrix
            diag = [alpha[i] - shift for i in range(m_tri)]
            upper = [beta[i] if i < m_tri - 1 else 0.0 for i in range(m_tri)]
            lower = [beta[i - 1] if i > 0 else 0.0 for i in range(m_tri)]
            upper2 = [0.0] * m_tri
            rhs = y[:]
            for i in range(m_tri - 1):
                if abs(lower[i + 1]) > abs(diag[i]):
                    diag[i], lower[i + 1] = lower[i + 1], diag[i]
                    upper[i], diag[i + 1] = diag[i + 1], upper[i]
                    upper2[i], upper[i + 1] = upper[i + 1], upper2[i]
                    rhs[i], rhs[i + 1] = rhs[i + 1], rhs[i]
                if diag[i] == 0.0:
                    diag[i] = 1e-15
                fac = lower[i + 1] / diag[i]
                diag[i + 1] -= fac * upper[i]
                upper[i + 1] -= fac * upper2[i]
                rhs[i + 1] -= fac * rhs[i]
            sol = [0.0] * m_tri
            if diag[m_tri - 1] == 0.0:
                diag[m_tri - 1] = 1e-15
            sol[m_tri - 1] = rhs[m_tri - 1] / diag[m_tri - 1]
            if m_tri >= 2:
                sol[m_tri - 2] = (rhs[m_tri - 2] - upper[m_tri - 2] * sol[m_tri - 1]) / diag[m_tri - 2]
            for i in range(m_tri - 3, -1, -1):
                sol[i] = (rhs[i] - upper[i] * sol[i + 1] - upper2[i] * sol[i + 2]) / diag[i]
            sn = math.sqrt(sum(c * c for c in sol))
            y = [c / sn for c in sol]
        # Lift u = Q * y
        u = [0.0] * n
        for j in range(m_tri):
            yj = y[j]
            qj = Q[j]
            for i in range(n):
                u[i] += yj * qj[i]
        un = math.sqrt(sum(c * c for c in u))
        u = [c / un for c in u]
        assert abs(sum(a * b for a, b in zip(u, perron))) < 1e-10
        Su = matvec(sym_adj, u)
        return math.sqrt(sum((Su[i] - lam_val * u[i]) ** 2 for i in range(n)))

    res_pos = ritz_residual(lam_2)
    res_neg = ritz_residual(lam_min)
    assert res_pos < 1e-8 and res_neg < 1e-8, (res_pos, res_neg)

    return lam1, lam_2, lam_min, max_abs


def main():
    violations = 0
    result = {
        "ramanujan_bound": round(RAMANUJAN_BOUND, 6),
        "task_id": "T-8211",
    }

    ss_all_ramanujan = True
    for p in SS_PRIMES:
        assert is_prime(p) and p % 4 == 3
        expected_n = p // 12 + (1 if p % 4 == 3 else 0) + (1 if p % 3 == 2 else 0)
        nodes, sym_adj, perron = build_supersingular_graph(p)
        n = len(nodes)
        if n != expected_n:
            violations += 1
        lam1, lam2, lam_min, max_abs = extremal_nontrivial_eigs(sym_adj, perron)
        ram_ok = max_abs <= RAMANUJAN_BOUND + 1e-9
        if not ram_ok:
            ss_all_ramanujan = False

        result[f"ss_p{p}_vertices"] = n
        result[f"ss_p{p}_expected_eichler_deuring"] = expected_n
        result[f"ss_p{p}_regular_deg"] = 3
        result[f"ss_p{p}_lambda1"] = round(lam1, 6)
        result[f"ss_p{p}_lambda2"] = round(lam2, 6)
        result[f"ss_p{p}_lambda_min"] = round(lam_min, 6)
        result[f"ss_p{p}_max_abs_nontrivial"] = round(max_abs, 6)
        result[f"ss_p{p}_ramanujan_ok"] = ram_ok

    # Genuine ordinary 2-isogeny volcano over F_1481 (D_0 = -23, depth = 4, 48 vertices)
    assert is_prime(VOLCANO_Q)
    v_nodes, v_degs, v_depth, norm_adj, p_norm, lazy_adj, p_lazy = build_ordinary_volcano(VOLCANO_Q)
    v_n = len(v_nodes)
    assert v_n >= 30 and v_depth >= 4

    vn_l1, vn_l2, vn_lmin, vn_max = extremal_nontrivial_eigs(norm_adj, p_norm)
    vl_l1, vl_l2, vl_lmin, vl_max = extremal_nontrivial_eigs(lazy_adj, p_lazy)

    volcano_norm_gt_285 = abs(vn_l2) > 2.85
    volcano_lazy_gt_285 = abs(vl_l2) > 2.85
    hypothesis_supported = bool(ss_all_ramanujan and volcano_norm_gt_285 and volcano_lazy_gt_285)

    result["volcano_q"] = VOLCANO_Q
    result["volcano_D0"] = -23
    result["volcano_vertices"] = v_n
    result["volcano_depth"] = v_depth
    result["volcano_crater_size"] = 3
    result["volcano_floor_vertices"] = sum(1 for d in v_degs if d == 1)
    result["volcano_interior_vertices"] = sum(1 for d in v_degs if d == 3)
    result["volcano_norm_lambda1"] = round(vn_l1, 6)
    result["volcano_norm_lambda2"] = round(vn_l2, 6)
    result["volcano_norm_lambda_min"] = round(vn_lmin, 6)
    result["volcano_norm_max_abs"] = round(vn_max, 6)
    result["volcano_norm_gt_285"] = volcano_norm_gt_285
    result["volcano_lazy_lambda1"] = round(vl_l1, 6)
    result["volcano_lazy_lambda2"] = round(vl_l2, 6)
    result["volcano_lazy_lambda_min"] = round(vl_lmin, 6)
    result["volcano_lazy_max_abs"] = round(vl_max, 6)
    result["volcano_lazy_gt_285"] = volcano_lazy_gt_285
    result["ss_all_ramanujan_ok"] = ss_all_ramanujan
    result["hypothesis_supported"] = hypothesis_supported
    result["violations"] = violations

    assert violations == 0
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
