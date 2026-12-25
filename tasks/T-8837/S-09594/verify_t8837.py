#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8837:
Supersingular 2-isogeny graph Ramanujan bound |lambda_2| <= 2*sqrt(2)
and diameter bound diam(G) <= ceil(2*log_2(N)) for all primes
p == 11 (mod 12) in [107, 719].

For every prime p == 11 (mod 12) in [107, 719]:
  1. Implements exact F_{p^2} = F_p[i]/(i^2 + 1) arithmetic (valid since
     p == 3 mod 4) and exact cubic root finding with multiplicities for
     Phi_2(j, Y) = 0 via gcd(f, f'), deterministic Cantor-Zassenhaus
     splitting, and F_{p^2} quadratic formula.
  2. BFS-enumerates the full connected supersingular 2-isogeny graph
     starting from j = 0, verifying exact vertex count N = floor(p/12) + 2,
     exact out-degree 3 at every vertex (including multiplicities), and
     inclusion of both j = 0 and j = 1728.
  3. Verifies exact detailed-balance symmetry W * A = A^T * W with
     automorphism weights w_0 = 1/3, w_1728 = 1/2, w_j = 1 otherwise
     (Brandt matrix B(2)), forms the similar real symmetric matrix
     S = W^{1/2} A W^{-1/2}, and computes all N eigenvalues to ~1e-13
     accuracy via symmetric Jacobi diagonalization (verifying lambda_1 = 3
     and extracting the non-trivial spectral radius |lambda_2| = max_{i>=2} |lambda_i|).
  4. Computes the exact graph diameter via all-pairs BFS and tests:
       - |lambda_2| <= 2*sqrt(2) (~ 2.828427)
       - diam(G) <= ceil(2*log_2(N))

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON. Finite arithmetic
and spectral graph verification only; makes no ECDLP security claim.
"""
import json
import math
import sys
import time
from collections import deque

SEED = 8837
P_MIN = 107
P_MAX = 719
RAMANUJAN_BOUND = 2.0 * math.sqrt(2.0)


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


# F_{p^2} = F_p[i]/(i^2 + 1) arithmetic (p == 3 mod 4)
def f2_add(a, b, p):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def f2_sub(a, b, p):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def f2_neg(a, p):
    return ((-a[0]) % p, (-a[1]) % p)


def f2_mul(a, b, p):
    return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def f2_inv(a, p):
    den = (a[0] * a[0] + a[1] * a[1]) % p
    inv = pow(den, -1, p)
    return ((a[0] * inv) % p, (-a[1] * inv) % p)


def f2_pow(a, e, p):
    res = (1, 0)
    base = a
    n = e
    while n > 0:
        if n & 1:
            res = f2_mul(res, base, p)
        base = f2_mul(base, base, p)
        n >>= 1
    return res


def fp_sqrt(n, p):
    """Exact square root mod p for p == 3 (mod 4)."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    return pow(n, (p + 1) // 4, p)


def f2_sqrt(a, p):
    """Exact square root in F_{p^2} = F_p[i]/(i^2 + 1) for p == 3 (mod 4)."""
    a0, a1 = a
    if a0 == 0 and a1 == 0:
        return (0, 0)
    if a1 == 0:
        r = fp_sqrt(a0, p)
        if r is not None:
            return (r, 0)
        # a0 is non-square => -a0 is square => sqrt(a0) = sqrt(-a0) * i
        r2 = fp_sqrt((-a0) % p, p)
        assert r2 is not None
        return (0, r2)
    norm = (a0 * a0 + a1 * a1) % p
    s = fp_sqrt(norm, p)
    if s is None:
        return None
    inv2 = (p + 1) // 2
    x2 = ((a0 + s) * inv2) % p
    x = fp_sqrt(x2, p)
    if x is None:
        x2 = ((a0 - s) * inv2) % p
        x = fp_sqrt(x2, p)
    assert x is not None and x != 0
    y = (a1 * pow((2 * x) % p, -1, p)) % p
    assert f2_mul((x, y), (x, y), p) == a
    return (x, y)


# Polynomials over F_{p^2}: list of coefficients [c0, c1, ..., cd], normalized
def poly_norm(f):
    f = list(f)
    while f and f[-1] == (0, 0):
        f.pop()
    return f


def poly_monic(f, p):
    f = poly_norm(f)
    if not f:
        return []
    inv = f2_inv(f[-1], p)
    return [f2_mul(c, inv, p) for c in f]


def poly_divmod(a, b, p):
    a = poly_norm(a)
    b = poly_norm(b)
    db = len(b) - 1
    inv_lb = f2_inv(b[-1], p)
    q = [(0, 0)] * max(0, len(a) - db)
    while len(a) - 1 >= db and a:
        shift = len(a) - 1 - db
        coef = f2_mul(a[-1], inv_lb, p)
        q[shift] = coef
        for i in range(db + 1):
            a[shift + i] = f2_sub(a[shift + i], f2_mul(coef, b[i], p), p)
        a = poly_norm(a)
    return poly_norm(q), a


def poly_mul_mod(a, b, mod_poly, p):
    if not a or not b:
        return []
    res = [(0, 0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == (0, 0):
            continue
        for j, cb in enumerate(b):
            if cb == (0, 0):
                continue
            res[i + j] = f2_add(res[i + j], f2_mul(ca, cb, p), p)
    _, rem = poly_divmod(res, mod_poly, p)
    return rem


def poly_pow_mod(base, exp, mod_poly, p):
    res = [(1, 0)]
    cur = base
    n = exp
    while n > 0:
        if n & 1:
            res = poly_mul_mod(res, cur, mod_poly, p)
        cur = poly_mul_mod(cur, cur, mod_poly, p)
        n >>= 1
    return res


def poly_gcd(a, b, p):
    a = poly_norm(a)
    b = poly_norm(b)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    return poly_monic(a, p)


def poly_deriv(f, p):
    res = []
    for i in range(1, len(f)):
        res.append(((f[i][0] * i) % p, (f[i][1] * i) % p))
    return poly_norm(res)


def poly_eval(f, x, p):
    acc = (0, 0)
    for c in reversed(f):
        acc = f2_add(f2_mul(acc, x, p), c, p)
    return acc


def roots_splitting_poly(f, p):
    """Find all roots (with multiplicities) of a completely splitting polynomial
    of degree <= 3 over F_{p^2}."""
    f = poly_monic(f, p)
    deg = len(f) - 1
    if deg <= 0:
        return []
    if deg == 1:
        return [f2_neg(f[0], p)]
    if deg == 2:
        # Y^2 + c1*Y + c0 = 0
        c0, c1 = f[0], f[1]
        four = (4 % p, 0)
        disc = f2_sub(f2_mul(c1, c1, p), f2_mul(four, c0, p), p)
        s = f2_sqrt(disc, p)
        assert s is not None
        inv2 = ((p + 1) // 2, 0)
        r1 = f2_mul(f2_sub(s, c1, p), inv2, p)
        r2 = f2_mul(f2_sub(f2_neg(s, p), c1, p), inv2, p)
        return [r1, r2]

    # Degree 3: first check repeated roots via gcd(f, f')
    fp = poly_deriv(f, p)
    g = poly_gcd(f, fp, p)
    if len(g) - 1 >= 1:
        q, rem = poly_divmod(f, g, p)
        assert not rem
        return roots_splitting_poly(g, p) + roots_splitting_poly(q, p)

    # Square-free splitting cubic over F_{p^2}: Cantor-Zassenhaus with deterministic shifts
    exp = (p * p - 1) // 2
    for s0 in range(p):
        for s1 in range(p):
            shift = (s0, s1)
            # Compute (Y + shift)^((p^2 - 1)/2) - 1 mod f(Y)
            h = poly_pow_mod([shift, (1, 0)], exp, f, p)
            if not h:
                h = [(p - 1, 0)]
            else:
                h[0] = f2_sub(h[0], (1, 0), p)
                h = poly_norm(h)
            g = poly_gcd(f, h, p)
            dg = len(g) - 1
            if 1 <= dg < deg:
                q, rem = poly_divmod(f, g, p)
                assert not rem
                return roots_splitting_poly(g, p) + roots_splitting_poly(q, p)
    raise RuntimeError(f"Failed to split cubic over F_{p}^2")


def phi2_neighbors(j, p):
    """Return the 3 roots (with multiplicities) of Phi_2(j, Y) = 0 in F_{p^2}."""
    j2 = f2_mul(j, j, p)
    j3 = f2_mul(j2, j, p)

    def sc(k, a):
        km = k % p
        return ((km * a[0]) % p, (km * a[1]) % p)

    c3 = (1, 0)
    c2 = f2_add(f2_add(f2_neg(j2, p), sc(1488, j), p), ((-162000) % p, 0), p)
    c1 = f2_add(f2_add(sc(1488, j2), sc(40773375, j), p), (8748000000 % p, 0), p)
    c0 = f2_add(
        f2_add(f2_add(j3, sc(-162000, j2), p), sc(8748000000, j), p),
        ((-157464000000000) % p, 0),
        p,
    )
    f = [c0, c1, c2, c3]
    roots = roots_splitting_poly(f, p)
    assert len(roots) == 3
    for r in roots:
        assert poly_eval(f, r, p) == (0, 0)
    return roots


def jacobi_symmetric_eigenvalues(M):
    """Exact classical Jacobi eigenvalue algorithm for an N x N real symmetric matrix."""
    n = len(M)
    A = [list(row) for row in M]
    for _ in range(100 * n * n):
        # Find largest off-diagonal element
        max_val = 0.0
        p_i, q_i = 0, 1
        for i in range(n):
            row = A[i]
            for j in range(i + 1, n):
                v = abs(row[j])
                if v > max_val:
                    max_val = v
                    p_i, q_i = i, j
        if max_val < 1e-13:
            break
        app = A[p_i][p_i]
        aqq = A[q_i][q_i]
        apq = A[p_i][q_i]
        tau = (aqq - app) / (2.0 * apq)
        if tau >= 0.0:
            t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
        else:
            t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        A[p_i][p_i] = app - t * apq
        A[q_i][q_i] = aqq + t * apq
        A[p_i][q_i] = 0.0
        A[q_i][p_i] = 0.0
        for r in range(n):
            if r != p_i and r != q_i:
                arp = A[r][p_i]
                arq = A[r][q_i]
                A[r][p_i] = c * arp - s * arq
                A[p_i][r] = A[r][p_i]
                A[r][q_i] = s * arp + c * arq
                A[q_i][r] = A[r][q_i]
    return sorted((A[i][i] for i in range(n)), reverse=True)


def graph_diameter(adj_sets):
    n = len(adj_sets)
    diam = 0
    for src in range(n):
        dist = [-1] * n
        dist[src] = 0
        q = deque([src])
        seen = 1
        while q:
            u = q.popleft()
            du = dist[u]
            for v in adj_sets[u]:
                if dist[v] == -1:
                    dist[v] = du + 1
                    seen += 1
                    if du + 1 > diam:
                        diam = du + 1
                    q.append(v)
        assert seen == n
    return diam


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = [p for p in range(P_MIN, P_MAX + 1) if p % 12 == 11 and is_prime(p)]

    out = {
        "task": "T-8837",
        "seed": SEED,
        "p_min": P_MIN,
        "p_max": P_MAX,
        "primes_tested": len(primes),
        "ramanujan_bound": round(RAMANUJAN_BOUND, 6),
        "no_ecdlp_security_claim": True,
    }

    vertex_count_ok = 0
    degree3_ok = 0
    detailed_balance_ok = 0
    ramanujan_ok = 0
    diameter_ok = 0
    max_lambda2 = 0.0
    min_margin = 999.0

    print(
        "| p | N | Expected N | Diam | ceil(2*log2 N) | |lambda_2| | Margin (2*sqrt(2)-|l2|) | Ramanujan | Diam OK |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---:|---|---|", file=sys.stderr)

    for p in primes:
        j0 = (0, 0)
        j1728 = (1728 % p, 0)

        # BFS enumeration from j = 0
        idx_map = {j0: 0}
        nodes = [j0]
        neighbors_list = []
        head = 0
        while head < len(nodes):
            u = nodes[head]
            head += 1
            nbrs = phi2_neighbors(u, p)
            neighbors_list.append(nbrs)
            for v in nbrs:
                if v not in idx_map:
                    idx_map[v] = len(nodes)
                    nodes.append(v)

        N = len(nodes)
        expected_N = p // 12 + 2
        n_ok = (N == expected_N and j1728 in idx_map)
        if n_ok:
            vertex_count_ok += 1
        else:
            violations += 1

        # Build directed adjacency matrix A (exact Brandt matrix B(2)) and undirected neighbor sets
        A = [[0] * N for _ in range(N)]
        adj_sets = [set() for _ in range(N)]
        deg_ok = True
        for u_idx, nbrs in enumerate(neighbors_list):
            if len(nbrs) != 3:
                deg_ok = False
            for v in nbrs:
                v_idx = idx_map[v]
                A[u_idx][v_idx] += 1
                adj_sets[u_idx].add(v_idx)
                adj_sets[v_idx].add(u_idx)
        if deg_ok and all(sum(row) == 3 for row in A):
            degree3_ok += 1
        else:
            violations += 1

        # Automorphism weights w_j = 1 / |Aut(E_j) / {+-1}|: 1/3 for j=0, 1/2 for j=1728, 1 else
        weights = []
        for v in nodes:
            if v == j0:
                weights.append(1.0 / 3.0)
            elif v == j1728:
                weights.append(1.0 / 2.0)
            else:
                weights.append(1.0)

        # Verify exact detailed balance: w_u * A[u][v] == w_v * A[v][u]
        db_ok = True
        for i in range(N):
            for j_i in range(N):
                if abs(weights[i] * A[i][j_i] - weights[j_i] * A[j_i][i]) > 1e-12:
                    db_ok = False
                    break
            if not db_ok:
                break
        if db_ok:
            detailed_balance_ok += 1
        else:
            violations += 1

        # Symmetric similar matrix S = W^{1/2} A W^{-1/2} has identical eigenvalues to A
        sqrt_w = [math.sqrt(w) for w in weights]
        S = [
            [sqrt_w[i] * A[i][j_i] / sqrt_w[j_i] for j_i in range(N)]
            for i in range(N)
        ]
        eigs = jacobi_symmetric_eigenvalues(S)
        # Verify top eigenvalue is 3.0
        if abs(eigs[0] - 3.0) > 1e-9:
            violations += 1
        lam2 = max(abs(e) for e in eigs[1:])
        margin = RAMANUJAN_BOUND - lam2
        ram_ok = (lam2 <= RAMANUJAN_BOUND + 1e-12)
        if ram_ok:
            ramanujan_ok += 1
        else:
            violations += 1
        max_lambda2 = max(max_lambda2, lam2)
        min_margin = min(min_margin, margin)

        diam = graph_diameter(adj_sets)
        diam_bound = math.ceil(2.0 * math.log2(N))
        d_ok = (diam <= diam_bound)
        if d_ok:
            diameter_ok += 1

        print(
            f"| {p} | {N} | {expected_N} | {diam} | {diam_bound} | {lam2:.6f} | {margin:+.6f} | {ram_ok} | {d_ok} |",
            file=sys.stderr,
        )

        out.update({
            f"p{p}_N": N,
            f"p{p}_diam": diam,
            f"p{p}_diam_bound": diam_bound,
            f"p{p}_diam_ok": d_ok,
            f"p{p}_lambda2": round(lam2, 6),
            f"p{p}_margin": round(margin, 6),
            f"p{p}_ramanujan_ok": ram_ok,
        })

    hypothesis_holds = (
        violations == 0
        and vertex_count_ok == len(primes)
        and degree3_ok == len(primes)
        and detailed_balance_ok == len(primes)
        and ramanujan_ok == len(primes)
        and diameter_ok == len(primes)
    )
    out.update({
        "vertex_count_ok": vertex_count_ok,
        "degree3_ok": degree3_ok,
        "detailed_balance_ok": detailed_balance_ok,
        "ramanujan_ok": ramanujan_ok,
        "diameter_ok": diameter_ok,
        "max_lambda2": round(max_lambda2, 6),
        "min_ramanujan_margin": round(min_margin, 6),
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": (
            violations == 0
            and vertex_count_ok == len(primes)
            and degree3_ok == len(primes)
            and detailed_balance_ok == len(primes)
            and ramanujan_ok == len(primes)
        ),
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8837 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
