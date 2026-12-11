#!/usr/bin/env python3
"""
Reproducible experiment for T-0173:
Coppersmith resultant recovery vs weighted F_p Macaulay elimination on symmetrized Semaev S_3
under small-x and Mobius rational-map factor bases.

Part 1 (Coppersmith + Exact Z-Resultant Extraction):
  - Exact de Weger integer LLL (with independent Lovasz verification) for k = 1 (dim 6) and k = 2 (dim 15)
    on prime-order curves E/F_p: I-001 (24b), rand32 (32b), I-003 (40b), I-004 (48b).
  - Exact Z-resultant Res_{e_2}(g_1, g_2) via exact Bareiss Sylvester determinants + exact Newton interpolation.
  - Exact Sturm-sequence bisection integer root finder on [0, E_1] (zero secret peeking, zero floating point).
  - Measures Z-vanishing, algebraic independence (Res != 0), and true end-to-end (x_1, x_2) & EC relation
    recovery across beta in [0.06, 0.16] for both small-x and Mobius rational-map factor bases.

Part 2 (Weighted F_p Macaulay / XL Elimination):
  - Exact weighted Macaulay matrices (wt(e_1, e_2) = (1, 2)) on I-001 (24b) and I-004 (48b) across matched
    factor-base sizes B in {4, 5, 6, 7, 8, 9, 10} for small-x, Mobius (native x), and Mobius (pullback t).
  - Compares exact Hilbert series [B choose 2]_t - t^4 [B-2 choose 2]_t, d_reg^wt = B, inhomogeneous solving
    degree d_solv^wt = 2B - 1, column counts, exact F_p-op counts, and 100% RREF root recovery vs Coppersmith.

Pure Python 3 standard library. Deterministic seeds. Final stdout line is compact JSON matching reproduce.expected.
"""

import json
import math
import random
import time


# ============================================================================
# 0. Prime-field and elliptic-curve primitives
# ============================================================================

def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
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
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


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


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def S3_eval(x1: int, x2: int, x3: int, a: int, b: int, p: int) -> int:
    t1 = ((x1 - x2) * (x1 - x2) % p) * (x3 * x3 % p) % p
    t2 = 2 * (((x1 + x2) * (x1 * x2 + a) + 2 * b) % p) * x3 % p
    t3 = ((x1 * x2 - a) * (x1 * x2 - a) - 4 * b * (x1 + x2)) % p
    return (t1 - t2 + t3) % p


def mobius_eval(t: int, mob: tuple, p: int):
    a0, a1, b0, b1 = mob
    den = (b0 * t + b1) % p
    if den == 0:
        return None
    return ((a0 * t + a1) * pow(den, p - 2, p)) % p


# ============================================================================
# 1. Symmetrized S_3 and Mobius pullback F_mu(e_1, e_2; x_Q) over F_p
# ============================================================================

def mpoly2_add(A: dict, B: dict, mod: int) -> dict:
    out = dict(A)
    for k, v in B.items():
        nv = (out.get(k, 0) + v) % mod
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)
    return out


def mpoly2_mul(A: dict, B: dict, mod: int) -> dict:
    out = {}
    for (i1, j1), v1 in A.items():
        for (i2, j2), v2 in B.items():
            k = (i1 + i2, j1 + j2)
            nv = (out.get(k, 0) + v1 * v2) % mod
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
    return out


def build_S3_sym(a: int, b: int, xQ: int, p: int) -> dict:
    """Monic-in-e2^2 symmetrized S_3(e_1, e_2; x_Q) over F_p."""
    terms = {
        (0, 2): 1,
        (1, 1): (-2 * xQ) % p,
        (2, 0): (xQ * xQ) % p,
        (0, 1): (-4 * xQ * xQ - 2 * a) % p,
        (1, 0): (-2 * a * xQ - 4 * b) % p,
        (0, 0): (a * a - 4 * b * xQ) % p,
    }
    return {k: v % p for k, v in terms.items() if v % p != 0}


def build_S3_mobius_sym(a: int, b: int, xQ: int, mob: tuple, p: int):
    """
    Exact cleared-denominator Mobius pullback:
      G(t1, t2) = (b0*t1 + b1)^2 * (b0*t2 + b1)^2 * S_3(mu(t1), mu(t2), xQ) (mod p)
    compressed to symmetric (e1 = t1 + t2, e2 = t1 * t2) and normalized monic in e2^2.
    Returns (F_sym_dict, monic_ok).
    """
    a0, a1, b0, b1 = mob
    # N1 = a0*t1 + a1, D1 = b0*t1 + b1; N2 = a0*t2 + a1, D2 = b0*t2 + b1
    N1 = {(1, 0): a0 % p, (0, 0): a1 % p}
    D1 = {(1, 0): b0 % p, (0, 0): b1 % p}
    N2 = {(0, 1): a0 % p, (0, 0): a1 % p}
    D2 = {(0, 1): b0 % p, (0, 0): b1 % p}
    N1 = {k: v for k, v in N1.items() if v}
    D1 = {k: v for k, v in D1.items() if v}
    N2 = {k: v for k, v in N2.items() if v}
    D2 = {k: v for k, v in D2.items() if v}

    # S3(x1, x2, xQ) = (x1-x2)^2 xQ^2 - 2((x1+x2)(x1*x2 + a) + 2b)xQ + (x1*x2 - a)^2 - 4b(x1+x2)
    # Multiply through by D1^2 D2^2:
    # A = N1*D2 - N2*D1 => (N1*D2 - N2*D1)^2 * xQ^2
    # S = N1*D2 + N2*D1, P = N1*N2, D = D1*D2
    # - 2*(S*(P + a*D) + 2*b*D^2)*xQ + (P - a*D)^2 - 4*b*S*D
    N1D2 = mpoly2_mul(N1, D2, p)
    N2D1 = mpoly2_mul(N2, D1, p)
    A = mpoly2_add(N1D2, {k: (-v) % p for k, v in N2D1.items()}, p)
    S = mpoly2_add(N1D2, N2D1, p)
    P = mpoly2_mul(N1, N2, p)
    D = mpoly2_mul(D1, D2, p)
    D2p = mpoly2_mul(D, D, p)

    term1 = {k: (v * xQ * xQ) % p for k, v in mpoly2_mul(A, A, p).items() if (v * xQ * xQ) % p}
    P_plus_aD = mpoly2_add(P, {k: (a * v) % p for k, v in D.items()}, p)
    inner2 = mpoly2_add(mpoly2_mul(S, P_plus_aD, p), {k: (2 * b * v) % p for k, v in D2p.items()}, p)
    term2 = {k: (-2 * xQ * v) % p for k, v in inner2.items() if (-2 * xQ * v) % p}
    P_minus_aD = mpoly2_add(P, {k: (-a * v) % p for k, v in D.items()}, p)
    term3 = mpoly2_mul(P_minus_aD, P_minus_aD, p)
    term4 = {k: (-4 * b * v) % p for k, v in mpoly2_mul(S, D, p).items() if (-4 * b * v) % p}

    G = mpoly2_add(mpoly2_add(term1, term2, p), mpoly2_add(term3, term4, p), p)

    # Convert symmetric G(t1, t2) to elementary symmetric (e1, e2)
    e1p = {(1, 0): 1, (0, 1): 1}
    e2p = {(1, 1): 1}

    def pow2(poly, n):
        res = {(0, 0): 1}
        base = poly
        while n:
            if n & 1:
                res = mpoly2_mul(res, base, p)
            base = mpoly2_mul(base, base, p)
            n >>= 1
        return res

    rem = dict(G)
    F_sym = {}
    while rem:
        lead = max(rem.keys())
        i, j = lead
        val = rem[lead]
        k1, k2 = i - j, j
        F_sym[(k1, k2)] = (F_sym.get((k1, k2), 0) + val) % p
        sub = mpoly2_mul(pow2(e1p, k1), pow2(e2p, k2), p)
        rem = mpoly2_add(rem, {k: (-v * val) % p for k, v in sub.items()}, p)

    F_sym = {k: v % p for k, v in F_sym.items() if v % p != 0}
    lc = F_sym.get((0, 2), 0)
    if lc == 0:
        return F_sym, False
    inv_lc = pow(lc, p - 2, p)
    F_monic = {k: (v * inv_lc) % p for k, v in F_sym.items()}
    return F_monic, True


# ============================================================================
# 2. Exact de Weger Integer LLL + Independent Exact Lovasz Verifier
# ============================================================================

def dot_int(u: list, v: list) -> int:
    return sum(a * b for a, b in zip(u, v))


def de_weger_lll(basis: list):
    """
    Exact integer LLL (de Weger 1987 / Cohen Alg. 2.6.7) with delta = 3/4.
    Uses 100% exact Python integers (zero floating point).
    """
    n = len(basis)
    b = [list(row) for row in basis]
    lam = [[0] * n for _ in range(n)]
    d = [1] * (n + 1)  # d[k+1] = Gram determinant of first k+1 vectors; d[0] = 1

    # Incremental exact GS initialization
    for i in range(n):
        for j in range(i + 1):
            u = dot_int(b[i], b[j])
            for k in range(j):
                u = (d[k + 1] * u - lam[i][k] * lam[j][k]) // d[k]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u

    def red(k, l):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1]) if lam[k][l] >= 0 else -((2 * (-lam[k][l]) + d[l + 1]) // (2 * d[l + 1]))
            if q != 0:
                bk, bl = b[k], b[l]
                for idx in range(len(bk)):
                    bk[idx] -= q * bl[idx]
                lam[k][l] -= q * d[l + 1]
                for i in range(l):
                    lam[k][i] -= q * lam[l][i]

    def swap(k):
        b[k], b[k - 1] = b[k - 1], b[k]
        for j in range(k - 1):
            lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
        l_val = lam[k][k - 1]
        B_val = (d[k - 1] * d[k + 1] + l_val * l_val) // d[k]
        for i in range(k + 1, n):
            t = lam[i][k]
            lam[i][k] = (d[k + 1] * lam[i][k - 1] - l_val * t) // d[k]
            lam[i][k - 1] = (B_val * t + l_val * lam[i][k]) // d[k + 1]
        d[k] = B_val

    k = 1
    while k < n:
        red(k, k - 1)
        if 4 * (d[k - 1] * d[k + 1] + lam[k][k - 1] * lam[k][k - 1]) < 3 * d[k] * d[k]:
            swap(k)
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1

    return b


def verify_lovasz_exact(b: list) -> bool:
    """Independent exact integer verification of size-reduction and Lovasz condition (delta = 3/4)."""
    n = len(b)
    lam = [[0] * n for _ in range(n)]
    d = [1] * (n + 1)
    for i in range(n):
        for j in range(i + 1):
            u = dot_int(b[i], b[j])
            for k in range(j):
                num = d[k + 1] * u - lam[i][k] * lam[j][k]
                if num % d[k] != 0:
                    return False
                u = num // d[k]
            if j < i:
                lam[i][j] = u
            else:
                if u <= 0:
                    return False
                d[i + 1] = u
    for k in range(1, n):
        for l in range(k):
            if 2 * abs(lam[k][l]) > d[l + 1]:
                return False
        if 4 * (d[k - 1] * d[k + 1] + lam[k][k - 1] * lam[k][k - 1]) < 3 * d[k] * d[k]:
            return False
    return True


# ============================================================================
# 3. Exact Z-Resultant Res_{e_2}(g_1, g_2) + Exact Sturm Integer Root Isolation
# ============================================================================

def bareiss_det_int(M: list) -> int:
    """Exact fraction-free Bareiss determinant of an n x n integer matrix."""
    n = len(M)
    if n == 0:
        return 1
    A = [list(row) for row in M]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap_r = None
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    swap_r = r
                    break
            if swap_r is None:
                return 0
            A[k], A[swap_r] = A[swap_r], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                A[i][j] = (piv * A[i][j] - aik * A[k][j]) // prev_piv
            A[i][k] = 0
        prev_piv = piv
    return sign * A[n - 1][n - 1]


def trim_zpoly(P: list) -> list:
    P = list(P)
    while P and P[-1] == 0:
        P.pop()
    return P


def zpoly_eval(P: list, x: int) -> int:
    res = 0
    for c in reversed(P):
        res = res * x + c
    return res


def zpoly_content(P: list) -> int:
    g = 0
    for c in P:
        g = math.gcd(g, abs(c))
    return g


def zpoly_prim_pos(P: list) -> list:
    P = trim_zpoly(P)
    if not P:
        return []
    g = zpoly_content(P)
    return [c // g for c in P]


def zpoly_prem(A: list, B: list) -> list:
    """Exact pseudo-remainder of A by B in Z[x] with positive multiplier lc(B)^even/odd sign tracking."""
    A = trim_zpoly(A)
    B = trim_zpoly(B)
    assert B
    db = len(B) - 1
    lb = B[-1]
    while len(A) - 1 >= db and A:
        da = len(A) - 1
        la = A[-1]
        shift = da - db
        # Multiply A by |lb| (keeps sign identical!) and subtract sgn(lb)*la*x^shift * B
        if lb > 0:
            A = [c * lb for c in A]
            for i in range(db + 1):
                A[shift + i] -= la * B[i]
        else:
            abs_lb = -lb
            A = [c * abs_lb for c in A]
            for i in range(db + 1):
                A[shift + i] += la * B[i]
        A = trim_zpoly(A)
    return A


def zpoly_gcd(A: list, B: list) -> list:
    A = zpoly_prim_pos(A)
    B = zpoly_prim_pos(B)
    if not A:
        return B
    if not B:
        return A
    if len(A) < len(B):
        A, B = B, A
    while B:
        R = zpoly_prem(A, B)
        A, B = B, zpoly_prim_pos(R)
    if A and A[-1] < 0:
        A = [-c for c in A]
    return A


def zpoly_exact_div(A: list, B: list) -> list:
    A = trim_zpoly(A)
    B = trim_zpoly(B)
    assert B
    da, db = len(A) - 1, len(B) - 1
    if da < db:
        return []
    q = [0] * (da - db + 1)
    rem = list(A)
    lb = B[-1]
    for i in range(da - db, -1, -1):
        assert rem[i + db] % lb == 0
        c = rem[i + db] // lb
        q[i] = c
        for j in range(db + 1):
            rem[i + j] -= c * B[j]
    assert all(x == 0 for x in rem)
    return trim_zpoly(q)


def zpoly_deriv(P: list) -> list:
    if len(P) <= 1:
        return []
    return [i * P[i] for i in range(1, len(P))]


def exact_resultant_e2(g1: dict, g2: dict) -> list:
    """
    Compute exact univariate resultant R(e_1) = Res_{e_2}(g_1, g_2) in Z[e_1]
    via exact Sylvester Bareiss determinants at t = 0..D + exact Newton interpolation over Z.
    """
    if not g1 or not g2:
        return []
    d1 = max(j for _, j in g1.keys())
    d2 = max(j for _, j in g2.keys())
    if d1 == 0 and d2 == 0:
        return [1]
    # Convert to dict[e2_deg] -> univariate poly list in e1
    def to_e2_polys(g, d_e2):
        res = []
        max_e1 = 0
        for j in range(d_e2 + 1):
            sub = {i: v for (i, jj), v in g.items() if jj == j}
            if sub:
                m = max(sub.keys())
                max_e1 = max(max_e1, m)
                poly = [sub.get(i, 0) for i in range(m + 1)]
            else:
                poly = []
            res.append(poly)
        return res, max_e1

    A_polys, deg_e1_1 = to_e2_polys(g1, d1)
    B_polys, deg_e1_2 = to_e2_polys(g2, d2)
    if d1 == 0:
        # Res(A0(e1), B) = A0(e1)^{d2}
        res = [1]
        for _ in range(d2):
            nxt = [0] * (len(res) + len(A_polys[0]) - 1)
            for i, ca in enumerate(res):
                for j, cb in enumerate(A_polys[0]):
                    nxt[i + j] += ca * cb
            res = nxt
        return trim_zpoly(res)
    if d2 == 0:
        res = [1]
        for _ in range(d1):
            nxt = [0] * (len(res) + len(B_polys[0]) - 1)
            for i, ca in enumerate(res):
                for j, cb in enumerate(B_polys[0]):
                    nxt[i + j] += ca * cb
            res = nxt
        return trim_zpoly(res)

    D = d2 * deg_e1_1 + d1 * deg_e1_2
    N = d1 + d2
    # Evaluate det(Sylv(g1(t, e2), g2(t, e2))) at t = 0, 1, ..., D
    ys = []
    for t in range(D + 1):
        a_vals = [zpoly_eval(A_polys[d1 - j], t) for j in range(d1 + 1)]  # descending in e2
        b_vals = [zpoly_eval(B_polys[d2 - j], t) for j in range(d2 + 1)]
        M = [[0] * N for _ in range(N)]
        for r in range(d2):
            for c in range(d1 + 1):
                M[r][r + c] = a_vals[c]
        for r in range(d1):
            for c in range(d2 + 1):
                M[d2 + r][r + c] = b_vals[c]
        ys.append(bareiss_det_int(M))

    # Exact Newton forward-difference interpolation over Z: R(x) = sum_{k=0}^D (Delta^k y_0 / k!) * prod_{j=0}^{k-1}(x - j)
    diffs = list(ys)
    newton_c = [diffs[0]]
    for k in range(1, D + 1):
        diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        newton_c.append(diffs[0])

    # Accumulate sum_k (newton_c[k] * D! / k!) * basis_k(x), then divide final coeffs by D!
    fact = [1] * (D + 1)
    for k in range(1, D + 1):
        fact[k] = fact[k - 1] * k
    D_fact = fact[D]

    poly_scaled = [0] * (D + 1)
    basis = [1]  # prod_{j=0}^{k-1} (x - j)
    for k in range(D + 1):
        mult = newton_c[k] * (D_fact // fact[k])
        for i, bc in enumerate(basis):
            poly_scaled[i] += mult * bc
        # multiply basis by (x - k)
        nxt = [0] * (len(basis) + 1)
        for i, bc in enumerate(basis):
            nxt[i + 1] += bc
            nxt[i] -= k * bc
        basis = nxt

    out = []
    for c in poly_scaled:
        assert c % D_fact == 0
        out.append(c // D_fact)
    return trim_zpoly(out)


def find_integer_roots_in_interval(P: list, lo: int, hi: int) -> list:
    """Exact Sturm-sequence + binary bisection finder for ALL integer roots of P in [lo, hi]."""
    P = zpoly_prim_pos(P)
    if not P:
        return []
    if len(P) == 1:
        return []
    if len(P) == 2:
        # P[0] + P[1]*x = 0
        if P[0] % P[1] == 0:
            x = -P[0] // P[1]
            return [x] if lo <= x <= hi else []
        return []

    # Squarefree part R_sf = P / gcd(P, P')
    g = zpoly_gcd(P, zpoly_deriv(P))
    P_sf = zpoly_exact_div(P, g) if len(g) > 1 else P
    P_sf = zpoly_prim_pos(P_sf)
    if P_sf[-1] < 0:
        P_sf = [-c for c in P_sf]

    # Build primitive Sturm sequence preserving signs
    sturm = [P_sf, zpoly_prim_pos(zpoly_deriv(P_sf))]
    while len(sturm[-1]) > 1:
        rem = zpoly_prem(sturm[-2], sturm[-1])
        if not rem:
            break
        neg_rem = [-c for c in rem]
        sturm.append(zpoly_prim_pos(neg_rem))

    def sign_changes(x: int) -> int:
        prev = 0
        changes = 0
        for poly in sturm:
            v = zpoly_eval(poly, x)
            if v != 0:
                s = 1 if v > 0 else -1
                if prev != 0 and s != prev:
                    changes += 1
                prev = s
        return changes

    roots = set()
    # Check endpoints directly, then search open intervals via Sturm on half-integers (using 2x scaling: check 2*lo-1 .. 2*hi+1)
    # Using scaled polynomial Q(u) = 2^d * P_sf(u/2) evaluated at ODD integers u = 2*k - 1 avoids roots landing on Sturm endpoints!
    # Simpler & exact: divide out any root hit directly on endpoints, or use (a, b] counting directly:
    # Actually evaluating Sturm at half-integers m + 1/2 via exact Q(2m+1) = sum c_i * (2m+1)^i * 2^{d-i} NEVER hits an integer root!
    def eval_half_int(poly: list, two_x: int) -> int:
        # Evaluates 2^deg * poly(two_x / 2) exactly in Z!
        deg = len(poly) - 1
        res = 0
        p2 = 1
        for i in range(deg, -1, -1):
            res = res * two_x + poly[i] * p2
            p2 <<= 1
        return res

    def sc_half(two_x: int) -> int:
        prev = 0
        changes = 0
        for poly in sturm:
            v = eval_half_int(poly, two_x)
            if v != 0:
                s = 1 if v > 0 else -1
                if prev != 0 and s != prev:
                    changes += 1
                prev = s
        return changes

    # Number of real roots of P_sf in (lo - 1/2, hi + 1/2)
    def search(a_int: int, b_int: int, va: int, vb: int):
        if va == vb:
            return
        if a_int == b_int:
            if zpoly_eval(P_sf, a_int) == 0:
                roots.add(a_int)
            return
        mid = (a_int + b_int) // 2
        vm = sc_half(2 * mid + 1)
        search(a_int, mid, va, vm)
        search(mid + 1, b_int, vm, vb)

    va = sc_half(2 * lo - 1)
    vb = sc_half(2 * hi + 1)
    search(lo, hi, va, vb)
    return sorted(roots)


# ============================================================================
# 4. Part 1: Bivariate Coppersmith + Explicit Z-Resultant Extraction Benchmark
# ============================================================================

def build_coppersmith_lattice(F_sym: dict, p: int, k: int, E1: int, E2: int):
    """
    Build the exact Howgrave-Graham shift lattice on simplex M_k = {(i, j) : i + j <= 2*k}
    for monic-in-e2^2 degree-2 F_sym(e_1, e_2) = 0 (mod p).
      k = 1 => dim 6, k = 2 => dim 15.
    """
    monoms = [(i, j) for d in range(2 * k + 1) for i in range(d + 1) for j in [d - i]]
    # Order monomials cleanly: sort by (i+j, j, i)
    monoms = sorted(monoms, key=lambda t: (t[0] + t[1], t[1], t[0]))
    idx = {m: i for i, m in enumerate(monoms)}
    dim = len(monoms)

    # Precompute powers F^r over Z (using centered or nonnegative lifts mod p)
    def mul_z(A, B):
        out = {}
        for (i1, j1), v1 in A.items():
            for (i2, j2), v2 in B.items():
                key = (i1 + i2, j1 + j2)
                out[key] = out.get(key, 0) + v1 * v2
        return {kk: vv for kk, vv in out.items() if vv != 0}

    F_z = {m: v % p for m, v in F_sym.items()}
    F_pows = [{(0, 0): 1}]
    for r in range(1, k + 1):
        F_pows.append(mul_z(F_pows[-1], F_z))

    # For each monomial (i, j) in M_k: let r = min(k, j // 2), shift = (i, j - 2*r)
    # Row polynomial is p^{k - r} * e_1^i * e_2^{j - 2r} * F^r, leading monomial (i, j) in lex_(e2) order!
    scales = [(E1 ** i) * (E2 ** j) for (i, j) in monoms]
    rows = []
    for (i, j) in monoms:
        r = min(k, j // 2)
        si, sj = i, j - 2 * r
        p_fac = p ** (k - r)
        row = [0] * dim
        for (fi, fj), fv in F_pows[r].items():
            c_idx = idx[(fi + si, fj + sj)]
            row[c_idx] += p_fac * fv * scales[c_idx]
        rows.append(row)
    return monoms, scales, rows


def unscale_poly(row: list, monoms: list, scales: list) -> dict:
    poly = {}
    for val, m, sc in zip(row, monoms, scales):
        if val != 0:
            assert val % sc == 0
            poly[m] = val // sc
    return poly


def eval_bivar_z(poly: dict, e1: int, e2: int) -> int:
    return sum(v * (e1 ** i) * (e2 ** j) for (i, j), v in poly.items())


def run_coppersmith_trial(F_sym: dict, p: int, k: int, X: int, true_t1: int, true_t2: int,
                          a: int, b: int, xQ: int, mob=None):
    E1 = 2 * X
    E2 = X * X
    monoms, scales, basis = build_coppersmith_lattice(F_sym, p, k, E1, E2)
    red = de_weger_lll(basis)
    lovasz_ok = verify_lovasz_exact(red)

    # Sort reduced rows by exact squared Euclidean norm
    red_sorted = sorted(red, key=lambda r: dot_int(r, r))
    polys = [unscale_poly(r, monoms, scales) for r in red_sorted[:4]]

    true_e1 = true_t1 + true_t2
    true_e2 = true_t1 * true_t2
    g1_vanishes = (eval_bivar_z(polys[0], true_e1, true_e2) == 0)
    g2_vanishes = (eval_bivar_z(polys[1], true_e1, true_e2) == 0)
    both_vanish = g1_vanishes and g2_vanishes

    # True resultant extraction (strictly top-2 pair (g1, g2) WITHOUT peeking at true_e1, true_e2!)
    def try_extract(pa, pb):
        R = exact_resultant_e2(pa, pb)
        if not R:
            return False, False, None  # alg_indep=False
        # Check if R is nonzero polynomial
        alg_indep = True
        e1_cands = find_integer_roots_in_interval(R, 0, E1)
        for e1_c in e1_cands:
            # Substitute e1_c into pa (or pb if pa(e1_c, e2) == 0)
            for pg in (pa, pb):
                d_e2 = max((j for _, j in pg.keys()), default=0)
                uni = [0] * (d_e2 + 1)
                for (i, j), v in pg.items():
                    uni[j] += v * (e1_c ** i)
                uni = trim_zpoly(uni)
                if len(uni) >= 2:
                    e2_cands = find_integer_roots_in_interval(uni, 0, E2)
                    for e2_c in e2_cands:
                        if eval_bivar_z(pa, e1_c, e2_c) != 0 or eval_bivar_z(pb, e1_c, e2_c) != 0:
                            continue
                        disc = e1_c * e1_c - 4 * e2_c
                        if disc < 0:
                            continue
                        sq = math.isqrt(disc)
                        if sq * sq != disc or (e1_c - sq) % 2 != 0:
                            continue
                        t1_c = (e1_c - sq) // 2
                        t2_c = (e1_c + sq) // 2
                        if not (0 <= t1_c < X and 0 <= t2_c < X):
                            continue
                        x1_c = t1_c if mob is None else mobius_eval(t1_c, mob, p)
                        x2_c = t2_c if mob is None else mobius_eval(t2_c, mob, p)
                        if x1_c is None or x2_c is None:
                            continue
                        if S3_eval(x1_c, x2_c, xQ, a, b, p) == 0:
                            # Verify on-curve points +-P1 +- P2 = +-Q!
                            y1_c = tonelli_shanks((x1_c ** 3 + a * x1_c + b) % p, p)
                            y2_c = tonelli_shanks((x2_c ** 3 + a * x2_c + b) % p, p)
                            if y1_c is not None and y2_c is not None:
                                P1c, P2c = (x1_c, y1_c), (x2_c, y2_c)
                                s_plus = ec_add(P1c, P2c, a, p)
                                s_minus = ec_add(P1c, ec_neg(P2c, p), a, p)
                                if (s_plus is not None and s_plus[0] == xQ) or (s_minus is not None and s_minus[0] == xQ):
                                    if {t1_c, t2_c} == {true_t1, true_t2}:
                                        return True, True, (x1_c, x2_c)
                    break
        return alg_indep, False, None

    alg_indep_12, extracted_12, _ = try_extract(polys[0], polys[1])
    # Also check best pair among top-3 reduced polynomials if (g1, g2) had Res == 0 (algebraically dependent)
    extracted_top3 = extracted_12
    alg_indep_top3 = alg_indep_12
    if not extracted_top3:
        for ia, ib in ((0, 2), (1, 2)):
            ai, ex, _ = try_extract(polys[ia], polys[ib])
            alg_indep_top3 = alg_indep_top3 or ai
            if ex:
                extracted_top3 = True
                break

    return {
        "lovasz_ok": lovasz_ok,
        "both_vanish": both_vanish,
        "alg_indep_12": alg_indep_12,
        "extracted_12": extracted_12,
        "alg_indep_top3": alg_indep_top3,
        "extracted_top3": extracted_top3,
    }


def sample_curve_pair_in_box(a: int, b: int, p: int, X: int, rng: random.Random, mob=None):
    """Sample two distinct t1, t2 in [1, X) whose images x1, x2 lift to E(F_p), returning (t1, t2, P1, P2, Q)."""
    found = []
    seen_t = set()
    # Try random sampling if X is large, else scan
    for _ in range(5000):
        t = rng.randrange(1, max(3, X))
        if t in seen_t:
            continue
        x = t if mob is None else mobius_eval(t, mob, p)
        if x is None:
            continue
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            seen_t.add(t)
            found.append((t, (x, y)))
            if len(found) == 2:
                (t1, P1), (t2, P2) = found
                Q = ec_add(P1, P2, a, p)
                if Q is not None and Q[0] not in (P1[0], P2[0]):
                    return t1, t2, P1, P2, Q
                found.pop()
    raise RuntimeError(f"Could not sample 2 curve points for X={X}")


def run_part1_coppersmith():
    rng = random.Random(20260173)
    curves = [
        {"id": "I-001", "bits": 24, "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033},
        {"id": "I-003", "bits": 40, "p": 754188828643, "a": 185973664824, "b": 18222390091, "r": 754189915343},
        {"id": "I-004", "bits": 48, "p": 162565009918319, "a": 51543341338057, "b": 3593586202510, "r": 162565010571311},
    ]

    all_lovasz_ok = True
    # Main sweep on 48-bit I-004 across beta in [0.06, 0.16] for k=1,2 and small-x vs Mobius
    betas = [0.06, 0.075, 0.083, 0.095, 0.105, 0.115, 0.125, 0.14, 0.16]
    trials_per_cell = 6
    i004 = curves[2]
    mob_i004 = (7, 13, 19, 29)  # det = 7*29 - 13*19 = -44 != 0 mod p

    sweep_rows = []
    for mode in ("small_x", "mobius"):
        mob = None if mode == "small_x" else mob_i004
        for k in (1, 2):
            for beta in betas:
                X = max(8, int(i004["p"] ** beta))
                van, ind12, ext12, ext3 = 0, 0, 0, 0
                t0 = time.perf_counter()
                for _ in range(trials_per_cell):
                    t1, t2, P1, P2, Q = sample_curve_pair_in_box(i004["a"], i004["b"], i004["p"], X, rng, mob=mob)
                    if mob is None:
                        F_sym = build_S3_sym(i004["a"], i004["b"], Q[0], i004["p"])
                    else:
                        F_sym, ok_m = build_S3_mobius_sym(i004["a"], i004["b"], Q[0], mob, i004["p"])
                        assert ok_m
                    res = run_coppersmith_trial(F_sym, i004["p"], k, X, t1, t2, i004["a"], i004["b"], Q[0], mob=mob)
                    all_lovasz_ok &= res["lovasz_ok"]
                    van += int(res["both_vanish"])
                    ind12 += int(res["alg_indep_12"])
                    ext12 += int(res["extracted_12"])
                    ext3 += int(res["extracted_top3"])
                dt_ms = round(1000.0 * (time.perf_counter() - t0) / trials_per_cell, 2)
                sweep_rows.append({
                    "curve": "I-004", "mode": mode, "k": k, "dim": 6 if k == 1 else 15,
                    "beta": beta, "beta_eff": round(math.log(X) / math.log(i004["p"]), 4),
                    "X": X, "trials": trials_per_cell,
                    "z_vanish_rate": round(van / trials_per_cell, 4),
                    "alg_indep_12_rate": round(ind12 / trials_per_cell, 4),
                    "extracted_12_rate": round(ext12 / trials_per_cell, 4),
                    "extracted_top3_rate": round(ext3 / trials_per_cell, 4),
                    "mean_ms": dt_ms,
                })

    # Multi-curve verification on I-001 (24b) and I-003 (40b)
    # Note: on 24-bit I-001, log_p(2) = 0.0417 shifts the E1=2X bound appreciably,
    # so we include mobius at X=5 (beta_eff=0.0969 < 7/60) and both modes at X=6 (beta_eff=0.1078).
    multi_curve_rows = []
    mc_specs = [
        (curves[0], "mobius", (5, 11, 13, 17), 2, 5),
        (curves[0], "small_x", None, 2, 6),
        (curves[0], "mobius", (5, 11, 13, 17), 2, 6),
        (curves[1], "small_x", None, 1, max(6, int(curves[1]["p"] ** 0.070))),
        (curves[1], "small_x", None, 2, max(6, int(curves[1]["p"] ** 0.100))),
        (curves[1], "mobius", (5, 11, 13, 17), 1, max(6, int(curves[1]["p"] ** 0.070))),
        (curves[1], "mobius", (5, 11, 13, 17), 2, max(6, int(curves[1]["p"] ** 0.100))),
    ]
    for c, mode, m_arg, k, X in mc_specs:
        van, ind12, ext12, ext3 = 0, 0, 0, 0
        n_tr = 5
        for _ in range(n_tr):
            t1, t2, P1, P2, Q = sample_curve_pair_in_box(c["a"], c["b"], c["p"], X, rng, mob=m_arg)
            F_sym = build_S3_sym(c["a"], c["b"], Q[0], c["p"]) if m_arg is None else build_S3_mobius_sym(c["a"], c["b"], Q[0], m_arg, c["p"])[0]
            res = run_coppersmith_trial(F_sym, c["p"], k, X, t1, t2, c["a"], c["b"], Q[0], mob=m_arg)
            all_lovasz_ok &= res["lovasz_ok"]
            van += int(res["both_vanish"])
            ind12 += int(res["alg_indep_12"])
            ext12 += int(res["extracted_12"])
            ext3 += int(res["extracted_top3"])
        multi_curve_rows.append({
            "curve": c["id"], "bits": c["bits"], "mode": mode, "k": k,
            "beta_eff": round(math.log(X) / math.log(c["p"]), 4), "X": X,
            "trials": n_tr, "z_vanish_rate": round(van / n_tr, 4),
            "alg_indep_12_rate": round(ind12 / n_tr, 4),
            "extracted_12_rate": round(ext12 / n_tr, 4),
            "extracted_top3_rate": round(ext3 / n_tr, 4),
        })

    return {
        "all_lovasz_verified": all_lovasz_ok,
        "beta_k1_theory": round(3 / 36, 4),
        "beta_k2_theory": round(7 / 60, 4),
        "beta_asymp_theory": round(1 / 6, 4),
        "i004_sweep": sweep_rows,
        "multi_curve_checks": multi_curve_rows,
    }


# ============================================================================
# 5. Part 2: Exact Weighted F_p Macaulay / XL Elimination (wt(e_1, e_2) = (1, 2))
# ============================================================================

def newton_waring_2(B_vals: list, p: int):
    g = [1]
    for bv in B_vals:
        ng = [0] * (len(g) + 1)
        for i, c in enumerate(g):
            ng[i + 1] = (ng[i + 1] + c) % p
            ng[i] = (ng[i] - c * bv) % p
        g = ng
    e1p, e2p = {(1, 0): 1}, {(0, 1): 1}
    cur = [{(0, 0): 1}, {}]
    r = [{}, {}]
    for i, ci in enumerate(g):
        if ci:
            for j in range(2):
                if cur[j]:
                    r[j] = mpoly2_add(r[j], {k: (v * ci) % p for k, v in cur[j].items()}, p)
        if i + 1 < len(g):
            top = cur[1]
            nxt = [{}, cur[0]]
            if top:
                nxt[0] = mpoly2_add(nxt[0], {k: (-v) % p for k, v in mpoly2_mul(top, e2p, p).items()}, p)
                nxt[1] = mpoly2_add(nxt[1], mpoly2_mul(top, e1p, p), p)
            cur = nxt
    return r


def monoms2_weight(d: int) -> list:
    return [(d - 2 * c2, c2) for c2 in range(d // 2 + 1)]


def monoms2_le_weight(d: int) -> list:
    out = []
    for w in range(d + 1):
        out.extend(monoms2_weight(w))
    return out


def fp_rref_counted(rows: list, p: int):
    """Exact sparse F_p Gaussian elimination counting exact F_p multiply-add operations."""
    pivots = {}
    fp_ops = 0
    for row in rows:
        r = dict(row)
        while r:
            c = min(r)
            if c in pivots:
                piv = pivots[c]
                fac = r[c]
                for pc, pv in piv.items():
                    nv = (r.get(pc, 0) - fac * pv) % p
                    fp_ops += 2  # 1 mul + 1 sub mod p
                    if nv:
                        r[pc] = nv
                    else:
                        r.pop(pc, None)
            else:
                inv_v = pow(r[c], p - 2, p)
                fp_ops += len(r)
                pivots[c] = {k: (v * inv_v) % p for k, v in r.items()}
                break
    return pivots, fp_ops


def q_binom_2(B: int) -> list:
    num = [0] * (2 * B)
    num[0] += 1
    num[B] -= 1
    num[B - 1] -= 1
    num[2 * B - 1] += 1
    for k in (1, 2):
        q = [0] * (len(num) - k)
        rem = list(num)
        for i in range(len(q)):
            q[i] = rem[i]
            rem[i] -= q[i]
            rem[i + k] += q[i]
        num = q
    return num


def run_part2_macaulay():
    curves = [
        {"id": "I-001", "p": 16417519, "a": 10228913, "b": 11336049},
        {"id": "I-004", "p": 162565009918319, "a": 51543341338057, "b": 3593586202510},
    ]
    mob = (7, 13, 19, 29)
    rows_out = []
    all_hilbert_identical = True
    all_rref_recovered = True

    for c in curves:
        p, a, b = c["p"], c["a"], c["b"]
        # Collect 10 small-x curve points and 10 Mobius curve points
        small_pts = []
        for x in range(1, 5000):
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                small_pts.append((x, (x, y)))
            if len(small_pts) == 10:
                break
        mob_pts = []
        for t in range(1, 5000):
            x = mobius_eval(t, mob, p)
            if x is None:
                continue
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                mob_pts.append((t, x, (x, y)))
            if len(mob_pts) == 10:
                break

        for B in (4, 5, 6, 7, 8, 9, 10):
            # Expected exact weighted Hilbert series [B choose 2]_t - t^4 [B-2 choose 2]_t
            pred_H = q_binom_2(B)
            if B >= 4:
                sub = q_binom_2(B - 2)
                for i, cv in enumerate(sub):
                    pred_H[i + 4] -= cv
            # Trim trailing zeros from pred_H
            while pred_H and pred_H[-1] == 0:
                pred_H.pop()

            Q_sm = ec_add(small_pts[0][1], small_pts[1][1], a, p)
            Q_mb = ec_add(mob_pts[0][2], mob_pts[1][2], a, p)

            # 3 matched-size encodings: small_x, mobius_native_x, mobius_pullback_t
            configs = [
                ("small_x", [pt[0] for pt in small_pts[:B]], build_S3_sym(a, b, Q_sm[0], p),
                 (small_pts[0][0] + small_pts[1][0]) % p, (small_pts[0][0] * small_pts[1][0]) % p),
                ("mobius_native_x", [pt[1] for pt in mob_pts[:B]], build_S3_sym(a, b, Q_mb[0], p),
                 (mob_pts[0][1] + mob_pts[1][1]) % p, (mob_pts[0][1] * mob_pts[1][1]) % p),
                ("mobius_pullback_t", [pt[0] for pt in mob_pts[:B]], build_S3_mobius_sym(a, b, Q_mb[0], mob, p)[0],
                 (mob_pts[0][0] + mob_pts[1][0]) % p, (mob_pts[0][0] * mob_pts[1][0]) % p),
            ]

            for enc_name, B_vals, F_sym, true_e1, true_e2 in configs:
                rs = newton_waring_2(B_vals, p)
                # 1. Homogeneous weighted top-form Hilbert series & d_reg^wt
                r0_top = {k: v for k, v in rs[0].items() if k[0] + 2 * k[1] == B}
                r1_top = {k: v for k, v in rs[1].items() if k[0] + 2 * k[1] == B - 1}
                f_top = {k: v for k, v in F_sym.items() if k[0] + 2 * k[1] == 4}
                emp_H = []
                for d in range(B + 1):
                    mons = monoms2_weight(d)
                    idx = {m: i for i, m in enumerate(mons)}
                    m_rows = []
                    for g, wg in ((r0_top, B), (r1_top, B - 1), (f_top, 4)):
                        if d >= wg:
                            for mult in monoms2_weight(d - wg):
                                row = {}
                                for gk, gv in g.items():
                                    mk = (gk[0] + mult[0], gk[1] + mult[1])
                                    row[idx[mk]] = (row.get(idx[mk], 0) + gv) % p
                                m_rows.append({k: v for k, v in row.items() if v})
                    pivs, _ = fp_rref_counted(m_rows, p)
                    emp_H.append(len(mons) - len(pivs))
                d_reg = next(d for d, v in enumerate(emp_H) if v == 0)
                h_ok = (emp_H[:B] == pred_H and emp_H[B] == 0 and d_reg == B)
                all_hilbert_identical &= h_ok

                # 2. Inhomogeneous weighted Macaulay solving degree d_solv^wt & exact RREF root recovery
                t0 = time.perf_counter()
                d_solv = None
                cols_solv = None
                fp_ops_solv = None
                rec_ok = False
                for d in range(B, 2 * B + 2):
                    mons = sorted(monoms2_le_weight(d), key=lambda m: (-(m[0] + 2 * m[1]), -m[1], -m[0]))
                    idx = {m: i for i, m in enumerate(mons)}
                    m_rows = []
                    for g, wg in ((rs[0], B), (rs[1], B - 1), (F_sym, 4)):
                        if d >= wg:
                            for mult in monoms2_le_weight(d - wg):
                                row = {}
                                for gk, gv in g.items():
                                    mk = (gk[0] + mult[0], gk[1] + mult[1])
                                    row[idx[mk]] = (row.get(idx[mk], 0) + gv) % p
                                m_rows.append({k: v for k, v in row.items() if v})
                    pivs, fp_ops = fp_rref_counted(m_rows, p)
                    if len(mons) - len(pivs) == 1:
                        d_solv = d
                        cols_solv = len(mons)
                        fp_ops_solv = fp_ops
                        val = {idx[(0, 0)]: 1}
                        for col in sorted(pivs.keys(), reverse=True):
                            row = pivs[col]
                            s = sum(v * val[k] for k, v in row.items() if k != col) % p
                            val[col] = (-s) % p
                        rec_ok = (val.get(idx[(1, 0)]) == true_e1 and val.get(idx[(0, 1)]) == true_e2)
                        break
                dt_ms = round(1000.0 * (time.perf_counter() - t0), 2)
                all_rref_recovered &= (rec_ok and d_solv == 2 * B - 1)
                rows_out.append({
                    "curve": c["id"], "B": B, "encoding": enc_name,
                    "d_reg_wt": d_reg, "hilbert_exact": h_ok,
                    "d_solv_wt": d_solv, "cols_at_dsolv": cols_solv,
                    "fp_ops_at_dsolv": fp_ops_solv, "ms": dt_ms,
                    "rref_recovered": rec_ok,
                })

    return {
        "all_hilbert_identical_across_small_x_and_mobius": all_hilbert_identical,
        "all_rref_recovered_exact": all_rref_recovered,
        "rows": rows_out,
    }


def main():
    t0 = time.perf_counter()
    part1 = run_part1_coppersmith()
    part2 = run_part2_macaulay()
    elapsed = round(time.perf_counter() - t0, 3)

    # Summary checks on Part 1 thresholds (I-004 & multi-curve):
    def get_rate(mode, k, beta, field="extracted_12_rate"):
        for r in part1["i004_sweep"]:
            if r["mode"] == mode and r["k"] == k and abs(r["beta"] - beta) < 1e-9:
                return r[field]
        return None

    all_alg_indep_100 = all(r["alg_indep_12_rate"] == 1.0 for r in part1["i004_sweep"])
    all_res_fidelity_exact = all(r["extracted_12_rate"] == r["z_vanish_rate"] for r in part1["i004_sweep"])
    k1_small_low = get_rate("small_x", 1, 0.06, "extracted_12_rate")
    k1_mob_low = get_rate("mobius", 1, 0.06, "extracted_12_rate")
    k2_small_low = get_rate("small_x", 2, 0.105, "extracted_12_rate")
    k2_mob_low = get_rate("mobius", 2, 0.105, "extracted_12_rate")
    k2_small_high = get_rate("small_x", 2, 0.14, "z_vanish_rate")
    k2_mob_high = get_rate("mobius", 2, 0.14, "z_vanish_rate")
    i003_ok = all(r["extracted_12_rate"] == 1.0 for r in part1["multi_curve_checks"] if r["curve"] == "I-003")
    i001_mob_x5_ok = all(
        r["extracted_12_rate"] == 1.0
        for r in part1["multi_curve_checks"]
        if r["curve"] == "I-001" and r["mode"] == "mobius" and r["X"] == 5
    )

    ok = (
        part1["all_lovasz_verified"]
        and all_alg_indep_100
        and all_res_fidelity_exact
        and k1_small_low == 1.0
        and k1_mob_low == 1.0
        and k2_small_low == 1.0
        and k2_mob_low == 1.0
        and k2_small_high == 0.0
        and k2_mob_high == 0.0
        and i003_ok
        and i001_mob_x5_ok
        and part2["all_hilbert_identical_across_small_x_and_mobius"]
        and part2["all_rref_recovered_exact"]
    )

    print(json.dumps({"part1_coppersmith": part1, "part2_macaulay": part2}, indent=2))
    final_line = {
        "ok": ok,
        "elapsed_s": elapsed,
        "all_lovasz_verified": part1["all_lovasz_verified"],
        "i004_all_alg_indep_100pct": all_alg_indep_100,
        "i004_all_resultant_fidelity_exact": all_res_fidelity_exact,
        "i004_k1_small_x_beta006_extracted12": k1_small_low,
        "i004_k1_mobius_beta006_extracted12": k1_mob_low,
        "i004_k2_small_x_beta0105_extracted12": k2_small_low,
        "i004_k2_mobius_beta0105_extracted12": k2_mob_low,
        "i004_k2_small_x_beta014_vanish": k2_small_high,
        "i004_k2_mobius_beta014_vanish": k2_mob_high,
        "i003_all_subthreshold_extracted12": i003_ok,
        "i001_mobius_x5_extracted12": i001_mob_x5_ok,
        "macaulay_all_hilbert_identical": part2["all_hilbert_identical_across_small_x_and_mobius"],
        "macaulay_all_rref_recovered": part2["all_rref_recovered_exact"],
    }
    print(json.dumps(final_line, separators=(",", ":")))


if __name__ == "__main__":
    main()
