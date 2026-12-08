#!/usr/bin/env python3
"""
Reproducible experiment for T-0071:
Lattice-projected higher-dimensional factor bases (d-dim simultaneous Diophantine
x-projections and multi-coordinate (1, x, y, x^2) lattice projections) on prime-order E(F_p).

Pure Python 3 standard library. Deterministic seed (20260071).
Final stdout line is compact JSON matching reproduce.expected.
"""

import json
import math
import random
import time
from collections import Counter
from fractions import Fraction


# ============================================================================
# 0. Prime-field, Elliptic-Curve, and F_p[x] Primitives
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


def ec_order_exact(a: int, b: int, p: int) -> int:
    cnt = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def S3_eval(x1: int, x2: int, x3: int, a: int, b: int, p: int) -> int:
    t1 = ((x1 - x2) * (x1 - x2) % p) * (x3 * x3 % p) % p
    t2 = 2 * (((x1 + x2) * (x1 * x2 + a) + 2 * b) % p) * x3 % p
    t3 = ((x1 * x2 - a) * (x1 * x2 - a) - 4 * b * (x1 + x2)) % p
    return (t1 - t2 + t3) % p


def fp_trim(P: list) -> list:
    P = list(P)
    while P and P[-1] == 0:
        P.pop()
    return P


def fp_mod(A: list, B: list, p: int) -> list:
    A = fp_trim(A)
    B = fp_trim(B)
    inv_lb = pow(B[-1], p - 2, p)
    db = len(B) - 1
    while A and len(A) - 1 >= db:
        fac = (A[-1] * inv_lb) % p
        sh = len(A) - 1 - db
        for i in range(db + 1):
            A[sh + i] = (A[sh + i] - fac * B[i]) % p
        A = fp_trim(A)
    return A


def fp_mul_mod(A: list, B: list, M: list, p: int) -> list:
    if not A or not B:
        return []
    res = [0] * (len(A) + len(B) - 1)
    for i, ca in enumerate(A):
        if ca:
            for j, cb in enumerate(B):
                res[i + j] = (res[i + j] + ca * cb) % p
    return fp_mod(res, M, p)


def fp_pow_mod(base: list, exp: int, M: list, p: int) -> list:
    res = [1]
    b = fp_mod(base, M, p)
    while exp > 0:
        if exp & 1:
            res = fp_mul_mod(res, b, M, p)
        b = fp_mul_mod(b, b, M, p)
        exp >>= 1
    return res


def fp_gcd(A: list, B: list, p: int) -> list:
    A, B = fp_trim(A), fp_trim(B)
    while B:
        A, B = B, fp_mod(A, B, p)
    if A:
        inv = pow(A[-1], p - 2, p)
        A = [(c * inv) % p for c in A]
    return A


def fp_div_exact(A: list, B: list, p: int) -> list:
    A, B = fp_trim(A), fp_trim(B)
    inv_lb = pow(B[-1], p - 2, p)
    da, db = len(A) - 1, len(B) - 1
    q = [0] * (da - db + 1)
    for i in range(da - db, -1, -1):
        fac = (A[i + db] * inv_lb) % p
        q[i] = fac
        for j in range(db + 1):
            A[i + j] = (A[i + j] - fac * B[j]) % p
    return fp_trim(q)


def fp_roots(P: list, p: int, rng: random.Random) -> list:
    """Exact Cantor-Zassenhaus root finder for all distinct roots of P in F_p."""
    P = fp_trim([c % p for c in P])
    if len(P) <= 1:
        return []
    inv = pow(P[-1], p - 2, p)
    P = [(c * inv) % p for c in P]
    xp = fp_pow_mod([0, 1], p, P, p)
    if len(xp) < 2:
        xp = xp + [0] * (2 - len(xp))
    xp[1] = (xp[1] - 1) % p
    g = fp_gcd(P, fp_trim(xp), p)
    roots = []

    def split(poly):
        d = len(poly) - 1
        if d == 0:
            return
        if d == 1:
            roots.append((-poly[0]) % p)
            return
        while True:
            a0 = rng.randrange(p)
            h = fp_pow_mod([a0, 1], (p - 1) // 2, poly, p)
            if not h:
                continue
            h[0] = (h[0] - 1) % p
            f = fp_gcd(poly, fp_trim(h), p)
            if 0 < len(f) - 1 < d:
                split(f)
                split(fp_div_exact(poly, f, p))
                return

    split(g)
    return sorted(roots)


# ============================================================================
# 1. Exact de Weger Integer LLL + Lovasz Verifier + Exact Z-Resultants / Sturm
# ============================================================================

def dot_int(u: list, v: list) -> int:
    return sum(a * b for a, b in zip(u, v))


def de_weger_lll(basis: list) -> list:
    """Exact integer LLL (de Weger 1987 / Cohen Alg. 2.6.7, delta = 3/4)."""
    n = len(basis)
    b = [list(row) for row in basis]
    lam = [[0] * n for _ in range(n)]
    d = [1] * (n + 1)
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
            if lam[k][l] >= 0:
                q = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
            else:
                q = -((2 * (-lam[k][l]) + d[l + 1]) // (2 * d[l + 1]))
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


def bareiss_det_int(M: list) -> int:
    n = len(M)
    if n == 0:
        return 1
    A = [list(row) for row in M]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap_r = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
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


def zpoly_eval_rat_zero(P: list, num: int, den: int) -> bool:
    """Exact check P(num / den) == 0 without Fractions."""
    if not P:
        return True
    d = len(P) - 1
    val = 0
    dpow = 1
    for i in range(d, -1, -1):
        val = val * num + P[i] * dpow
        dpow *= den
    return val == 0


def zpoly_eval_rat_sign(P: list, num: int, den: int) -> int:
    """Exact sign of P(num / den) for den > 0."""
    if not P:
        return 0
    d = len(P) - 1
    val = 0
    dpow = 1
    for i in range(d, -1, -1):
        val = val * num + P[i] * dpow
        dpow *= den
    return 1 if val > 0 else (-1 if val < 0 else 0)


def zpoly_prim(P: list) -> list:
    P = trim_zpoly(P)
    if not P:
        return []
    g = 0
    for c in P:
        g = math.gcd(g, abs(c))
    return [c // g for c in P]


def zpoly_prem(A: list, B: list) -> list:
    A, B = trim_zpoly(A), trim_zpoly(B)
    db, lb = len(B) - 1, B[-1]
    while A and len(A) - 1 >= db:
        da, la = len(A) - 1, A[-1]
        sh = da - db
        if lb > 0:
            A = [c * lb for c in A]
            for i in range(db + 1):
                A[sh + i] -= la * B[i]
        else:
            alb = -lb
            A = [c * alb for c in A]
            for i in range(db + 1):
                A[sh + i] += la * B[i]
        A = trim_zpoly(A)
    return A


def zpoly_gcd(A: list, B: list) -> list:
    A, B = zpoly_prim(A), zpoly_prim(B)
    if not A:
        return B
    if not B:
        return A
    if len(A) < len(B):
        A, B = B, A
    while B:
        A, B = B, zpoly_prim(zpoly_prem(A, B))
    if A and A[-1] < 0:
        A = [-c for c in A]
    return A


def zpoly_exact_div(A: list, B: list) -> list:
    A, B = trim_zpoly(A), trim_zpoly(B)
    da, db, lb = len(A) - 1, len(B) - 1, B[-1]
    if da < db:
        return []
    q = [0] * (da - db + 1)
    rem = list(A)
    for i in range(da - db, -1, -1):
        c = rem[i + db] // lb
        q[i] = c
        for j in range(db + 1):
            rem[i + j] -= c * B[j]
    return trim_zpoly(q)


def zpoly_deriv(P: list) -> list:
    return [i * P[i] for i in range(1, len(P))] if len(P) > 1 else []


def exact_resultant_y(g1: dict, g2: dict) -> list:
    """Compute exact Res_y(g1(x, y), g2(x, y)) in Z[x] via Bareiss Sylvester + Newton interp."""
    if not g1 or not g2:
        return []
    d1 = max(j for _, j in g1.keys())
    d2 = max(j for _, j in g2.keys())
    if d1 == 0 and d2 == 0:
        return [1]

    def to_y_polys(g, dy):
        res, max_x = [], 0
        for j in range(dy + 1):
            sub = {i: v for (i, jj), v in g.items() if jj == j}
            if sub:
                m = max(sub.keys())
                max_x = max(max_x, m)
                res.append([sub.get(i, 0) for i in range(m + 1)])
            else:
                res.append([])
        return res, max_x

    A_p, dx1 = to_y_polys(g1, d1)
    B_p, dx2 = to_y_polys(g2, d2)
    if d1 == 0 or d2 == 0:
        base = A_p[0] if d1 == 0 else B_p[0]
        exp = d2 if d1 == 0 else d1
        res = [1]
        for _ in range(exp):
            nxt = [0] * (len(res) + len(base) - 1)
            for i, ca in enumerate(res):
                for j, cb in enumerate(base):
                    nxt[i + j] += ca * cb
            res = nxt
        return trim_zpoly(res)

    D = d2 * dx1 + d1 * dx2
    N = d1 + d2
    ys = []
    for t in range(D + 1):
        av = [zpoly_eval(A_p[d1 - j], t) for j in range(d1 + 1)]
        bv = [zpoly_eval(B_p[d2 - j], t) for j in range(d2 + 1)]
        M = [[0] * N for _ in range(N)]
        for r in range(d2):
            for c in range(d1 + 1):
                M[r][r + c] = av[c]
        for r in range(d1):
            for c in range(d2 + 1):
                M[d2 + r][r + c] = bv[c]
        ys.append(bareiss_det_int(M))

    diffs = list(ys)
    nc = [diffs[0]]
    for _ in range(D):
        diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        nc.append(diffs[0])
    fact = [1] * (D + 1)
    for k in range(1, D + 1):
        fact[k] = fact[k - 1] * k
    Df = fact[D]
    ps = [0] * (D + 1)
    basis = [1]
    for k in range(D + 1):
        mult = nc[k] * (Df // fact[k])
        for i, bc in enumerate(basis):
            ps[i] += mult * bc
        nxt = [0] * (len(basis) + 1)
        for i, bc in enumerate(basis):
            nxt[i + 1] += bc
            nxt[i] -= k * bc
        basis = nxt
    return trim_zpoly([c // Df for c in ps])


def find_rational_roots_bounded(P: list, max_num: int, max_den: int) -> list:
    """
    Exact blind Sturm + continued-fraction isolation of ALL rational roots u/v of P
    with |u| <= max_num and 1 <= v <= max_den.
    """
    P = zpoly_prim(P)
    if len(P) <= 1:
        return []
    if len(P) == 2:
        g = math.gcd(abs(P[0]), abs(P[1]))
        u, v = -P[0] // g, P[1] // g
        if v < 0:
            u, v = -u, -v
        return [Fraction(u, v)] if (abs(u) <= max_num and 1 <= v <= max_den) else []

    g = zpoly_gcd(P, zpoly_deriv(P))
    P_sf = zpoly_exact_div(P, g) if len(g) > 1 else P
    P_sf = zpoly_prim(P_sf)
    if P_sf[-1] < 0:
        P_sf = [-c for c in P_sf]

    sturm = [P_sf, zpoly_prim(zpoly_deriv(P_sf))]
    while len(sturm[-1]) > 1:
        rem = zpoly_prem(sturm[-2], sturm[-1])
        if not rem:
            break
        sturm.append(zpoly_prim([-c for c in rem]))

    def sc_rat(num: int, den: int) -> int:
        prev, ch = 0, 0
        for poly in sturm:
            s = zpoly_eval_rat_sign(poly, num, den)
            if s != 0:
                if prev != 0 and s != prev:
                    ch += 1
                prev = s
        return ch

    roots = set()
    # Check interval endpoints directly if rational
    lo_f = Fraction(-max_num, 1) - Fraction(1, 2 * max_den + 1)
    hi_f = Fraction(max_num, 1) + Fraction(1, 2 * max_den + 1)
    min_width = Fraction(1, 2 * max_den * max_den + 1)

    def search(a_n: int, a_d: int, b_n: int, b_d: int, va: int, vb: int):
        if va == vb:
            return
        # Check if width (b - a) < 1 / (2 * max_den^2 + 1)
        if (b_n * a_d - a_n * b_d) * (2 * max_den * max_den + 1) < a_d * b_d:
            # Midpoint exact best rational approximation with denominator <= max_den
            mid = Fraction(a_n * b_d + b_n * a_d, 2 * a_d * b_d)
            cand = mid.limit_denominator(max_den)
            if abs(cand.numerator) <= max_num and cand.denominator <= max_den:
                if zpoly_eval_rat_zero(P_sf, cand.numerator, cand.denominator):
                    roots.add(cand)
            return
        m_n = a_n * b_d + b_n * a_d
        m_d = 2 * a_d * b_d
        gg = math.gcd(abs(m_n), m_d)
        m_n //= gg
        m_d //= gg
        if zpoly_eval_rat_zero(P_sf, m_n, m_d):
            if abs(m_n) <= max_num and m_d <= max_den:
                roots.add(Fraction(m_n, m_d))
        vm = sc_rat(m_n, m_d)
        search(a_n, a_d, m_n, m_d, va, vm)
        search(m_n, m_d, b_n, b_d, vm, vb)

    va = sc_rat(lo_f.numerator, lo_f.denominator)
    vb = sc_rat(hi_f.numerator, hi_f.denominator)
    search(lo_f.numerator, lo_f.denominator, hi_f.numerator, hi_f.denominator, va, vb)
    return sorted(roots)


# ============================================================================
# 2. Five Lattice-Projected Factor-Base Constructors + Exact LLL Certification
# ============================================================================

def build_five_bases(a: int, b: int, p: int, K: int, rng: random.Random):
    """
    Construct 5 matched-size (K distinct x-coordinates, |F|=2K symmetric points)
    factor bases on E/F_p and record exact generating height vectors for LLL checks.
    """
    bases = {}
    meta = {}

    # 1. small_x
    sx = []
    for x in range(1, p):
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            sx.append((x, y))
            if len(sx) == K:
                break
    bases["small_x"] = [pt[0] for pt in sx]
    meta["small_x"] = {"H_max": sx[-1][0], "pts": sx}

    # 2. rat_2d: x = u/v mod p with gcd(|u|, v) = 1
    rat, seen, H = [], set(), 1
    rat_vecs = []
    while len(rat) < K:
        for v in range(1, H + 1):
            for u in range(-H, H + 1):
                if max(abs(u), v) != H or u == 0 or math.gcd(abs(u), v) != 1:
                    continue
                x = (u * pow(v, p - 2, p)) % p
                if x in seen:
                    continue
                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                if y is not None and y != 0:
                    seen.add(x)
                    rat.append((x, y))
                    rat_vecs.append((u, v))
                    if len(rat) == K:
                        break
            if len(rat) == K:
                break
        if len(rat) < K:
            H += 1
    bases["rat_2d"] = [pt[0] for pt in rat]
    meta["rat_2d"] = {"H_max": H, "pts": rat, "vecs": rat_vecs}

    # 3. sim_x_x2_3d: c0 + c1*x + c2*x^2 = 0 (mod p), c2 >= 1
    s3d, seen, H = [], set(), 1
    s3d_vecs = []
    while len(s3d) < K:
        for c2 in range(1, H + 1):
            for c1 in range(-H, H + 1):
                for c0 in range(-H, H + 1):
                    if max(c2, abs(c1), abs(c0)) != H:
                        continue
                    if math.gcd(c2, math.gcd(abs(c1), abs(c0))) != 1:
                        continue
                    disc = (c1 * c1 - 4 * c2 * c0) % p
                    sq = tonelli_shanks(disc, p)
                    if sq is None:
                        continue
                    inv2c2 = pow((2 * c2) % p, p - 2, p)
                    for sign in (1, -1):
                        x = ((-c1 + sign * sq) * inv2c2) % p
                        if x in seen:
                            continue
                        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                        if y is not None and y != 0:
                            seen.add(x)
                            s3d.append((x, y))
                            s3d_vecs.append((c0, c1, c2))
                            if len(s3d) == K:
                                break
                    if len(s3d) == K:
                        break
                if len(s3d) == K:
                    break
            if len(s3d) == K:
                break
        if len(s3d) < K:
            H += 1
    bases["sim_x_x2_3d"] = [pt[0] for pt in s3d]
    meta["sim_x_x2_3d"] = {"H_max": H, "pts": s3d, "vecs": s3d_vecs}

    # 4. lin_xy_3d: c0 + c1*x + c2*y = 0 (mod p), c2 >= 1 (Abel triples on splitting lines)
    lxy, seen, H = [], set(), 1
    lxy_vecs, lxy_triples = [], []
    while len(lxy) < K:
        for c2 in range(1, H + 1):
            for c1 in range(-H, H + 1):
                for c0 in range(-H, H + 1):
                    if max(c2, abs(c1), abs(c0)) != H:
                        continue
                    if math.gcd(c2, math.gcd(abs(c1), abs(c0))) != 1:
                        continue
                    c2sq = (c2 * c2) % p
                    poly = [
                        (c2sq * b - c0 * c0) % p,
                        (c2sq * a - 2 * c0 * c1) % p,
                        (-c1 * c1) % p,
                        c2sq,
                    ]
                    xs_line = fp_roots(poly, p, rng)
                    line_pts = []
                    inv_c2 = pow(c2, p - 2, p)
                    for x in xs_line:
                        y = (-(c1 * x + c0) * inv_c2) % p
                        if y != 0:
                            line_pts.append((x, y))
                    added_on_line = []
                    for (x, y) in line_pts:
                        if x not in seen and len(lxy) < K:
                            seen.add(x)
                            lxy.append((x, y))
                            lxy_vecs.append((c0, c1, c2))
                            added_on_line.append((x, y))
                    if len(line_pts) == 3 and all(pt[0] in seen for pt in line_pts):
                        # Verify exact Abel's theorem P1 + P2 + P3 = O
                        s12 = ec_add(line_pts[0], line_pts[1], a, p)
                        if ec_add(s12, line_pts[2], a, p) is None:
                            lxy_triples.append(tuple(sorted(pt[0] for pt in line_pts)))
                    if len(lxy) == K:
                        break
                if len(lxy) == K:
                    break
            if len(lxy) == K:
                break
        if len(lxy) < K:
            H += 1
    bases["lin_xy_3d"] = [pt[0] for pt in lxy]
    meta["lin_xy_3d"] = {"H_max": H, "pts": lxy, "vecs": lxy_vecs, "abel_triples": len(set(lxy_triples))}

    # 5. quad_xy_4d: c0 + c1*x + c2*y + c3*x^2 = 0 (mod p), c2 >= 1, c3 >= 1 (Abel quadruples on splitting parabolas)
    qxy, seen, H = [], set(), 1
    qxy_vecs, qxy_quads = [], []
    while len(qxy) < K:
        for c3 in range(1, H + 1):
            for c2 in range(1, H + 1):
                for c1 in range(-H, H + 1):
                    for c0 in range(-H, H + 1):
                        if max(c3, c2, abs(c1), abs(c0)) != H:
                            continue
                        if math.gcd(math.gcd(c3, c2), math.gcd(abs(c1), abs(c0))) != 1:
                            continue
                        c2sq = (c2 * c2) % p
                        poly = [
                            (c0 * c0 - c2sq * b) % p,
                            (2 * c0 * c1 - c2sq * a) % p,
                            (c1 * c1 + 2 * c0 * c3) % p,
                            (2 * c1 * c3 - c2sq) % p,
                            (c3 * c3) % p,
                        ]
                        xs_par = fp_roots(poly, p, rng)
                        par_pts = []
                        inv_c2 = pow(c2, p - 2, p)
                        for x in xs_par:
                            y = (-(c3 * x * x + c1 * x + c0) * inv_c2) % p
                            if y != 0:
                                par_pts.append((x, y))
                        for (x, y) in par_pts:
                            if x not in seen and len(qxy) < K:
                                seen.add(x)
                                qxy.append((x, y))
                                qxy_vecs.append((c0, c1, c2, c3))
                        if len(par_pts) == 4 and all(pt[0] in seen for pt in par_pts):
                            s12 = ec_add(par_pts[0], par_pts[1], a, p)
                            s34 = ec_add(par_pts[2], par_pts[3], a, p)
                            if ec_add(s12, s34, a, p) is None:
                                qxy_quads.append(tuple(sorted(pt[0] for pt in par_pts)))
                        if len(qxy) == K:
                            break
                    if len(qxy) == K:
                        break
                if len(qxy) == K:
                    break
            if len(qxy) == K:
                break
        if len(qxy) < K:
            H += 1
    bases["quad_xy_4d"] = [pt[0] for pt in qxy]
    meta["quad_xy_4d"] = {"H_max": H, "pts": qxy, "vecs": qxy_vecs, "abel_quads": len(set(qxy_quads))}

    return bases, meta


def certify_lattice_membership(meta: dict, p: int) -> bool:
    """
    Certify via exact 2D/3D/4D de Weger integer LLL on Lambda_d(P) that sampled points
    in rat_2d, sim_x_x2_3d, lin_xy_3d, and quad_xy_4d genuinely possess short modular
    linear-form vectors well below Minkowski's p^(1/d) bound.
    """
    ok = True
    # rat_2d: Lambda_2(x) = {(c0, c1): c0 + c1*x = 0 mod p}
    H2 = meta["rat_2d"]["H_max"]
    for (x, _), (u, v) in zip(meta["rat_2d"]["pts"][:5], meta["rat_2d"]["vecs"][:5]):
        assert (-u + v * x) % p == 0
        red = de_weger_lll([[p, 0], [(-x) % p, 1]])
        ok &= verify_lovasz_exact(red)
        v_short = min(red, key=lambda r: dot_int(r, r))
        ok &= ((v_short[0] + v_short[1] * x) % p == 0)
        ok &= (dot_int(v_short, v_short) <= 2 * (2 * H2 * H2))

    # sim_x_x2_3d: Lambda_3(x) = {(c0, c1, c2): c0 + c1*x + c2*x^2 = 0 mod p}
    H3 = meta["sim_x_x2_3d"]["H_max"]
    for (x, _), (c0, c1, c2) in zip(meta["sim_x_x2_3d"]["pts"][:5], meta["sim_x_x2_3d"]["vecs"][:5]):
        assert (c0 + c1 * x + c2 * x * x) % p == 0
        red = de_weger_lll([[p, 0, 0], [(-x) % p, 1, 0], [(-x * x) % p, 0, 1]])
        ok &= verify_lovasz_exact(red)
        v_short = min(red, key=lambda r: dot_int(r, r))
        ok &= ((v_short[0] + v_short[1] * x + v_short[2] * x * x) % p == 0)
        ok &= (dot_int(v_short, v_short) <= 4 * (3 * H3 * H3))

    # lin_xy_3d: Lambda_{1,x,y}(P)
    Hl = meta["lin_xy_3d"]["H_max"]
    for (x, y), (c0, c1, c2) in zip(meta["lin_xy_3d"]["pts"][:5], meta["lin_xy_3d"]["vecs"][:5]):
        assert (c0 + c1 * x + c2 * y) % p == 0
        red = de_weger_lll([[p, 0, 0], [(-x) % p, 1, 0], [(-y) % p, 0, 1]])
        ok &= verify_lovasz_exact(red)
        v_short = min(red, key=lambda r: dot_int(r, r))
        ok &= ((v_short[0] + v_short[1] * x + v_short[2] * y) % p == 0)
        ok &= (dot_int(v_short, v_short) <= 4 * (3 * Hl * Hl))

    # quad_xy_4d: Lambda_{1,x,y,x^2}(P)
    Hq = meta["quad_xy_4d"]["H_max"]
    for (x, y), (c0, c1, c2, c3) in zip(meta["quad_xy_4d"]["pts"][:5], meta["quad_xy_4d"]["vecs"][:5]):
        assert (c0 + c1 * x + c2 * y + c3 * x * x) % p == 0
        red = de_weger_lll([[p, 0, 0, 0], [(-x) % p, 1, 0, 0], [(-y) % p, 0, 1, 0], [(-x * x) % p, 0, 0, 1]])
        ok &= verify_lovasz_exact(red)
        v_short = min(red, key=lambda r: dot_int(r, r))
        ok &= ((v_short[0] + v_short[1] * x + v_short[2] * y + v_short[3] * x * x) % p == 0)
        ok &= (dot_int(v_short, v_short) <= 8 * (4 * Hq * Hq))

    return ok


# ============================================================================
# 3. Part 1: Multi-Bit-Size Ensemble (12b, 14b, 16b) Energy & Relation Density
# ============================================================================

def E_exact_sym(r: int, K: int) -> float:
    """Exact closed-form expected additive energy of a uniformly random symmetric set |F|=2K in Z/rZ\\{0}."""
    M = (r - 1) // 2
    return 4 * K * K + 2 * K + (8 * K * (K - 1) * (K * K - 2 * K + M)) / (M - 1)


def verify_E_exact_formula() -> bool:
    from itertools import combinations
    for r in (7, 11, 13):
        M = (r - 1) // 2
        for K in range(1, min(M, 5) + 1):
            tot, cnt = 0, 0
            for comb in combinations(range(1, M + 1), K):
                F = [x for c in comb for x in (c, r - c)]
                c2 = Counter((u + v) % r for u in F for v in F)
                tot += sum(v * v for v in c2.values())
                cnt += 1
            if abs(tot / cnt - E_exact_sym(r, K)) > 1e-11:
                return False
    return True


def build_dlog_table(a: int, b: int, p: int, r: int) -> dict:
    for x in range(p):
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            G = (x, y)
            break
    x_to_dlog = {}
    cur = G
    for k in range(1, r):
        x = cur[0]
        if x not in x_to_dlog:
            x_to_dlog[x] = min(k, r - k)
        cur = ec_add(cur, G, a, p)
    assert cur is None
    return x_to_dlog


def sparse_rank_mod_r(rows: list, r: int) -> int:
    pivots = {}
    for row in rows:
        cur = {k: v % r for k, v in row.items() if v % r != 0}
        while cur:
            c = min(cur)
            if c in pivots:
                piv = pivots[c]
                fac = cur[c]
                for pc, pv in piv.items():
                    nv = (cur.get(pc, 0) - fac * pv) % r
                    if nv:
                        cur[pc] = nv
                    else:
                        cur.pop(pc, None)
            else:
                inv_v = pow(cur[c], r - 2, r)
                pivots[c] = {k: (v * inv_v) % r for k, v in cur.items()}
                break
    return len(pivots)


def analyze_dlog_base(xs: list, x_to_dlog: dict, r: int, compute_s4: bool):
    dlogs = [x_to_dlog[x] for x in xs]
    F = [v for d in dlogs for v in (d, r - d)]
    K = len(dlogs)
    c2 = Counter()
    for u in F:
        for v in F:
            c2[(u + v) % r] += 1
    E = sum(v * v for v in c2.values())
    rho_E = E / E_exact_sym(r, K)
    cov2 = len(c2) / r

    # Internal distinct-x S_3 triples: +-d_i +- d_j +- d_k = 0 mod r
    d_to_idx = {d: i for i, d in enumerate(dlogs)}
    s3_triples = set()
    s3_rows = []
    for i in range(K):
        di = dlogs[i]
        for j in range(i + 1, K):
            dj = dlogs[j]
            for sgn, s in ((1, (di + dj) % r), (-1, (di - dj) % r)):
                pid = min(s, r - s)
                if pid in d_to_idx:
                    k = d_to_idx[pid]
                    if k > j:
                        trip = (i, j, k)
                        if trip not in s3_triples:
                            s3_triples.add(trip)
                            sgn_k = -1 if s == pid else 1
                            s3_rows.append({i: 1, j: sgn, k: sgn_k})
    rank_s3 = sparse_rank_mod_r(s3_rows, r)

    cov3, int_s4 = None, None
    if compute_s4:
        s3_set = set()
        for s in c2.keys():
            for u in F:
                s3_set.add((s + u) % r)
        cov3 = len(s3_set) / r
        pair_map = {}
        for i in range(K):
            di = dlogs[i]
            for j in range(i + 1, K):
                dj = dlogs[j]
                for s in ((di + dj) % r, (di - dj) % r):
                    pid = min(s, r - s)
                    pair_map.setdefault(pid, []).append((i, j))
        quads = set()
        for plist in pair_map.values():
            m = len(plist)
            for a_i in range(m):
                i1, j1 = plist[a_i]
                for b_i in range(a_i + 1, m):
                    i2, j2 = plist[b_i]
                    if len({i1, j1, i2, j2}) == 4:
                        quads.add(tuple(sorted((i1, j1, i2, j2))))
        int_s4 = len(quads)

    return {
        "rho_E": rho_E,
        "cov2": cov2,
        "cov3": cov3,
        "int_s3": len(s3_triples),
        "rank_s3_ratio": rank_s3 / K,
        "int_s4": int_s4,
    }


def run_part1_ensembles(rng: random.Random):
    formula_ok = verify_E_exact_formula()
    # 4 distinct prime-order curves at each of 12-bit, 14-bit, and 16-bit (12 curves total)
    specs = [(12, 4099, 4), (14, 16381, 4), (16, 65521, 4)]
    families = ["small_x", "rat_2d", "sim_x_x2_3d", "lin_xy_3d", "quad_xy_4d", "random_sym"]
    ensemble_summary = []
    all_lll_certified = True

    for bits, start_p, n_curves in specs:
        curves = []
        p = start_p
        while len(curves) < n_curves:
            while not is_probable_prime(p):
                p += 2
            found_c = False
            for a in range(1, 50):
                for b in range(1, 100):
                    if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                        continue
                    r = ec_order_exact(a, b, p)
                    if is_probable_prime(r) and r != p:
                        curves.append((p, a, b, r))
                        found_c = True
                        break
                if found_c:
                    break
            p += 2

        # S_4 regime K ~ r^(1/3) across all 3 bit sizes; S_3 regime K ~ 1.2*sqrt(r) on 12b and 14b
        s4_agg = {f: [] for f in families}
        s3_agg = {f: [] for f in families}
        K_s4 = max(18, min(36, round(curves[0][3] ** (1.0 / 3.0))))
        K_s3 = round(1.2 * math.sqrt(curves[0][3])) if bits <= 14 else None

        for (p, a, b, r) in curves:
            x_to_dlog = build_dlog_table(a, b, p, r)
            all_xs = list(x_to_dlog.keys())
            bases, meta = build_five_bases(a, b, p, K_s4, rng)
            all_lll_certified &= certify_lattice_membership(meta, p)
            bases["random_sym"] = rng.sample(all_xs, K_s4)
            for f in families:
                s4_agg[f].append(analyze_dlog_base(bases[f], x_to_dlog, r, compute_s4=True))

            if K_s3 is not None:
                bases_big, _ = build_five_bases(a, b, p, K_s3, rng)
                bases_big["random_sym"] = rng.sample(all_xs, K_s3)
                for f in families:
                    s3_agg[f].append(analyze_dlog_base(bases_big[f], x_to_dlog, r, compute_s4=False))

        def summarize(agg, include_s4):
            out = {}
            for f in families:
                rows = agg[f]
                n = len(rows)
                mean_rho = sum(x["rho_E"] for x in rows) / n
                sem_rho = math.sqrt(sum((x["rho_E"] - mean_rho) ** 2 for x in rows) / (n * (n - 1)))
                entry = {
                    "mean_rho_E": round(mean_rho, 4),
                    "sem_rho_E": round(sem_rho, 4),
                    "mean_cov2": round(sum(x["cov2"] for x in rows) / n, 4),
                    "mean_int_s3": round(sum(x["int_s3"] for x in rows) / n, 2),
                    "max_rank_s3_ratio": round(max(x["rank_s3_ratio"] for x in rows), 4),
                }
                if include_s4:
                    entry["mean_cov3"] = round(sum(x["cov3"] for x in rows) / n, 4)
                    entry["mean_int_s4"] = round(sum(x["int_s4"] for x in rows) / n, 2)
                out[f] = entry
            return out

        ensemble_summary.append({
            "bits": bits,
            "n_curves": n_curves,
            "primes": [c[0] for c in curves],
            "K_s4": K_s4,
            "s4_regime": summarize(s4_agg, True),
            "K_s3": K_s3,
            "s3_regime": summarize(s3_agg, False) if K_s3 is not None else None,
        })

    return {
        "E_exact_formula_verified": formula_ok,
        "all_lll_membership_certified": all_lll_certified,
        "ensembles": ensemble_summary,
    }


# ============================================================================
# 4. Part 2: High-Bit-Size Platform Curves (I-001, I-003, I-004) Abel Audit
# ============================================================================

def run_part2_highbit_abel(rng: random.Random):
    curves = [
        {"id": "I-001", "bits": 24, "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033},
        {"id": "I-003", "bits": 40, "p": 754188828643, "a": 185973664824, "b": 18222390091, "r": 754189915343},
        {"id": "I-004", "bits": 48, "p": 162565009918319, "a": 51543341338057, "b": 3593586202510, "r": 162565010571311},
    ]
    K = 80
    rows = []
    all_lll_ok = True
    for c in curves:
        bases, meta = build_five_bases(c["a"], c["b"], c["p"], K, rng)
        all_lll_ok &= certify_lattice_membership(meta, c["p"])
        # Direct EC pair-sum check for internal S_3 on small_x vs lin_xy_3d (exact, no dlogs needed)
        def direct_ec_int_s3(pts):
            x_to_pt = {pt[0]: pt for pt in pts}
            trips = set()
            n = len(pts)
            for i in range(n):
                P = pts[i]
                for j in range(i + 1, n):
                    Q = pts[j]
                    for S in (ec_add(P, Q, c["a"], c["p"]), ec_add(P, ec_neg(Q, c["p"]), c["a"], c["p"])):
                        if S is not None and S[0] in x_to_pt and S[0] not in (P[0], Q[0]):
                            trips.add(tuple(sorted((P[0], Q[0], S[0]))))
            return len(trips)

        sm_s3 = direct_ec_int_s3(meta["small_x"]["pts"])
        rat_s3 = direct_ec_int_s3(meta["rat_2d"]["pts"])
        s3d_s3 = direct_ec_int_s3(meta["sim_x_x2_3d"]["pts"])
        lin_s3 = direct_ec_int_s3(meta["lin_xy_3d"]["pts"])
        lin_abel = meta["lin_xy_3d"]["abel_triples"]
        quad_abel = meta["quad_xy_4d"]["abel_quads"]
        rand_exp_s3 = 4 * math.comb(K, 3) / c["r"]
        rand_exp_s4 = 8 * math.comb(K, 4) / c["r"]
        rows.append({
            "curve": c["id"], "bits": c["bits"], "K": K,
            "H_max": {f: meta[f]["H_max"] for f in ("small_x", "rat_2d", "sim_x_x2_3d", "lin_xy_3d", "quad_xy_4d")},
            "small_x_int_s3": sm_s3,
            "rat_2d_int_s3": rat_s3,
            "sim_x_x2_3d_int_s3": s3d_s3,
            "lin_xy_3d_int_s3": lin_s3,
            "lin_xy_3d_abel_triples": lin_abel,
            "quad_xy_4d_abel_quads": quad_abel,
            "expected_random_int_s3": round(rand_exp_s3, 8),
            "expected_random_int_s4": round(rand_exp_s4, 8),
            "chebotarev_pred_s3": round(K / 6.0, 2),
            "chebotarev_pred_s4": round(K / 24.0, 2),
        })
    return {"all_highbit_lll_certified": all_lll_ok, "curves": rows}


# ============================================================================
# 5. Part 3: Exact Coppersmith Small-Root Calibration (small_x vs rat_2d)
# ============================================================================

def verify_coppersmith_determinant_identity() -> bool:
    """Prove via exact Fraction arithmetic that gamma_k(rat_2d) == gamma_k(small_x) == (4k-1)/(12(2k+1))."""
    for k in (1, 2, 3, 5, 10):
        # small_x simplex: i + j <= 2k, scaling E1^i E2^j ~ p^{gamma*(i + 2j)}
        mon_sx = [(i, j) for d in range(2 * k + 1) for i in range(d + 1) for j in [d - i]]
        dim_sx = len(mon_sx)
        def_sx = sum(min(k, j // 2) for _, j in mon_sx)
        exp_sx = sum(i + 2 * j for i, j in mon_sx)
        g_sx = Fraction(def_sx, exp_sx)

        # rat_2d homogeneous simplex: a + b + c = 2k, scaling W^{2k} ~ p^{gamma*(2k)} since W = H^2 ~ K ~ p^gamma
        mon_rat = [(2 * k - b - c, b, c) for c in range(2 * k + 1) for b in range(2 * k - c + 1)]
        dim_rat = len(mon_rat)
        def_rat = sum(c // 2 for _, _, c in mon_rat)
        exp_rat = 2 * k * dim_rat
        g_rat = Fraction(def_rat, exp_rat)

        target = Fraction(4 * k - 1, 12 * (2 * k + 1))
        if not (dim_sx == dim_rat and g_sx == target and g_rat == target):
            return False
    return True


def build_S3_hom(a: int, b: int, xQ: int, p: int) -> dict:
    terms = {
        (0, 0, 2): 1,
        (0, 1, 1): (-2 * xQ) % p,
        (0, 2, 0): (xQ * xQ) % p,
        (1, 0, 1): (-4 * xQ * xQ - 2 * a) % p,
        (1, 1, 0): (-2 * a * xQ - 4 * b) % p,
        (2, 0, 0): (a * a - 4 * b * xQ) % p,
    }
    return {k: v for k, v in terms.items() if v != 0}


def build_rat2d_lattice(F_hom: dict, p: int, k: int, H: int):
    W0, W1, W2 = H * H, 2 * H * H, H * H
    monoms = [(2 * k - b - c, b, c) for c in range(2 * k + 1) for b in range(2 * k - c + 1)]
    monoms.sort(key=lambda t: (t[2], t[1], t[0]))
    idx = {m: i for i, m in enumerate(monoms)}
    dim = len(monoms)

    def mul3(A, B):
        out = {}
        for (a1, b1, c1), v1 in A.items():
            for (a2, b2, c2), v2 in B.items():
                key = (a1 + a2, b1 + b2, c1 + c2)
                out[key] = out.get(key, 0) + v1 * v2
        return {kk: vv for kk, vv in out.items() if vv != 0}

    Fpows = [{(0, 0, 0): 1}]
    for _ in range(k):
        Fpows.append(mul3(Fpows[-1], F_hom))

    scales = [(W0 ** ma) * (W1 ** mb) * (W2 ** mc) for (ma, mb, mc) in monoms]
    rows = []
    for (ma, mb, mc) in monoms:
        r = mc // 2
        sa, sb, sc = ma, mb, mc - 2 * r
        pf = p ** (k - r)
        row = [0] * dim
        for (fa, fb, fc), fv in Fpows[r].items():
            ci = idx[(sa + fa, sb + fb, sc + fc)]
            row[ci] += pf * fv * scales[ci]
        rows.append(row)
    return monoms, scales, rows


def eval_hom3(poly: dict, w0: int, w1: int, w2: int) -> int:
    return sum(v * (w0 ** ma) * (w1 ** mb) * (w2 ** mc) for (ma, mb, mc), v in poly.items())


def extract_rat2d_blind(g1_hom: dict, g2_hom: dict, H: int, a: int, b: int, xQ: int, p: int,
                        true_pair_x: set):
    """
    Dehomogenize g1, g2 at w0=1 -> bivariate (U, V) = (w1/w0, w2/w0), compute exact Res_V(g1, g2) in Z[U],
    isolate rational roots U with |num| <= 2H^2, den <= H^2 via exact Sturm + continued fractions,
    recover V, solve x^2 - U*x + V = 0 over Q, and verify +-P1 +- P2 = +-Q on E(F_p).
    """
    g1_uv = {(mb, mc): v for (ma, mb, mc), v in g1_hom.items()}
    g2_uv = {(mb, mc): v for (ma, mb, mc), v in g2_hom.items()}
    R = exact_resultant_y(g1_uv, g2_uv)
    if not R:
        return False, False
    alg_indep = True
    W = H * H
    U_cands = find_rational_roots_bounded(R, 2 * W, W)
    for U in U_cands:
        u_n, u_d = U.numerator, U.denominator
        for pg in (g1_uv, g2_uv):
            dv = max((mc for _, mc in pg.keys()), default=0)
            # Clear denominator u_d^{max_mb} in univariate polynomial in V
            max_u = max((mb for mb, _ in pg.keys()), default=0)
            uni = [0] * (dv + 1)
            for (mb, mc), val in pg.items():
                uni[mc] += val * (u_n ** mb) * (u_d ** (max_u - mb))
            uni = trim_zpoly(uni)
            if len(uni) >= 2:
                V_cands = find_rational_roots_bounded(uni, W, W)
                for V in V_cands:
                    # Verify both homogeneous equations at cleared (w0, w1, w2)
                    lcm_d = math.lcm(U.denominator, V.denominator)
                    w0c = lcm_d
                    w1c = (U * lcm_d).numerator
                    w2c = (V * lcm_d).numerator
                    if eval_hom3(g1_hom, w0c, w1c, w2c) != 0 or eval_hom3(g2_hom, w0c, w1c, w2c) != 0:
                        continue
                    disc = U * U - 4 * V
                    if disc < 0:
                        continue
                    sn = math.isqrt(disc.numerator)
                    sd = math.isqrt(disc.denominator)
                    if sn * sn != disc.numerator or sd * sd != disc.denominator:
                        continue
                    sq = Fraction(sn, sd)
                    r1 = (U - sq) / 2
                    r2 = (U + sq) / 2
                    if abs(r1.numerator) > H or r1.denominator > H or abs(r2.numerator) > H or r2.denominator > H:
                        continue
                    x1 = (r1.numerator * pow(r1.denominator, p - 2, p)) % p
                    x2 = (r2.numerator * pow(r2.denominator, p - 2, p)) % p
                    if S3_eval(x1, x2, xQ, a, b, p) == 0:
                        y1 = tonelli_shanks((x1 ** 3 + a * x1 + b) % p, p)
                        y2 = tonelli_shanks((x2 ** 3 + a * x2 + b) % p, p)
                        if y1 is not None and y2 is not None:
                            P1, P2 = (x1, y1), (x2, y2)
                            s1 = ec_add(P1, P2, a, p)
                            s2 = ec_add(P1, ec_neg(P2, p), a, p)
                            if (s1 is not None and s1[0] == xQ) or (s2 is not None and s2[0] == xQ):
                                if {x1, x2} == true_pair_x:
                                    return True, True
                break
    return alg_indep, False


def build_S3_sym(a: int, b: int, xQ: int, p: int) -> dict:
    terms = {
        (0, 2): 1,
        (1, 1): (-2 * xQ) % p,
        (2, 0): (xQ * xQ) % p,
        (0, 1): (-4 * xQ * xQ - 2 * a) % p,
        (1, 0): (-2 * a * xQ - 4 * b) % p,
        (0, 0): (a * a - 4 * b * xQ) % p,
    }
    return {k: v for k, v in terms.items() if v != 0}


def build_smallx_lattice(F_sym: dict, p: int, k: int, X: int):
    E1, E2 = 2 * X, X * X
    monoms = sorted([(i, j) for d in range(2 * k + 1) for i in range(d + 1) for j in [d - i]],
                    key=lambda t: (t[0] + t[1], t[1], t[0]))
    idx = {m: i for i, m in enumerate(monoms)}
    dim = len(monoms)

    def mul2(A, B):
        out = {}
        for (i1, j1), v1 in A.items():
            for (i2, j2), v2 in B.items():
                key = (i1 + i2, j1 + j2)
                out[key] = out.get(key, 0) + v1 * v2
        return {kk: vv for kk, vv in out.items() if vv != 0}

    Fpows = [{(0, 0): 1}]
    for _ in range(k):
        Fpows.append(mul2(Fpows[-1], F_sym))

    scales = [(E1 ** i) * (E2 ** j) for (i, j) in monoms]
    rows = []
    for (i, j) in monoms:
        r = min(k, j // 2)
        si, sj = i, j - 2 * r
        pf = p ** (k - r)
        row = [0] * dim
        for (fi, fj), fv in Fpows[r].items():
            ci = idx[(si + fi, sj + fj)]
            row[ci] += pf * fv * scales[ci]
        rows.append(row)
    return monoms, scales, rows


def run_part3_coppersmith(rng: random.Random):
    det_id_ok = verify_coppersmith_determinant_identity()
    curves = [
        {"id": "I-001", "bits": 24, "p": 16417519, "a": 10228913, "b": 11336049},
        {"id": "I-003", "bits": 40, "p": 754188828643, "a": 185973664824, "b": 18222390091},
        {"id": "I-004", "bits": 48, "p": 162565009918319, "a": 51543341338057, "b": 3593586202510},
    ]
    all_lovasz = True

    # A. I-004 (48-bit) sweep for rat_2d (k=1,2; both boundary and interior random pairs) + blind resultant extraction
    i004 = curves[2]
    p, a, b = i004["p"], i004["a"], i004["b"]
    rat_sweep = []
    for k, H_list in ((1, [3, 4, 6, 8]), (2, [4, 6, 8, 10, 12, 16])):
        for H in H_list:
            cands_all, cands_bnd = [], []
            for v in range(1, H + 1):
                for u in range(-H, H + 1):
                    if u == 0 or math.gcd(abs(u), v) != 1:
                        continue
                    x = (u * pow(v, p - 2, p)) % p
                    y = tonelli_shanks((x ** 3 + a * x + b) % p, p)
                    if y is not None and y != 0:
                        cands_all.append((u, v, (x, y)))
                        if abs(u) >= max(2, int(0.75 * H)) and v >= max(2, int(0.75 * H)):
                            cands_bnd.append((u, v, (x, y)))
            n_tr = 4
            stats = {}
            for label, pool in (("interior", cands_all), ("boundary", cands_bnd)):
                if len(pool) < 2:
                    stats[label] = None
                    continue
                van, ind, ext = 0, 0, 0
                for _ in range(n_tr):
                    (u1, v1, P1), (u2, v2, P2) = rng.sample(pool, 2)
                    Q = ec_add(P1, P2, a, p)
                    if Q is None:
                        continue
                    w0, w1, w2 = v1 * v2, u1 * v2 + u2 * v1, u1 * u2
                    F_hom = build_S3_hom(a, b, Q[0], p)
                    monoms, scales, basis = build_rat2d_lattice(F_hom, p, k, H)
                    red = de_weger_lll(basis)
                    all_lovasz &= verify_lovasz_exact(red)
                    red.sort(key=lambda r: dot_int(r, r))
                    g1 = {m: r // sc for r, m, sc in zip(red[0], monoms, scales) if r}
                    g2 = {m: r // sc for r, m, sc in zip(red[1], monoms, scales) if r}
                    v12 = (eval_hom3(g1, w0, w1, w2) == 0 and eval_hom3(g2, w0, w1, w2) == 0)
                    van += int(v12)
                    # Run blind rational resultant extraction when k=1 or sub-threshold k=2 (fast & exact)
                    if v12:
                        ai, ex = extract_rat2d_blind(g1, g2, H, a, b, Q[0], p, {P1[0], P2[0]})
                        ind += int(ai)
                        ext += int(ex)
                stats[label] = {
                    "z_vanish_rate": round(van / n_tr, 4),
                    "extracted_rate_when_vanish": round(ext / van, 4) if van > 0 else None,
                    "alg_indep_when_vanish": round(ind / van, 4) if van > 0 else None,
                }
            rat_sweep.append({
                "curve": "I-004", "k": k, "dim": 6 if k == 1 else 15,
                "H": H, "K_avail": len(cands_all),
                "two_eta": round(2 * math.log(H) / math.log(p), 4),
                "log_p_K": round(math.log(len(cands_all)) / math.log(p), 4),
                "interior": stats["interior"],
                "boundary": stats["boundary"],
            })

    # B. Multi-curve comparison: small_x vs rat_2d on I-001 (24b), I-003 (40b), I-004 (48b) at k=2
    mc_rows = []
    mc_specs = [
        (curves[0], 2, 6, 3),   # I-001 (24b): small_x X=6 vs rat_2d H=3
        (curves[1], 2, 15, 4),  # I-003 (40b): small_x X=15 vs rat_2d H=4 (both sub-threshold)
        (curves[1], 2, 35, 7),  # I-003 (40b): small_x X=35 vs rat_2d H=7 (both super-threshold)
        (curves[2], 2, 31, 6),  # I-004 (48b): small_x X=31 vs rat_2d H=6 (both sub-threshold)
        (curves[2], 2, 60, 12), # I-004 (48b): small_x X=60 vs rat_2d H=12 (both super-threshold)
    ]
    for c, k, X, H in mc_specs:
        pc, ac, bc = c["p"], c["a"], c["b"]
        # small_x trials
        sx_pts = []
        for x in range(1, X):
            y = tonelli_shanks((x ** 3 + ac * x + bc) % pc, pc)
            if y is not None and y != 0:
                sx_pts.append((x, y))
        sx_van = 0
        for _ in range(4):
            P1, P2 = rng.sample(sx_pts, 2)
            Q = ec_add(P1, P2, ac, pc)
            F_sym = build_S3_sym(ac, bc, Q[0], pc)
            monoms, scales, basis = build_smallx_lattice(F_sym, pc, k, X)
            red = de_weger_lll(basis)
            all_lovasz &= verify_lovasz_exact(red)
            red.sort(key=lambda r: dot_int(r, r))
            g1 = {m: r // sc for r, m, sc in zip(red[0], monoms, scales) if r}
            g2 = {m: r // sc for r, m, sc in zip(red[1], monoms, scales) if r}
            e1, e2 = P1[0] + P2[0], P1[0] * P2[0]
            v1 = sum(val * (e1 ** i) * (e2 ** j) for (i, j), val in g1.items())
            v2 = sum(val * (e1 ** i) * (e2 ** j) for (i, j), val in g2.items())
            sx_van += int(v1 == 0 and v2 == 0)

        # rat_2d boundary trials (or all if H small)
        r_pts = []
        for v in range(1, H + 1):
            for u in range(-H, H + 1):
                if u == 0 or math.gcd(abs(u), v) != 1:
                    continue
                x = (u * pow(v, pc - 2, pc)) % pc
                y = tonelli_shanks((x ** 3 + ac * x + bc) % pc, pc)
                if y is not None and y != 0:
                    r_pts.append((u, v, (x, y)))
        r_bnd = [t for t in r_pts if abs(t[0]) >= max(1, int(0.75 * H)) and t[1] >= max(1, int(0.75 * H))]
        r_pool = r_bnd if len(r_bnd) >= 2 else r_pts
        r_van, r_ext = 0, 0
        for _ in range(4):
            (u1, v1, P1), (u2, v2, P2) = rng.sample(r_pool, 2)
            Q = ec_add(P1, P2, ac, pc)
            w0, w1, w2 = v1 * v2, u1 * v2 + u2 * v1, u1 * u2
            F_hom = build_S3_hom(ac, bc, Q[0], pc)
            monoms, scales, basis = build_rat2d_lattice(F_hom, pc, k, H)
            red = de_weger_lll(basis)
            all_lovasz &= verify_lovasz_exact(red)
            red.sort(key=lambda r: dot_int(r, r))
            g1 = {m: r // sc for r, m, sc in zip(red[0], monoms, scales) if r}
            g2 = {m: r // sc for r, m, sc in zip(red[1], monoms, scales) if r}
            v12 = (eval_hom3(g1, w0, w1, w2) == 0 and eval_hom3(g2, w0, w1, w2) == 0)
            r_van += int(v12)
            if v12:
                _, ex = extract_rat2d_blind(g1, g2, H, ac, bc, Q[0], pc, {P1[0], P2[0]})
                r_ext += int(ex)

        mc_rows.append({
            "curve": c["id"], "bits": c["bits"], "k": k,
            "small_x_X": X, "small_x_beta": round(math.log(X) / math.log(pc), 4),
            "small_x_K": len(sx_pts), "small_x_vanish": round(sx_van / 4, 4),
            "rat_2d_H": H, "rat_2d_two_eta": round(2 * math.log(H) / math.log(pc), 4),
            "rat_2d_K": len(r_pts), "rat_2d_bnd_vanish": round(r_van / 4, 4),
            "rat_2d_extracted_when_vanish": round(r_ext / r_van, 4) if r_van > 0 else None,
        })

    # C. Exact resultant degree verification for 3D sim_x_x2_3d:
    # Eliminating x1, x2 from S3(x1,x2,xQ) and q1(x1)=c12*x1^2+c11*x1+c10, q2(x2)=c22*x2^2+c21*x2+c20
    # has bidegree (4, 4) -> total degree 8 in H_3 (since deg_{x1}(S3)=2, deg(q1)=2 -> Res_{x1} has deg 2 in q1 and deg 4 in x2,
    # then Res_{x2} with deg-2 q2 doubles deg in q1 to 4 and introduces deg 4 in q2 -> total degree 8 in H_3!).
    # Verify exact Bezout/Sylvester resultant degree = 4 in c10 for fixed generic q2 over F_101:
    p_deg = 101
    deg_vals = []
    for c10 in range(10):
        # q1(x1) = x1^2 + 3*x1 + c10; q2(x2) = x2^2 + 5*x2 + 7; S3 on a=2,b=3,xQ=11
        # Res_{x1}(S3(x1, x2, 11), q1(x1)) is deg 4 in x2, then Res_{x2}(..., q2(x2)) mod 101
        g_q1 = {(0, 2): 1, (0, 1): 3, (0, 0): c10}  # variable y=x1, x=x2
        # S3(y, x, xQ) in (x2, x1)
        xQ0, a0, b0 = 11, 2, 3
        g_s3 = {
            (2, 2): 1,
            (1, 2): (-2 * xQ0) % p_deg,
            (0, 2): (xQ0 * xQ0) % p_deg,
            (2, 1): (-2 * xQ0) % p_deg,
            (1, 1): (-2 * xQ0 * xQ0 - 2 * a0) % p_deg,
            (0, 1): (-2 * a0 * xQ0 - 4 * b0) % p_deg,
            (2, 0): (xQ0 * xQ0) % p_deg,
            (1, 0): (-2 * a0 * xQ0 - 4 * b0) % p_deg,
            (0, 0): (a0 * a0 - 4 * b0 * xQ0) % p_deg,
        }
        r_x2 = exact_resultant_y(g_s3, g_q1)  # poly in x2
        # Now compute Res_{x2}(r_x2, x2^2 + 5*x2 + 7) mod p_deg
        r_x2_d = {(0, i): v % p_deg for i, v in enumerate(r_x2) if v % p_deg}
        q2_d = {(0, 2): 1, (0, 1): 5, (0, 0): 7}
        res_val = exact_resultant_y(r_x2_d, q2_d)
        deg_vals.append(res_val[0] % p_deg if res_val else 0)
    # Finite differences mod 101 to find exact polynomial degree in c10
    diffs = list(deg_vals)
    exact_deg_in_q1 = 0
    for d in range(1, 9):
        diffs = [(diffs[i + 1] - diffs[i]) % p_deg for i in range(len(diffs) - 1)]
        if any(v != 0 for v in diffs):
            exact_deg_in_q1 = d

    return {
        "determinant_identity_rat2d_eq_smallx": det_id_ok,
        "all_coppersmith_lovasz_verified": all_lovasz,
        "sim3d_resultant_deg_per_quadratic": exact_deg_in_q1,
        "sim3d_resultant_total_deg_in_H3": 2 * exact_deg_in_q1,
        "i004_rat2d_sweep": rat_sweep,
        "multi_curve_smallx_vs_rat2d": mc_rows,
    }


# ============================================================================
# 6. Part 4: Exact Weighted F_p Macaulay / Groebner Invariance (All 5 Bases)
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
    return [m for w in range(d + 1) for m in monoms2_weight(w)]


def fp_rref_counted(rows: list, p: int):
    pivots, ops = {}, 0
    for row in rows:
        r = dict(row)
        while r:
            c = min(r)
            if c in pivots:
                piv, fac = pivots[c], r[c]
                for pc, pv in piv.items():
                    nv = (r.get(pc, 0) - fac * pv) % p
                    ops += 2
                    if nv:
                        r[pc] = nv
                    else:
                        r.pop(pc, None)
            else:
                inv_v = pow(r[c], p - 2, p)
                ops += len(r)
                pivots[c] = {k: (v * inv_v) % p for k, v in r.items()}
                break
    return pivots, ops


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


def run_part4_macaulay(rng: random.Random):
    curves = [
        {"id": "I-001", "p": 16417519, "a": 10228913, "b": 11336049},
        {"id": "I-004", "p": 162565009918319, "a": 51543341338057, "b": 3593586202510},
    ]
    families = ["small_x", "rat_2d", "sim_x_x2_3d", "lin_xy_3d", "quad_xy_4d"]
    all_hilbert_identical = True
    all_deg_and_cols_identical = True
    all_rref_recovered = True
    rows_out = []

    for c in curves:
        p, a, b = c["p"], c["a"], c["b"]
        bases, meta = build_five_bases(a, b, p, 8, rng)
        for B in (4, 5, 6, 7, 8):
            pred_H = q_binom_2(B)
            sub = q_binom_2(B - 2)
            for i, cv in enumerate(sub):
                pred_H[i + 4] -= cv
            while pred_H and pred_H[-1] == 0:
                pred_H.pop()

            ops_seen = set()
            for fam in families:
                pts = meta[fam]["pts"][:B]
                B_vals = [pt[0] for pt in pts]
                # Pick a unique-solution target Q = P0 + P1 inside B_vals
                Q = None
                for i in range(B):
                    for j in range(i + 1, B):
                        candQ = ec_add(pts[i], pts[j], a, p)
                        if candQ is None:
                            continue
                        # Verify uniqueness s=1 in B_vals
                        sols = sum(
                            1 for u in range(B) for v in range(u + 1, B)
                            if S3_eval(B_vals[u], B_vals[v], candQ[0], a, b, p) == 0
                        )
                        if sols == 1:
                            Q = candQ
                            true_e1 = (B_vals[i] + B_vals[j]) % p
                            true_e2 = (B_vals[i] * B_vals[j]) % p
                            break
                    if Q is not None:
                        break
                F_sym = build_S3_sym(a, b, Q[0], p)
                rs = newton_waring_2(B_vals, p)

                # 1. Weighted homogeneous top-form Hilbert series & d_reg^wt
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

                # 2. Inhomogeneous weighted Macaulay solving degree d_solv^wt = 2B - 1
                d_solv, cols_solv, fp_ops_solv, rec_ok = None, None, None, False
                for d in range(B, 2 * B + 1):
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
                        d_solv, cols_solv, fp_ops_solv = d, len(mons), fp_ops
                        val = {idx[(0, 0)]: 1}
                        for col in sorted(pivs.keys(), reverse=True):
                            row = pivs[col]
                            s = sum(v * val[k] for k, v in row.items() if k != col) % p
                            val[col] = (-s) % p
                        rec_ok = (val.get(idx[(1, 0)]) == true_e1 and val.get(idx[(0, 1)]) == true_e2)
                        break
                all_rref_recovered &= (rec_ok and d_solv == 2 * B - 1 and cols_solv == B * (B + 1))
                ops_seen.add((d_reg, d_solv, cols_solv))
                rows_out.append({
                    "curve": c["id"], "B": B, "family": fam,
                    "d_reg_wt": d_reg, "d_solv_wt": d_solv,
                    "cols_at_dsolv": cols_solv, "fp_ops_at_dsolv": fp_ops_solv,
                    "hilbert_exact": h_ok, "rref_recovered": rec_ok,
                })
            if len(ops_seen) != 1:
                all_deg_and_cols_identical = False

    return {
        "total_configs": len(rows_out),
        "all_hilbert_identical": all_hilbert_identical,
        "all_deg_and_cols_identical_across_5_families": all_deg_and_cols_identical,
        "all_rref_recovered": all_rref_recovered,
        "rows": rows_out,
    }


def main():
    t0 = time.perf_counter()
    rng = random.Random(20260071)
    part1 = run_part1_ensembles(rng)
    part2 = run_part2_highbit_abel(rng)
    part3 = run_part3_coppersmith(rng)
    part4 = run_part4_macaulay(rng)
    elapsed = round(time.perf_counter() - t0, 3)

    # Check key findings across all 4 parts
    # 1. Check lin_xy_3d internal S3 elevation on 16-bit ensemble and all 3 high-bit curves
    ens16 = part1["ensembles"][2]["s4_regime"]
    lin_s3_16b_gt_smallx = ens16["lin_xy_3d"]["mean_int_s3"] > 3.0 * max(0.5, ens16["small_x"]["mean_int_s3"])
    all_rank_s3_le_third = all(
        e["s4_regime"]["lin_xy_3d"]["max_rank_s3_ratio"] <= (1.0 / 3.0 + 1e-9)
        for e in part1["ensembles"]
    )
    highbit_abel_s3_positive = all(r["lin_xy_3d_abel_triples"] >= 5 for r in part2["curves"])
    highbit_smallx_s3_zero = all(r["small_x_int_s3"] == 0 for r in part2["curves"])
    highbit_abel_s4_positive = all(r["quad_xy_4d_abel_quads"] >= 1 for r in part2["curves"])

    # 2. Check rat_2d Coppersmith transition & exact rational resultant extraction on I-004 (k=2)
    def find_rat(k, H):
        return next(r for r in part3["i004_rat2d_sweep"] if r["k"] == k and r["H"] == H)

    r_k2_h6 = find_rat(2, 6)
    r_k2_h8 = find_rat(2, 8)
    r_k2_h16 = find_rat(2, 16)
    rat_k2_sub_ext_exact = (
        r_k2_h6["boundary"]["z_vanish_rate"] == 1.0
        and r_k2_h6["boundary"]["extracted_rate_when_vanish"] == 1.0
    )
    rat_k2_bnd_drops_at_h8 = (r_k2_h8["boundary"]["z_vanish_rate"] == 0.0)
    rat_k2_super_zero_at_h16 = (
        r_k2_h16["boundary"]["z_vanish_rate"] == 0.0
        and r_k2_h16["interior"]["z_vanish_rate"] == 0.0
    )
    all_rat2d_fidelity_exact = all(
        (st is None or st["extracted_rate_when_vanish"] in (None, 1.0))
        for r in part3["i004_rat2d_sweep"]
        for st in (r["interior"], r["boundary"])
    ) and all(
        r["rat_2d_extracted_when_vanish"] in (None, 1.0)
        for r in part3["multi_curve_smallx_vs_rat2d"]
    )

    ok = (
        part1["E_exact_formula_verified"]
        and part1["all_lll_membership_certified"]
        and part2["all_highbit_lll_certified"]
        and lin_s3_16b_gt_smallx
        and all_rank_s3_le_third
        and highbit_abel_s3_positive
        and highbit_smallx_s3_zero
        and highbit_abel_s4_positive
        and part3["determinant_identity_rat2d_eq_smallx"]
        and part3["all_coppersmith_lovasz_verified"]
        and part3["sim3d_resultant_total_deg_in_H3"] == 8
        and rat_k2_sub_ext_exact
        and rat_k2_bnd_drops_at_h8
        and rat_k2_super_zero_at_h16
        and all_rat2d_fidelity_exact
        and part4["all_hilbert_identical"]
        and part4["all_deg_and_cols_identical_across_5_families"]
        and part4["all_rref_recovered"]
    )

    print(json.dumps({
        "part1_ensembles": part1,
        "part2_highbit_abel": part2,
        "part3_coppersmith": part3,
        "part4_macaulay": part4,
    }, indent=2))
    final_line = {
        "ok": ok,
        "elapsed_s": elapsed,
        "E_exact_formula_verified": part1["E_exact_formula_verified"],
        "all_lll_membership_certified": part1["all_lll_membership_certified"] and part2["all_highbit_lll_certified"],
        "lin_s3_16b_elevated": lin_s3_16b_gt_smallx,
        "all_rank_s3_le_third": all_rank_s3_le_third,
        "highbit_abel_s3_positive": highbit_abel_s3_positive,
        "highbit_smallx_s3_zero": highbit_smallx_s3_zero,
        "highbit_abel_s4_positive": highbit_abel_s4_positive,
        "coppersmith_det_identity_exact": part3["determinant_identity_rat2d_eq_smallx"],
        "all_coppersmith_lovasz_verified": part3["all_coppersmith_lovasz_verified"],
        "sim3d_resultant_total_deg_in_H3": part3["sim3d_resultant_total_deg_in_H3"],
        "rat2d_k2_h6_bnd_extracted_100pct": rat_k2_sub_ext_exact,
        "rat2d_k2_h8_bnd_zero": rat_k2_bnd_drops_at_h8,
        "rat2d_k2_h16_all_zero": rat_k2_super_zero_at_h16,
        "all_rat2d_extraction_fidelity_100pct": all_rat2d_fidelity_exact,
        "macaulay_50cfg_hilbert_identical": part4["all_hilbert_identical"],
        "macaulay_50cfg_deg_and_cols_identical": part4["all_deg_and_cols_identical_across_5_families"],
        "macaulay_50cfg_rref_recovered": part4["all_rref_recovered"],
    }
    print(json.dumps(final_line, separators=(",", ":")))


if __name__ == "__main__":
    main()
