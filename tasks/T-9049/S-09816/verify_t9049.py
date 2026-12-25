#!/usr/bin/env python3
"""Self-contained synthetic-curve experiment for T-9049:
(a) Symbolic construction of Semaev S_4(x1,x2,x3,x4) = Res_u(S_3(x1,x2,u), S_3(x3,x4,u)) over Z,
    symmetry verification (24 permutations), and numeric verification across certified 16-24-bit
    prime-order elliptic curves that S_4 vanishes iff exists signs eps_i in {+-1} with sum eps_i P_i = O.
(b) Exact per-variable degree growth d(m) for m = 2, 3, 4, 5 over Z (including exact 6x6 Sylvester
    resultant for S_5 in all 5 variables and numeric S_5 verification) vs Semaev's 2^(m-2) theorem
    and the folklore index-calculus growth conjecture.
(c) Small-scale decomposition & index-calculus relation-yield experiment with explicit seeds,
    sample sizes, brute-force S_4 algebraic cross-check, and two scaling slices across 16-24-bit curves:
      - Fixed large factor base (B_F = 1000 across 18/20/22/24-bit + dedicated B_F = 2000 on 20-bit)
      - Balanced sqrt-scaled factor base (B_F = floor(0.5*sqrt(r)) across 16/18/20/22/24-bit)
(d) Deterministic, timing-free flat JSON output on stdout (ECDLP_RESULT_JSON: ...); wall-clock
    timings on stderr. Runs in <15s and <100MB using pure Python stdlib (with optional SymPy
    cross-check if sympy is installed).
"""

import itertools
import json
import math
import random
import sys
import time


# =============================================================================
# 1. Exact multivariate polynomial arithmetic over Z[A, B, x1, x2, x3, x4]
#    Monomial representation: tuple of 6 non-negative ints (eA, eB, e1, e2, e3, e4)
# =============================================================================

def mp_add(p, q):
    r = dict(p)
    for m, c in q.items():
        v = r.get(m, 0) + c
        if v:
            r[m] = v
        elif m in r:
            del r[m]
    return r


def mp_sub(p, q):
    r = dict(p)
    for m, c in q.items():
        v = r.get(m, 0) - c
        if v:
            r[m] = v
        elif m in r:
            del r[m]
    return r


def mp_mul(p, q):
    r = {}
    for m1, c1 in p.items():
        a1, b1, x1, x2, x3, x4 = m1
        for m2, c2 in q.items():
            m = (a1 + m2[0], b1 + m2[1], x1 + m2[2], x2 + m2[3], x3 + m2[4], x4 + m2[5])
            r[m] = r.get(m, 0) + c1 * c2
    return {m: c for m, c in r.items() if c != 0}


def mp_scale(k, p):
    if k == 0:
        return {}
    return {m: k * c for m, c in p.items()}


def mp_var(idx):
    e = [0, 0, 0, 0, 0, 0]
    e[idx] = 1
    return {tuple(e): 1}


def mp_const(c):
    return {} if c == 0 else {(0, 0, 0, 0, 0, 0): c}


def mp_permute_x(p, perm):
    """Permute (x1, x2, x3, x4) exponents according to 4-tuple perm of {0,1,2,3}."""
    r = {}
    for (eA, eB, e1, e2, e3, e4), c in p.items():
        xs = (e1, e2, e3, e4)
        m = (eA, eB, xs[perm[0]], xs[perm[1]], xs[perm[2]], xs[perm[3]])
        r[m] = c
    return r


def mp_eval_mod(p, A, B, x1, x2, x3, x4, mod):
    """Evaluate multivariate polynomial p in Z[A,B,x1,x2,x3,x4] modulo mod."""
    # Precompute small powers of each variable
    vals = (A % mod, B % mod, x1 % mod, x2 % mod, x3 % mod, x4 % mod)
    max_e = [0] * 6
    for m in p:
        for i in range(6):
            if m[i] > max_e[i]:
                max_e[i] = m[i]
    pows = []
    for i in range(6):
        arr = [1] * (max_e[i] + 1)
        v = vals[i]
        for k in range(1, max_e[i] + 1):
            arr[k] = (arr[k - 1] * v) % mod
        pows.append(arr)
    p0, p1, p2, p3, p4, p5 = pows
    acc = 0
    for (e0, e1, e2, e3, e4, e5), c in p.items():
        term = (c % mod) * p0[e0] % mod
        term = term * p1[e1] % mod
        term = term * p2[e2] % mod
        term = term * p3[e3] % mod
        term = term * p4[e4] % mod
        term = term * p5[e5] % mod
        acc += term
    return acc % mod


def build_S3_coeffs_in_u(idx_a, idx_b):
    """Return (c2, c1, c0) in Z[A, B, x1, x2, x3, x4] such that
    S_3(x_a, x_b, u) = c2 * u^2 + c1 * u + c0.
    """
    A = mp_var(0)
    B = mp_var(1)
    xa = mp_var(idx_a)
    xb = mp_var(idx_b)
    diff = mp_sub(xa, xb)
    s = mp_add(xa, xb)
    prod = mp_mul(xa, xb)

    c2 = mp_mul(diff, diff)
    # c1 = -2 * ((xa + xb)*(xa*xb + A) + 2*B)
    c1 = mp_scale(-2, mp_add(mp_mul(s, mp_add(prod, A)), mp_scale(2, B)))
    # c0 = (xa*xb - A)^2 - 4*B*(xa + xb)
    pa = mp_sub(prod, A)
    c0 = mp_sub(mp_mul(pa, pa), mp_scale(4, mp_mul(B, s)))
    return c2, c1, c0


def build_S3_poly():
    """Construct S_3(x1, x2, x3) in Z[A, B, x1, x2, x3, x4] (e4 = 0)."""
    c2, c1, c0 = build_S3_coeffs_in_u(2, 3)
    x3 = mp_var(4)
    x3_sq = mp_mul(x3, x3)
    return mp_add(mp_add(mp_mul(c2, x3_sq), mp_mul(c1, x3)), c0)


def build_S4_poly():
    """Construct S_4(x1, x2, x3, x4) = Res_u(S_3(x1, x2, u), S_3(x3, x4, u)) over Z.
    For quadratics c2*u^2 + c1*u + c0 and d2*u^2 + d1*u + d0:
      Res_u = (c2*d0 - c0*d2)^2 - (c2*d1 - c1*d2)*(c1*d0 - c0*d1).
    """
    c2, c1, c0 = build_S3_coeffs_in_u(2, 3)
    d2, d1, d0 = build_S3_coeffs_in_u(4, 5)
    t1 = mp_sub(mp_mul(c2, d0), mp_mul(c0, d2))
    t2 = mp_sub(mp_mul(c2, d1), mp_mul(c1, d2))
    t3 = mp_sub(mp_mul(c1, d0), mp_mul(c0, d1))
    return mp_sub(mp_mul(t1, t1), mp_mul(t2, t3))


# =============================================================================
# 2. Exact univariate polynomial arithmetic over Z[x] and 6x6 Sylvester resultant
#    for S_5(x1, x2, x3, x4, x5) = Res_u(S_4(x1, x2, x3, u), S_3(x4, x5, u))
# =============================================================================

def up_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def up_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return up_trim(res)


def up_sub(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    return up_trim(res)


def up_mul(a, b):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] += ai * bj
    return up_trim(res)


def up_det_sylvester_4_2(p_coeffs, q_coeffs):
    """Exact 6x6 Sylvester determinant of:
      P(u) = p4*u^4 + p3*u^3 + p2*u^2 + p1*u + p0  (p_coeffs = [p4, p3, p2, p1, p0])
      Q(u) = q2*u^2 + q1*u + q0                    (q_coeffs = [q2, q1, q0])
    where each entry is a univariate polynomial in Z[x] (list of ints low-to-high).
    Uses exact Laplace expansion along the two P-rows (rows 0 and 1) into 2x2 x 4x4 minors
    (since rows 2..5 are a banded Toeplitz matrix of Q, only 15 nonzero 2x2 minors exist).
    """
    Z = []
    # Build 6x6 Sylvester matrix M
    M = [
        [p_coeffs[0], p_coeffs[1], p_coeffs[2], p_coeffs[3], p_coeffs[4], Z],
        [Z,           p_coeffs[0], p_coeffs[1], p_coeffs[2], p_coeffs[3], p_coeffs[4]],
        [q_coeffs[0], q_coeffs[1], q_coeffs[2], Z,           Z,           Z],
        [Z,           q_coeffs[0], q_coeffs[1], q_coeffs[2], Z,           Z],
        [Z,           Z,           q_coeffs[0], q_coeffs[1], q_coeffs[2], Z],
        [Z,           Z,           Z,           q_coeffs[0], q_coeffs[1], q_coeffs[2]],
    ]

    # Exact recursive determinant with memoization over column bitmask (rows r..5)
    memo = {}

    def det_sub(row, cols):
        if row == 6:
            return [1]
        key = (row, cols)
        if key in memo:
            return memo[key]
        total = []
        sign = 1
        for idx, c in enumerate(cols):
            entry = M[row][c]
            if entry:
                sub = det_sub(row + 1, cols[:idx] + cols[idx + 1:])
                if sub:
                    prod = up_mul(entry, sub)
                    if sign == 1:
                        total = up_add(total, prod)
                    else:
                        total = up_sub(total, prod)
            sign = -sign
        memo[key] = total
        return total

    return det_sub(0, (0, 1, 2, 3, 4, 5))


def S5_univariate_in_var(S4_poly, A_val, B_val, free_idx, fixed_vals):
    """Compute S_5(x1, x2, x3, x4, x5) as an exact univariate polynomial in Z[x_{free_idx}]
    where free_idx in {0,1,2,3,4} (representing x1..x5) and fixed_vals gives the integer values
    for the other 4 variables.
    S_5(x1,x2,x3,x4,x5) = Res_u(S_4(x1,x2,x3,u), S_3(x4,x5,u)).
    """
    # Build P(u) = S_4(x1, x2, x3, u) with coefficients in Z[x] (degree <= 4 in u)
    # In S4_poly, monomials are (eA, eB, e1, e2, e3, eu)
    p_by_u = [[], [], [], [], []]  # index = degree in u (0..4)
    for (eA, eB, e1, e2, e3, eu), c in S4_poly.items():
        coeff = c * (A_val ** eA) * (B_val ** eB)
        deg_x = 0
        exps = (e1, e2, e3)
        for j in range(3):
            if j == free_idx:
                deg_x += exps[j]
            else:
                coeff *= fixed_vals[j] ** exps[j]
        if coeff != 0:
            term = [0] * deg_x + [coeff]
            p_by_u[eu] = up_add(p_by_u[eu], term)

    # Build Q(u) = S_3(x4, x5, u) with coefficients in Z[x] (degree <= 2 in u)
    # x4 is var index 3, x5 is var index 4
    def var_as_up(idx):
        if idx == free_idx:
            return [0, 1]
        v = fixed_vals[idx]
        return [] if v == 0 else [v]

    x4p = var_as_up(3)
    x5p = var_as_up(4)
    Ap = [] if A_val == 0 else [A_val]
    Bp = [] if B_val == 0 else [B_val]
    diff = up_sub(x4p, x5p)
    s = up_add(x4p, x5p)
    prod = up_mul(x4p, x5p)

    q2 = up_mul(diff, diff)
    q1 = up_mul([-2], up_add(up_mul(s, up_add(prod, Ap)), up_mul([2], Bp)))
    pa = up_sub(prod, Ap)
    q0 = up_sub(up_mul(pa, pa), up_mul([4], up_mul(Bp, s)))

    # Leading-to-constant ordering for Sylvester matrix
    return up_det_sylvester_4_2([p_by_u[4], p_by_u[3], p_by_u[2], p_by_u[1], p_by_u[0]], [q2, q1, q0])


# =============================================================================
# 3. Modular elliptic curve arithmetic & numeric S_3, S_4, S_5 resultants mod p
# =============================================================================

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


def inv_mod(a, p):
    a %= p
    if a == 0:
        raise ZeroDivisionError("Zero inverse mod p")
    return pow(a, p - 2, p)


def ec_on_curve(A, B, P, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + A * x + B)) % p == 0


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(A, P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * inv_mod(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * inv_mod(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(A, k, P, p):
    """Unreduced double-and-add scalar multiplication (NO k %= r reduction)."""
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(A, res, cur, p)
        cur = ec_add(A, cur, cur, p)
        k >>= 1
    return res


def s3_coeffs_mod(A, B, x1, x2, p):
    """Return (c2, c1, c0) mod p for S_3(x1, x2, u) = c2*u^2 + c1*u + c0."""
    diff = (x1 - x2) % p
    s = (x1 + x2) % p
    prod = (x1 * x2) % p
    c2 = (diff * diff) % p
    c1 = (-2 * (s * (prod + A) + 2 * B)) % p
    pa = (prod - A) % p
    c0 = (pa * pa - 4 * B * s) % p
    return c2, c1, c0


def s4_resultant_mod(A, B, x1, x2, x3, x4, p):
    """Direct numeric resultant Res_u(S_3(x1, x2, u), S_3(x3, x4, u)) mod p."""
    c2, c1, c0 = s3_coeffs_mod(A, B, x1, x2, p)
    d2, d1, d0 = s3_coeffs_mod(A, B, x3, x4, p)
    t1 = (c2 * d0 - c0 * d2) % p
    t2 = (c2 * d1 - c1 * d2) % p
    t3 = (c1 * d0 - c0 * d1) % p
    return (t1 * t1 - t2 * t3) % p


def det_mod(mat, p):
    """Exact Gaussian-elimination determinant of an n x n matrix over F_p."""
    n = len(mat)
    M = [[v % p for v in row] for row in mat]
    det = 1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = (-det) % p
        pv = M[col][col]
        det = (det * pv) % p
        inv_pv = inv_mod(pv, p)
        for r in range(col + 1, n):
            if M[r][col] != 0:
                fac = (M[r][col] * inv_pv) % p
                for c in range(col + 1, n):
                    M[r][c] = (M[r][c] - fac * M[col][c]) % p
    return det


def s5_resultant_mod(S4_poly, A, B, x1, x2, x3, x4, x5, p):
    """Numeric resultant Res_u(S_4(x1, x2, x3, u), S_3(x4, x5, u)) mod p via 6x6 Sylvester det."""
    # Extract coefficients of u^0..u^4 in S_4(x1, x2, x3, u) mod p
    p_u = [0, 0, 0, 0, 0]
    pows_A = [1] * 8
    pows_B = [1] * 8
    pows_1 = [1] * 8
    pows_2 = [1] * 8
    pows_3 = [1] * 8
    for k in range(1, 8):
        pows_A[k] = (pows_A[k - 1] * A) % p
        pows_B[k] = (pows_B[k - 1] * B) % p
        pows_1[k] = (pows_1[k - 1] * x1) % p
        pows_2[k] = (pows_2[k - 1] * x2) % p
        pows_3[k] = (pows_3[k - 1] * x3) % p
    for (eA, eB, e1, e2, e3, eu), c in S4_poly.items():
        term = (c % p) * pows_A[eA] % p
        term = term * pows_B[eB] % p
        term = term * pows_1[e1] % p
        term = term * pows_2[e2] % p
        term = term * pows_3[e3] % p
        p_u[eu] = (p_u[eu] + term) % p
    q2, q1, q0 = s3_coeffs_mod(A, B, x4, x5, p)
    p4, p3, p2, p1, p0 = p_u[4], p_u[3], p_u[2], p_u[1], p_u[0]
    M = [
        [p4, p3, p2, p1, p0, 0],
        [0,  p4, p3, p2, p1, p0],
        [q2, q1, q0, 0,  0,  0],
        [0,  q2, q1, q0, 0,  0],
        [0,  0,  q2, q1, q0, 0],
        [0,  0,  0,  q2, q1, q0],
    ]
    return det_mod(M, p)


def has_signed_zero_sum(scalars, r):
    """Return True iff exists signs eps_i in {+-1} with sum eps_i * scalars[i] == 0 (mod r)."""
    n = len(scalars)
    # Fix first sign = +1 by symmetry
    for mask in range(1 << (n - 1)):
        acc = scalars[0]
        for j in range(1, n):
            if (mask >> (j - 1)) & 1:
                acc -= scalars[j]
            else:
                acc += scalars[j]
        if acc % r == 0:
            return True
    return False


# =============================================================================
# 4. Certified prime-order curve suite (16, 18, 20, 22, 24 bits)
# =============================================================================

CURVES = [
    # (bits, p, A, B, G, r) — non-anomalous (r != p), prime order in Hasse interval
    (16, 32771,   1, 26, (2, 32765),   32831),
    (18, 131111,  1, 37, (6, 63244),   131171),
    (20, 524347,  1, 21, (2, 196787),  524149),
    (22, 2097211, 1, 18, (1, 759976),  2095283),
    (24, 8388619, 1, 12, (1, 1064086), 8392093),
]

SEED_VERIFY = 904900
SEED_FB = 904901
SEED_TARGETS = 904902


def certify_curve(bits, p, A, B, G, r):
    """Certify p prime, r prime, r != p, r in Hasse interval (so 2r > p+1+2*sqrt(p)),
    G on curve, unreduced [r]G == O, and [r-1]G == -G.
    """
    assert is_prime(p) and p.bit_length() == bits
    assert is_prime(r) and r != p
    assert (4 * A * A * A + 27 * B * B) % p != 0
    lo = p + 1 - 2 * math.isqrt(p) - 1
    hi = p + 1 + 2 * math.isqrt(p) + 1
    assert lo <= r <= hi and 2 * r > hi
    assert ec_on_curve(A, B, G, p)
    assert ec_mul(A, r, G, p) is None
    assert ec_mul(A, r - 1, G, p) == ec_neg(G, p)
    return True


def run_yield_experiment(A, B, G, p, r, B_F, n_targets, seed_fb, seed_targets,
                         verify_pairs_limit=100, bruteforce_targets=0):
    """Run S_4 decomposition relation-yield experiment on E(F_p) of prime order r:
    - Fix base point P = G (scalar 1).
    - Sample factor base F of B_F random points with distinct x-coordinates
      (choosing distinct scalars a_i in [2, (r-1)//2] so x([a_i]G) are all distinct and != x(P)).
    - Sample n_targets random target scalars t in [2, r-2] -> T = [t]G.
    - Count how often S_4(x(P), x(T), u, v) = 0 admits a distinct unordered factor-base root pair
      {u, v} subset X_F (u != v), and total root pairs across all targets.
    - Directly evaluate S_4(x(P), x(T), u, v) mod p on discovered pairs (up to verify_pairs_limit)
      and optionally brute-force all C(B_F, 2) pairs on the first bruteforce_targets targets.
    """
    rng_fb = random.Random(seed_fb)
    half_r = (r - 1) // 2
    assert B_F <= half_r - 2
    fb_scalars = sorted(rng_fb.sample(range(2, half_r + 1), B_F))
    fb_set = set(fb_scalars)

    # Precompute x-coordinates lazily only for verified pairs + brute-force targets
    x_cache = {1: G[0]}

    def get_x(k):
        k = k % r
        if k > half_r:
            k = r - k
        if k not in x_cache:
            x_cache[k] = ec_mul(A, k, G, p)[0]
        return x_cache[k]

    rng_t = random.Random(seed_targets)
    targets = [rng_t.randint(2, r - 2) for _ in range(n_targets)]

    targets_with_pair = 0
    total_pairs = 0
    s4_verified_zero = 0
    s4_verified_fail = 0
    bf_targets_checked = 0
    bf_exact_matches = 0

    for t_idx, t in enumerate(targets):
        # Unordered distinct pairs {a, b} subset fb_scalars with a < b such that
        # exists signs: 1 + s1*t + s2*a + s3*b == 0 (mod r)
        # Equivalently b == canonical(1 + s1*t + s2*a) in fb_set (where canonical(z) = min(z%r, (-z)%r)).
        rp = (1 + t) % r
        rm = (1 - t) % r
        found_pairs = set()
        for a in fb_scalars:
            for c_val in ((rp - a) % r, (rp + a) % r, (rm - a) % r, (rm + a) % r):
                b = c_val if c_val <= half_r else r - c_val
                if b != a and b in fb_set:
                    pair = (a, b) if a < b else (b, a)
                    found_pairs.add(pair)

        if found_pairs:
            targets_with_pair += 1
            total_pairs += len(found_pairs)
            if s4_verified_zero < verify_pairs_limit:
                xP = get_x(1)
                xT = get_x(t)
                for a, b in sorted(found_pairs):
                    if s4_verified_zero >= verify_pairs_limit:
                        break
                    val = s4_resultant_mod(A, B, xP, xT, get_x(a), get_x(b), p)
                    if val == 0:
                        s4_verified_zero += 1
                    else:
                        s4_verified_fail += 1

        # Optional full brute-force direct S_4 resultant scan over ALL C(B_F, 2) pairs
        if t_idx < bruteforce_targets:
            xP = get_x(1)
            xT = get_x(t)
            fb_xs = [get_x(a) for a in fb_scalars]
            bf_pairs = set()
            for i in range(B_F):
                xi = fb_xs[i]
                for j in range(i + 1, B_F):
                    if s4_resultant_mod(A, B, xP, xT, xi, fb_xs[j], p) == 0:
                        bf_pairs.add((fb_scalars[i], fb_scalars[j]))
            bf_targets_checked += 1
            if bf_pairs == found_pairs:
                bf_exact_matches += 1

    # Naive Poisson / independent-pairs heuristic:
    # Each unordered pair {F_i, F_j} (i < j) matches 8 signed values T = +-P +- F_i +- F_j mod r
    n_unordered = B_F * (B_F - 1) // 2
    heur_mean_pairs = 8.0 * n_unordered / float(r)
    heur_hit_prob = 1.0 - math.pow(1.0 - 8.0 / float(r), n_unordered)
    obs_hit_rate = targets_with_pair / float(n_targets)
    obs_mean_pairs = total_pairs / float(n_targets)

    return {
        "r": r,
        "B_F": B_F,
        "n_targets": n_targets,
        "targets_with_pair": targets_with_pair,
        "total_pairs": total_pairs,
        "obs_hit_rate": round(obs_hit_rate, 6),
        "heur_hit_prob": round(heur_hit_prob, 6),
        "obs_mean_pairs": round(obs_mean_pairs, 6),
        "heur_mean_pairs": round(heur_mean_pairs, 6),
        "mean_pairs_ratio": round(obs_mean_pairs / heur_mean_pairs, 6),
        "s4_verified_zero": s4_verified_zero,
        "s4_verified_fail": s4_verified_fail,
        "bf_targets_checked": bf_targets_checked,
        "bf_exact_matches": bf_exact_matches,
    }


def main():
    t_total = time.perf_counter()
    violations = 0

    # -------------------------------------------------------------------------
    # Part (a) & (b): Symbolic S_3, S_4, S_5 over Z and degree measurements
    # -------------------------------------------------------------------------
    t_sym0 = time.perf_counter()
    S3_poly = build_S3_poly()
    S4_poly = build_S4_poly()
    t_sym_s4 = time.perf_counter() - t_sym0

    # Check S_3 symmetry (6 permutations of x1,x2,x3) & per-variable degrees
    s3_sym_ok = True
    for perm3 in itertools.permutations((0, 1, 2)):
        if mp_permute_x(S3_poly, (perm3[0], perm3[1], perm3[2], 3)) != S3_poly:
            s3_sym_ok = False
    if not s3_sym_ok:
        violations += 1

    d3_vars = [max(m[2 + i] for m in S3_poly) for i in range(3)]
    s3_total_x_deg = max(m[2] + m[3] + m[4] for m in S3_poly)
    s3_terms = len(S3_poly)

    # Check S_4 symmetry (all 24 permutations of x1,x2,x3,x4) & per-variable degrees
    s4_sym_perms_pass = 0
    for perm4 in itertools.permutations((0, 1, 2, 3)):
        if mp_permute_x(S4_poly, perm4) == S4_poly:
            s4_sym_perms_pass += 1
    if s4_sym_perms_pass != 24:
        violations += 1

    d4_vars = [max(m[2 + i] for m in S4_poly) for i in range(4)]
    s4_total_x_deg = max(m[2] + m[3] + m[4] + m[5] for m in S4_poly)
    s4_terms = len(S4_poly)

    # Exact S_5 per-variable degree over Z[x_i] via 6x6 Sylvester resultant Res_u(S_4, S_3)
    t_s5_0 = time.perf_counter()
    fixed_s5 = (11, 17, 23, 29, 37)
    d5_vars = []
    for free_i in range(5):
        poly_xi = S5_univariate_in_var(S4_poly, 3, 7, free_i, fixed_s5)
        deg_i = len(poly_xi) - 1
        d5_vars.append(deg_i)
    t_sym_s5 = time.perf_counter() - t_s5_0

    if d3_vars != [2, 2, 2] or d4_vars != [4, 4, 4, 4] or d5_vars != [8, 8, 8, 8, 8]:
        violations += 1

    # Optional SymPy cross-check if installed (does not affect deterministic output)
    sympy_crosscheck = "unavailable"
    try:
        import sympy as sp
        A_s, B_s, x1_s, x2_s, x3_s, x4_s, u_s = sp.symbols("A B x1 x2 x3 x4 u")
        def sp_S3(a, b, c):
            return (a - b) ** 2 * c ** 2 - 2 * ((a + b) * (a * b + A_s) + 2 * B_s) * c + (a * b - A_s) ** 2 - 4 * B_s * (a + b)
        sp_S4 = sp.expand(sp.resultant(sp_S3(x1_s, x2_s, u_s), sp_S3(x3_s, x4_s, u_s), u_s))
        sp_poly = sp.Poly(sp_S4, A_s, B_s, x1_s, x2_s, x3_s, x4_s)
        sp_dict = {m: int(c) for m, c in sp_poly.terms()}
        assert sp_dict == S4_poly
        sympy_crosscheck = "exact_match"
    except ImportError:
        pass

    sys.stderr.write(
        f"[timing] symbolic S_4 build={t_sym_s4:.3f}s (terms={s4_terms}), "
        f"S_5 6x6 Sylvester (5 vars)={t_sym_s5:.3f}s, sympy={sympy_crosscheck}\n"
    )

    # -------------------------------------------------------------------------
    # Part (a) continued: Certify 5 curves (16-24-bit) & numeric S_4 + S_5 tests
    # -------------------------------------------------------------------------
    t_num0 = time.perf_counter()
    curves_certified = 0
    s4_sym_vs_res_checked = 0
    s4_sym_vs_res_match = 0
    s4_pos_zero_pass = 0
    s4_pos_zero_total = 0
    s4_signed_zero_pass = 0
    s4_signed_zero_total = 0
    s4_nonzero_reject_pass = 0
    s4_nonzero_reject_total = 0
    s5_zero_pass = 0
    s5_zero_total = 0
    s5_nonzero_pass = 0
    s5_nonzero_total = 0

    rng_v = random.Random(SEED_VERIFY)

    for bits, p, A, B, G, r in CURVES:
        if certify_curve(bits, p, A, B, G, r):
            curves_certified += 1

        # 200 positive sum=0 quadruples (P1+P2+P3+P4 = O)
        for _ in range(200):
            k1 = rng_v.randint(1, r - 1)
            k2 = rng_v.randint(1, r - 1)
            k3 = rng_v.randint(1, r - 1)
            k4 = (-(k1 + k2 + k3)) % r
            if k4 == 0:
                k4 = 1
                k3 = (k3 - 1) % r
                if k3 == 0:
                    k3 = 2
                    k2 = (k2 - 1) % r
            P1 = ec_mul(A, k1, G, p)
            P2 = ec_mul(A, k2, G, p)
            P3 = ec_mul(A, k3, G, p)
            P4 = ec_mul(A, k4, G, p)
            assert ec_add(A, ec_add(A, P1, P2, p), ec_add(A, P3, P4, p), p) is None
            v_res = s4_resultant_mod(A, B, P1[0], P2[0], P3[0], P4[0], p)
            v_sym = mp_eval_mod(S4_poly, A, B, P1[0], P2[0], P3[0], P4[0], p)
            s4_sym_vs_res_checked += 1
            if v_res == v_sym:
                s4_sym_vs_res_match += 1
            else:
                violations += 1
            s4_pos_zero_total += 1
            if v_res == 0 and v_sym == 0:
                s4_pos_zero_pass += 1
            else:
                violations += 1

        # 200 arbitrary-sign sum=0 quadruples (eps1*P1 + eps2*P2 + eps3*P3 + eps4*P4 = O)
        for _ in range(200):
            k1 = rng_v.randint(1, r - 1)
            k2 = rng_v.randint(1, r - 1)
            k3 = rng_v.randint(1, r - 1)
            s2 = rng_v.choice((-1, 1))
            s3 = rng_v.choice((-1, 1))
            s4 = rng_v.choice((-1, 1))
            k4 = (-s4 * (k1 + s2 * k2 + s3 * k3)) % r
            if k4 == 0:
                k4 = 1
                k1 = (-s2 * k2 - s3 * k3 - s4 * k4) % r
                if k1 == 0:
                    continue
            xs = [ec_mul(A, k, G, p)[0] for k in (k1, k2, k3, k4)]
            v_res = s4_resultant_mod(A, B, xs[0], xs[1], xs[2], xs[3], p)
            v_sym = mp_eval_mod(S4_poly, A, B, xs[0], xs[1], xs[2], xs[3], p)
            s4_sym_vs_res_checked += 1
            if v_res == v_sym:
                s4_sym_vs_res_match += 1
            else:
                violations += 1
            s4_signed_zero_total += 1
            if v_res == 0 and v_sym == 0:
                s4_signed_zero_pass += 1
            else:
                violations += 1

        # 200 non-zero-sum quadruples (none of the 8 sign combinations sums to O)
        count_nz = 0
        while count_nz < 200:
            ks = [rng_v.randint(1, r - 1) for _ in range(4)]
            if has_signed_zero_sum(ks, r):
                continue
            xs = [ec_mul(A, k, G, p)[0] for k in ks]
            v_res = s4_resultant_mod(A, B, xs[0], xs[1], xs[2], xs[3], p)
            v_sym = mp_eval_mod(S4_poly, A, B, xs[0], xs[1], xs[2], xs[3], p)
            s4_sym_vs_res_checked += 1
            if v_res == v_sym:
                s4_sym_vs_res_match += 1
            else:
                violations += 1
            s4_nonzero_reject_total += 1
            if v_res != 0 and v_sym != 0:
                s4_nonzero_reject_pass += 1
            else:
                violations += 1
            count_nz += 1

        # Numeric S_5 verification on 16-bit and 20-bit curves (50 zero-sum + 50 non-zero-sum each)
        if bits in (16, 20):
            cnt5 = 0
            while cnt5 < 50:
                ks = [rng_v.randint(1, r - 1) for _ in range(4)]
                k5 = (-sum(ks)) % r
                if k5 == 0 or has_signed_zero_sum(ks[:3], r):
                    continue
                xs = [ec_mul(A, k, G, p)[0] for k in ks + [k5]]
                val5 = s5_resultant_mod(S4_poly, A, B, xs[0], xs[1], xs[2], xs[3], xs[4], p)
                s5_zero_total += 1
                if val5 == 0:
                    s5_zero_pass += 1
                else:
                    violations += 1
                cnt5 += 1

            cnt5_nz = 0
            while cnt5_nz < 50:
                ks = [rng_v.randint(1, r - 1) for _ in range(5)]
                if has_signed_zero_sum(ks, r) or has_signed_zero_sum(ks[:3], r):
                    continue
                xs = [ec_mul(A, k, G, p)[0] for k in ks]
                val5 = s5_resultant_mod(S4_poly, A, B, xs[0], xs[1], xs[2], xs[3], xs[4], p)
                s5_nonzero_total += 1
                if val5 != 0:
                    s5_nonzero_pass += 1
                else:
                    violations += 1
                cnt5_nz += 1

    t_num = time.perf_counter() - t_num0
    sys.stderr.write(f"[timing] numeric S_4/S_5 curve verification={t_num:.3f}s\n")

    # -------------------------------------------------------------------------
    # Part (c) & (d): Relation-yield experiments across two scaling slices
    # -------------------------------------------------------------------------
    N_TARGETS = 1000

    # Dedicated 20-bit large factor base (B_F = 2000, "a few thousand random points")
    t0 = time.perf_counter()
    _, p20, A20, B20, G20, r20 = CURVES[2]
    res_20_bf2000 = run_yield_experiment(
        A20, B20, G20, p20, r20, B_F=2000, n_targets=N_TARGETS,
        seed_fb=SEED_FB + 2000, seed_targets=SEED_TARGETS + 2000,
        verify_pairs_limit=200, bruteforce_targets=0,
    )
    sys.stderr.write(f"[timing] 20-bit B_F=2000 (N={N_TARGETS}) elapsed={time.perf_counter()-t0:.3f}s\n")
    if res_20_bf2000["s4_verified_fail"] != 0:
        violations += 1

    # Slice 1: Fixed factor base B_F = 1000 across 4 growing bit sizes (18, 20, 22, 24 bits)
    fixed_slice = {}
    for bits, p, A, B, G, r in CURVES[1:]:
        t0 = time.perf_counter()
        out = run_yield_experiment(
            A, B, G, p, r, B_F=1000, n_targets=N_TARGETS,
            seed_fb=SEED_FB + 100 + bits, seed_targets=SEED_TARGETS + 100 + bits,
            verify_pairs_limit=150, bruteforce_targets=0,
        )
        fixed_slice[bits] = out
        sys.stderr.write(
            f"[timing] fixed-BF(1000) {bits}-bit (r={r}) elapsed={time.perf_counter()-t0:.3f}s "
            f"hit={out['obs_hit_rate']:.4f} (heur={out['heur_hit_prob']:.4f}) "
            f"mean_pairs={out['obs_mean_pairs']:.4f} (heur={out['heur_mean_pairs']:.4f})\n"
        )
        if out["s4_verified_fail"] != 0:
            violations += 1

    # Slice 2: Balanced sqrt-scaled factor base B_F = floor(0.5*sqrt(r)) across all 5 bit sizes (16..24 bits)
    # Plus full brute-force direct S_4 check on 20 targets at 16-bit (20 * C(90,2) = 80,100 S_4 evals)
    sqrt_slice = {}
    for bits, p, A, B, G, r in CURVES:
        t0 = time.perf_counter()
        bf_sz = math.isqrt(r) // 2
        bf_t = 20 if bits == 16 else 0
        out = run_yield_experiment(
            A, B, G, p, r, B_F=bf_sz, n_targets=N_TARGETS,
            seed_fb=SEED_FB + 200 + bits, seed_targets=SEED_TARGETS + 200 + bits,
            verify_pairs_limit=150, bruteforce_targets=bf_t,
        )
        sqrt_slice[bits] = out
        sys.stderr.write(
            f"[timing] sqrt-BF({bf_sz}) {bits}-bit (r={r}) elapsed={time.perf_counter()-t0:.3f}s "
            f"hit={out['obs_hit_rate']:.4f} (heur={out['heur_hit_prob']:.4f}) "
            f"mean_pairs={out['obs_mean_pairs']:.4f} (heur={out['heur_mean_pairs']:.4f})\n"
        )
        if out["s4_verified_fail"] != 0 or out["bf_exact_matches"] != out["bf_targets_checked"]:
            violations += 1

    total_s4_yield_pairs_verified = (
        res_20_bf2000["s4_verified_zero"]
        + sum(v["s4_verified_zero"] for v in fixed_slice.values())
        + sum(v["s4_verified_zero"] for v in sqrt_slice.values())
    )

    res = {
        "seed_verify": SEED_VERIFY,
        "seed_fb": SEED_FB,
        "seed_targets": SEED_TARGETS,
        "n_targets_per_slice": N_TARGETS,
        "curves_certified": curves_certified,
        "d_2": 1,
        "d_3": d3_vars[0],
        "d_4": d4_vars[0],
        "d_5": d5_vars[0],
        "d_matches_2_pow_m_minus_2": 1 if (d3_vars == [2, 2, 2] and d4_vars == [4, 4, 4, 4] and d5_vars == [8, 8, 8, 8, 8]) else 0,
        "s3_terms": s3_terms,
        "s3_total_x_deg": s3_total_x_deg,
        "s3_sym_ok": 1 if s3_sym_ok else 0,
        "s4_terms": s4_terms,
        "s4_total_x_deg": s4_total_x_deg,
        "s4_sym_perms_pass": s4_sym_perms_pass,
        "s4_sym_vs_res_checked": s4_sym_vs_res_checked,
        "s4_sym_vs_res_match": s4_sym_vs_res_match,
        "s4_pos_zero_total": s4_pos_zero_total,
        "s4_pos_zero_pass": s4_pos_zero_pass,
        "s4_signed_zero_total": s4_signed_zero_total,
        "s4_signed_zero_pass": s4_signed_zero_pass,
        "s4_nonzero_reject_total": s4_nonzero_reject_total,
        "s4_nonzero_reject_pass": s4_nonzero_reject_pass,
        "s5_zero_total": s5_zero_total,
        "s5_zero_pass": s5_zero_pass,
        "s5_nonzero_total": s5_nonzero_total,
        "s5_nonzero_pass": s5_nonzero_pass,
        # Dedicated 20-bit B_F = 2000
        "b20_bf2000_r": res_20_bf2000["r"],
        "b20_bf2000_obs_hit_rate": res_20_bf2000["obs_hit_rate"],
        "b20_bf2000_heur_hit_prob": res_20_bf2000["heur_hit_prob"],
        "b20_bf2000_obs_mean_pairs": res_20_bf2000["obs_mean_pairs"],
        "b20_bf2000_heur_mean_pairs": res_20_bf2000["heur_mean_pairs"],
        "b20_bf2000_ratio": res_20_bf2000["mean_pairs_ratio"],
        # Fixed factor-base scaling slice (B_F = 1000 across 18, 20, 22, 24 bits)
        "fix18_obs_hit_rate": fixed_slice[18]["obs_hit_rate"],
        "fix18_heur_hit_prob": fixed_slice[18]["heur_hit_prob"],
        "fix18_obs_mean_pairs": fixed_slice[18]["obs_mean_pairs"],
        "fix18_heur_mean_pairs": fixed_slice[18]["heur_mean_pairs"],
        "fix20_obs_hit_rate": fixed_slice[20]["obs_hit_rate"],
        "fix20_heur_hit_prob": fixed_slice[20]["heur_hit_prob"],
        "fix20_obs_mean_pairs": fixed_slice[20]["obs_mean_pairs"],
        "fix20_heur_mean_pairs": fixed_slice[20]["heur_mean_pairs"],
        "fix22_obs_hit_rate": fixed_slice[22]["obs_hit_rate"],
        "fix22_heur_hit_prob": fixed_slice[22]["heur_hit_prob"],
        "fix22_obs_mean_pairs": fixed_slice[22]["obs_mean_pairs"],
        "fix22_heur_mean_pairs": fixed_slice[22]["heur_mean_pairs"],
        "fix24_obs_hit_rate": fixed_slice[24]["obs_hit_rate"],
        "fix24_heur_hit_prob": fixed_slice[24]["heur_hit_prob"],
        "fix24_obs_mean_pairs": fixed_slice[24]["obs_mean_pairs"],
        "fix24_heur_mean_pairs": fixed_slice[24]["heur_mean_pairs"],
        # Balanced sqrt-scaled factor-base slice (B_F = floor(0.5*sqrt(r)) across 16..24 bits)
        "sq16_bf": sqrt_slice[16]["B_F"],
        "sq16_obs_hit_rate": sqrt_slice[16]["obs_hit_rate"],
        "sq16_heur_hit_prob": sqrt_slice[16]["heur_hit_prob"],
        "sq16_obs_mean_pairs": sqrt_slice[16]["obs_mean_pairs"],
        "sq16_bf_exact_matches": sqrt_slice[16]["bf_exact_matches"],
        "sq18_bf": sqrt_slice[18]["B_F"],
        "sq18_obs_hit_rate": sqrt_slice[18]["obs_hit_rate"],
        "sq18_heur_hit_prob": sqrt_slice[18]["heur_hit_prob"],
        "sq18_obs_mean_pairs": sqrt_slice[18]["obs_mean_pairs"],
        "sq20_bf": sqrt_slice[20]["B_F"],
        "sq20_obs_hit_rate": sqrt_slice[20]["obs_hit_rate"],
        "sq20_heur_hit_prob": sqrt_slice[20]["heur_hit_prob"],
        "sq20_obs_mean_pairs": sqrt_slice[20]["obs_mean_pairs"],
        "sq22_bf": sqrt_slice[22]["B_F"],
        "sq22_obs_hit_rate": sqrt_slice[22]["obs_hit_rate"],
        "sq22_heur_hit_prob": sqrt_slice[22]["heur_hit_prob"],
        "sq22_obs_mean_pairs": sqrt_slice[22]["obs_mean_pairs"],
        "sq24_bf": sqrt_slice[24]["B_F"],
        "sq24_obs_hit_rate": sqrt_slice[24]["obs_hit_rate"],
        "sq24_heur_hit_prob": sqrt_slice[24]["heur_hit_prob"],
        "sq24_obs_mean_pairs": sqrt_slice[24]["obs_mean_pairs"],
        "total_s4_yield_pairs_verified": total_s4_yield_pairs_verified,
        "violations": violations,
    }

    assert violations == 0, f"Found {violations} violations"
    elapsed = time.perf_counter() - t_total
    sys.stderr.write(f"[timing] verify_t9049.py total_elapsed={elapsed:.3f}s\n")
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
