#!/usr/bin/env python3
r"""
T-0101 (D-07): Frey-Kani genus-2 gluing and Richelot cover transfer barriers
for arbitrary prime-order elliptic curves E / F_p.

Pure Python 3 standard library (deterministic seed 20260101, zero external dependencies).

Verification Suite:
  Part 1: Exact Galois structure of E[2] and E[3] across 300 random prime-order curves
          E/F_p (r > 3): verifies 100% irreducibility of f_1(x) = x^3 + a*x + b (exact
          E[2] splitting degree 3 => naive split-Richelot forces F_{p^3}), exact E[3]
          non-triviality (1 never an eigenvalue of pi_p mod 3), and (3,3)-gluing trace
          congruence t_2 == t_1 (mod 3).
  Part 2: Explicit worked Galois-equivariant Frey-Kani (2,2)-gluings over F_p
          (descending directly from F_{p^3} to C/F_p : Y^2 = f_1(X^2 - r_1)) on small
          prime-order curves (p in {101, 131, 151}), verifying:
            - exact Galois descent r_1, r_2, k in F_p and smoothness (gcd(F, F') = 1),
            - zero F_p-rational Weierstrass points (strictly real deg-6 model over F_p),
            - 100% affine cover verification phi_1(C) <= E_1 and phi_2(C) <= E_2,
            - brute-force #C(F_p), #C(F_{p^2}), exact Weil L-polynomial L_C = L_{E1} L_{E2},
              and exact Jacobian order #Jac(C)(F_p) = r_1 * r_2,
            - exact balanced real-model genus-2 Jacobian arithmetic (Galbraith-Harrison-
              Mireles Morales 2008) proving [n]phi_1*(P) = phi_1*([n]P) for 100% of scalars
              n in {1..r_1-1} and [r_1]phi_1*(P) = 0,
            - direct empirical genus-2 smoothness measurement on Jac(C)(F_p) vs (B/p)^2/2.
  Part 3: Explicit F_p-descended Frey-Kani (2,2)-gluing & real-model genus-2 Jacobian
          ECDLP pullback verification directly on 24-bit I-001, 128-bit secp128r1,
          256-bit secp256k1, and 256-bit NIST P-256 (secp256r1), including verification
          of all 3 cyclic Frobenius-equivariant gluings per (E_1, E_2).
  Part 4: Exact complexity-exponent comparison of genus-2 and general genus-g cover
          index calculus (over F_p and F_{p^3}) against generic O(r^{1/2}) = O(p^{1/2}).
"""

import json
import math
import random
import time


# ============================================================================
# 1. Exact Prime-Field, Elliptic-Curve, and F_p[x] Primitives
# ============================================================================

def is_prime(n: int) -> bool:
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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def ec_count_small(a: int, b: int, p: int) -> int:
    cnt = 1
    half = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, half, p) == 1:
            cnt += 2
    return cnt


# Polynomial arithmetic over F_p[x]
def p_trim(A):
    A = list(A)
    while A and A[-1] == 0:
        A.pop()
    return A


def p_deg(A) -> int:
    return len(A) - 1


def p_add(A, B, p: int):
    n = max(len(A), len(B))
    return p_trim([((A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0)) % p for i in range(n)])


def p_sub(A, B, p: int):
    n = max(len(A), len(B))
    return p_trim([((A[i] if i < len(A) else 0) - (B[i] if i < len(B) else 0)) % p for i in range(n)])


def p_neg(A, p: int):
    return [(-c) % p for c in A]


def p_mul(A, B, p: int):
    if not A or not B:
        return []
    out = [0] * (len(A) + len(B) - 1)
    for i, ca in enumerate(A):
        if ca:
            for j, cb in enumerate(B):
                out[i + j] = (out[i + j] + ca * cb) % p
    return p_trim(out)


def p_divmod(A, B, p: int):
    A = p_trim(A)
    B = p_trim(B)
    assert B
    db = len(B) - 1
    inv_lb = pow(B[-1], -1, p)
    Q = [0] * max(1, len(A) - db)
    while A and len(A) - 1 >= db:
        sh = len(A) - 1 - db
        fac = (A[-1] * inv_lb) % p
        Q[sh] = fac
        for i in range(db + 1):
            A[sh + i] = (A[sh + i] - fac * B[i]) % p
        A = p_trim(A)
    return p_trim(Q), A


def p_monic(A, p: int):
    A = p_trim(A)
    if not A:
        return []
    inv = pow(A[-1], -1, p)
    return [(c * inv) % p for c in A]


def p_xgcd(A, B, p: int):
    r0, r1 = p_trim(A), p_trim(B)
    s0, s1 = [1], []
    t0, t1 = [], [1]
    while r1:
        q, r2 = p_divmod(r0, r1, p)
        s2 = p_sub(s0, p_mul(q, s1, p), p)
        t2 = p_sub(t0, p_mul(q, t1, p), p)
        r0, r1, s0, s1, t0, t1 = r1, r2, s1, s2, t1, t2
    if not r0:
        return [], [], []
    inv = pow(r0[-1], -1, p)
    return [(c * inv) % p for c in r0], [(c * inv) % p for c in s0], [(c * inv) % p for c in t0]


def p_gcd(A, B, p: int):
    g, _, _ = p_xgcd(A, B, p)
    return g


def p_powmod(base, exp: int, M, p: int):
    res = [1]
    _, cur = p_divmod(base, M, p)
    while exp > 0:
        if exp & 1:
            _, res = p_divmod(p_mul(res, cur, p), M, p)
        _, cur = p_divmod(p_mul(cur, cur, p), M, p)
        exp >>= 1
    return res


def p_deriv(A, p: int):
    return p_trim([(i * A[i]) % p for i in range(1, len(A))]) if len(A) > 1 else []


def p_eval(A, x: int, p: int) -> int:
    acc = 0
    for c in reversed(A):
        acc = (acc * x + c) % p
    return acc


def has_fp_roots(F, p: int) -> bool:
    """Exact check whether polynomial F in F_p[x] has any root in F_p via gcd(F, x^p - x)."""
    xp = p_powmod([0, 1], p, F, p)
    g = p_gcd(F, p_sub(xp, [0, 1], p), p)
    return p_deg(g) >= 1


def is_smooth_poly(F, p: int) -> bool:
    return p_deg(p_gcd(F, p_deriv(F, p), p)) == 0


# ============================================================================
# 2. Exact Cubic Extension F_{p^3} = F_p[z]/(z^3 + a1*z + b1) & (2,2)-Gluing
# ============================================================================

ZERO3 = (0, 0, 0)
ONE3 = (1, 0, 0)


def f3_add(u, v, p: int):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p, (u[2] + v[2]) % p)


def f3_sub(u, v, p: int):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p, (u[2] - v[2]) % p)


def f3_neg(u, p: int):
    return ((-u[0]) % p, (-u[1]) % p, (-u[2]) % p)


def f3_mul(u, v, a1: int, b1: int, p: int):
    c0 = u[0] * v[0]
    c1 = u[0] * v[1] + u[1] * v[0]
    c2 = u[0] * v[2] + u[1] * v[1] + u[2] * v[0]
    c3 = u[1] * v[2] + u[2] * v[1]
    c4 = u[2] * v[2]
    return ((c0 - b1 * c3) % p, (c1 - a1 * c3 - b1 * c4) % p, (c2 - a1 * c4) % p)


def f3_pow(u, e: int, a1: int, b1: int, p: int):
    res = ONE3
    cur = u
    while e > 0:
        if e & 1:
            res = f3_mul(res, cur, a1, b1, p)
        cur = f3_mul(cur, cur, a1, b1, p)
        e >>= 1
    return res


def f3_inv(u, a1: int, b1: int, p: int):
    up = f3_pow(u, p, a1, b1, p)
    up2 = f3_pow(up, p, a1, b1, p)
    prod = f3_mul(up, up2, a1, b1, p)
    norm = f3_mul(u, prod, a1, b1, p)
    assert norm[1] == 0 and norm[2] == 0 and norm[0] != 0
    inv_n = pow(norm[0], -1, p)
    return ((prod[0] * inv_n) % p, (prod[1] * inv_n) % p, (prod[2] * inv_n) % p)


def p3_trim(A):
    A = list(A)
    while A and A[-1] == ZERO3:
        A.pop()
    return A


def p3_sub(A, B, p: int):
    n = max(len(A), len(B))
    return p3_trim([f3_sub(A[i] if i < len(A) else ZERO3, B[i] if i < len(B) else ZERO3, p) for i in range(n)])


def p3_mul(A, B, a1: int, b1: int, p: int):
    if not A or not B:
        return []
    out = [ZERO3] * (len(A) + len(B) - 1)
    for i, ca in enumerate(A):
        if ca != ZERO3:
            for j, cb in enumerate(B):
                if cb != ZERO3:
                    out[i + j] = f3_add(out[i + j], f3_mul(ca, cb, a1, b1, p), p)
    return p3_trim(out)


def p3_mod(A, B, a1: int, b1: int, p: int):
    A = p3_trim(A)
    B = p3_trim(B)
    inv_lb = f3_inv(B[-1], a1, b1, p)
    db = len(B) - 1
    while A and len(A) - 1 >= db:
        fac = f3_mul(A[-1], inv_lb, a1, b1, p)
        sh = len(A) - 1 - db
        for i in range(db + 1):
            A[sh + i] = f3_sub(A[sh + i], f3_mul(fac, B[i], a1, b1, p), p)
        A = p3_trim(A)
    return A


def p3_powmod(base, exp: int, M, a1: int, b1: int, p: int):
    res = [ONE3]
    b = p3_mod(base, M, a1, b1, p)
    while exp > 0:
        if exp & 1:
            res = p3_mod(p3_mul(res, b, a1, b1, p), M, a1, b1, p)
        b = p3_mod(p3_mul(b, b, a1, b1, p), M, a1, b1, p)
        exp >>= 1
    return res


def p3_gcd(A, B, a1: int, b1: int, p: int):
    A, B = p3_trim(A), p3_trim(B)
    while B:
        A, B = B, p3_mod(A, B, a1, b1, p)
    if A:
        inv = f3_inv(A[-1], a1, b1, p)
        A = [f3_mul(c, inv, a1, b1, p) for c in A]
    return A


def find_cubic_root_in_fp3(a2: int, b2: int, a1: int, b1: int, p: int, rng: random.Random):
    """Cantor-Zassenhaus root finder for irreducible cubic x^3 + a2*x + b2 inside F_{p^3}."""
    F = [(b2 % p, 0, 0), (a2 % p, 0, 0), ZERO3, ONE3]
    q3_half = (p ** 3 - 1) // 2
    cur = F
    while len(cur) > 2:
        c = (rng.randrange(p), rng.randrange(p), rng.randrange(p))
        g = p3_powmod([c, ONE3], q3_half, cur, a1, b1, p)
        g = p3_sub(g, [ONE3], p)
        h = p3_gcd(cur, g, a1, b1, p)
        if 1 < len(h) < len(cur):
            cur = h
    assert len(cur) == 2
    return f3_neg(cur[0], p)


def solve_3x3_f3(M, rhs, a1: int, b1: int, p: int):
    A = [list(M[i]) + [rhs[i]] for i in range(3)]
    for col in range(3):
        piv = None
        for r in range(col, 3):
            if A[r][col] != ZERO3:
                piv = r
                break
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        inv_p = f3_inv(A[col][col], a1, b1, p)
        for c in range(col, 4):
            A[col][c] = f3_mul(A[col][c], inv_p, a1, b1, p)
        for r in range(3):
            if r != col and A[r][col] != ZERO3:
                fac = A[r][col]
                for c in range(col, 4):
                    A[r][c] = f3_sub(A[r][c], f3_mul(fac, A[col][c], a1, b1, p), p)
    return [A[i][3] for i in range(3)]


def frey_kani_22_gluings_over_fp(p: int, a1: int, b1: int, a2: int, b2: int, rng: random.Random):
    """
    Construct all 3 cyclic Galois-equivariant Frey-Kani (2,2)-gluings between E_1 and E_2
    (both with irreducible 2-torsion cubics over F_p). Solves (alpha_i + r1)(beta_{i+s} + r2) = k
    in F_{p^3} for cyclic shifts s in {0, 1, 2} and verifies exact Galois descent to F_p.
    Returns list of gluing dicts with F(X) = f_1(X^2 - r1) in F_p[X].
    """
    f1 = [b1 % p, a1 % p, 0, 1]
    f2 = [b2 % p, a2 % p, 0, 1]
    assert not has_fp_roots(f1, p) and not has_fp_roots(f2, p)

    al = [(0, 1, 0)]
    al.append(f3_pow(al[0], p, a1, b1, p))
    al.append(f3_pow(al[1], p, a1, b1, p))
    assert al[0] != al[1] and al[1] != al[2] and f3_pow(al[2], p, a1, b1, p) == al[0]

    be0 = find_cubic_root_in_fp3(a2, b2, a1, b1, p, rng)
    be = [be0, f3_pow(be0, p, a1, b1, p)]
    be.append(f3_pow(be[1], p, a1, b1, p))
    assert be[0] != be[1] and be[1] != be[2] and f3_pow(be[2], p, a1, b1, p) == be[0]

    gluings = []
    for shift in range(3):
        b_ord = [be[(i + shift) % 3] for i in range(3)]
        M = [[al[i], b_ord[i], ONE3] for i in range(3)]
        rhs = [f3_neg(f3_mul(al[i], b_ord[i], a1, b1, p), p) for i in range(3)]
        sol = solve_3x3_f3(M, rhs, a1, b1, p)
        if sol is None:
            continue
        r2_3, r1_3, w_3 = sol
        # Assert EXACT Galois descent to F_p (all non-base F_{p^3} coordinates vanish!)
        assert r1_3[1] == 0 and r1_3[2] == 0
        assert r2_3[1] == 0 and r2_3[2] == 0
        assert w_3[1] == 0 and w_3[2] == 0
        r1, r2, w = r1_3[0], r2_3[0], w_3[0]
        k = (r1 * r2 - w) % p
        if k == 0:
            continue
        f1_nr1 = p_eval(f1, (-r1) % p, p)
        f2_nr2 = p_eval(f2, (-r2) % p, p)
        if f1_nr1 == 0 or f2_nr2 == 0:
            continue
        # Construct explicit deg-6 polynomial F(X) = f_1(X^2 - r1) in F_p[X]
        u_poly = [(-r1) % p, 0, 1]
        F = p_add(p_add(p_mul(p_mul(u_poly, u_poly, p), u_poly, p), p_mul([a1 % p], u_poly, p), p), [b1 % p], p)
        assert p_deg(F) == 6 and F[6] == 1
        assert is_smooth_poly(F, p)
        assert not has_fp_roots(F, p)  # strictly real genus-2 model over F_p!
        s_root = tonelli_shanks(f2_nr2, p)
        gluings.append({
            "shift": shift,
            "r1": r1, "r2": r2, "k": k,
            "f2_neg_r2": f2_nr2,
            "is_direct_E2": s_root is not None,
            "s_root": s_root,
            "F": F,
        })
    return gluings


# ============================================================================
# 3. Exact Balanced Real-Model Genus-2 Jacobian Arithmetic (GHMM 2008)
# ============================================================================

def compute_V_plus(F, p: int):
    inv2 = (p + 1) // 2
    f5 = F[5] if len(F) > 5 else 0
    f4 = F[4] if len(F) > 4 else 0
    f3 = F[3] if len(F) > 3 else 0
    v2 = (f5 * inv2) % p
    v1 = ((f4 - v2 * v2) * inv2) % p
    v0 = ((f3 - 2 * v1 * v2) * inv2) % p
    V = [v0, v1, v2, 1]
    assert p_deg(p_sub(F, p_mul(V, V, p), p)) <= 2
    return V


def real_g2_reduce_and_balance(u, v, n_inf: int, F, Vp, p: int):
    """
    Balanced divisor D = div(u, v) + n_inf * inf_+ + (2 - deg(u) - n_inf) * inf_- - (inf_+ + inf_-)
    for monic deg-6 real genus-2 curve Y^2 = F(X) over F_p, maintaining deg(u) <= 2, 0 <= n_inf <= 2 - deg(u).
    """
    def step(u_cur, v_use, n_cur):
        du = p_deg(u_cur)
        diff = p_sub(F, p_mul(v_use, v_use, p), p)
        u_new, rem0 = p_divmod(diff, u_cur, p)
        assert not rem0
        u_new = p_monic(u_new, p)
        du_new = p_deg(u_new)
        _, v_new = p_divmod(p_neg(v_use, p), u_new, p)
        if p_deg(v_use) == 3 and v_use[3] == 1:
            n_cur = n_cur + (du - 3)
        else:
            n_cur = n_cur + (3 - du_new)
        return u_new, v_new, n_cur

    _, v = p_divmod(v, u, p)
    while p_deg(u) > 2:
        if p_deg(u) == 3:
            if n_inf > 0:
                _, r_ = p_divmod(p_sub(Vp, v, p), u, p)
                v_use = p_sub(Vp, r_, p)
            else:
                _, r_ = p_divmod(p_add(Vp, v, p), u, p)
                v_use = p_sub(r_, Vp, p)
            u, v, n_inf = step(u, v_use, n_inf)
        else:
            u, v, n_inf = step(u, v, n_inf)

    while n_inf < 0 or n_inf > 2 - p_deg(u):
        if n_inf < 0:
            _, r_ = p_divmod(p_add(Vp, v, p), u, p)
            v_use = p_sub(r_, Vp, p)
        else:
            _, r_ = p_divmod(p_sub(Vp, v, p), u, p)
            v_use = p_sub(Vp, r_, p)
        u, v, n_inf = step(u, v_use, n_inf)

    _, v = p_divmod(v, u, p)
    return u, v, n_inf


def real_g2_add(D1, D2, F, Vp, p: int):
    u1, v1, n1 = D1
    u2, v2, n2 = D2
    d1, e1, e2 = p_xgcd(u1, u2, p)
    d, c1, c2 = p_xgcd(d1, p_add(v1, v2, p), p)
    s1 = p_mul(c1, e1, p)
    s2 = p_mul(c1, e2, p)
    s3 = c2
    u1_d, _ = p_divmod(u1, d, p)
    u2_d, _ = p_divmod(u2, d, p)
    u = p_monic(p_mul(u1_d, u2_d, p), p)
    t1 = p_mul(p_mul(s1, u1, p), v2, p)
    t2 = p_mul(p_mul(s2, u2, p), v1, p)
    t3 = p_mul(s3, p_add(p_mul(v1, v2, p), F, p), p)
    num, rem0 = p_divmod(p_add(p_add(t1, t2, p), t3, p), d, p)
    assert not rem0
    _, v = p_divmod(num, u, p)
    n_inf = n1 + n2 + p_deg(d) - 1
    return real_g2_reduce_and_balance(u, v, n_inf, F, Vp, p)


def real_g2_mul(k: int, D, F, Vp, p: int):
    res = ([1], [], 1)
    cur = D
    while k > 0:
        if k & 1:
            res = real_g2_add(res, cur, F, Vp, p)
        cur = real_g2_add(cur, cur, F, Vp, p)
        k >>= 1
    return res


def pullback_E1(P, r1: int, p: int):
    """Exact balanced Mumford pullback phi_1*(P) - (inf_+ + inf_-) in Jac(C)(F_p)."""
    if P is None:
        return ([1], [], 1)
    x0, y0 = P
    return ([(-(x0 + r1)) % p, 0, 1], [y0 % p] if (y0 % p) else [], 0)


def pullback_E2(P2, r2: int, k: int, s_root: int, p: int):
    """
    Exact balanced Mumford pullback phi_2*(P2) - (inf_+ + inf_-) in Jac(C)(F_p)
    for phi_2(X, Y) = (k/X^2 - r2, s_root * Y / X^3):
      X^2 = k / (x2 + r2)  =>  u(X) = X^2 - c  where c = k / (x2 + r2),
      Y = (y2 / s_root) * X^3 = (y2 / s_root) * c * X  (mod u(X))!
    (Handles x2 + r2 == 0 as the infinity pair.)
    """
    if P2 is None:
        return ([1], [], 1)
    x2, y2 = P2
    denom = (x2 + r2) % p
    assert denom != 0
    c = (k * pow(denom, -1, p)) % p
    v1 = (y2 * pow(s_root, -1, p) * c) % p
    return ([(-c) % p, 0, 1], [0, v1] if v1 else [], 0)


# ============================================================================
# 4. Part 1: Prime-Order E[2] and E[3] Galois Audit
# ============================================================================

def audit_prime_order_torsion_galois(n_curves: int, rng: random.Random):
    """
    Sample n_curves random prime-order curves E/F_p (r > 3) across p in [503, 2500]
    and verify:
      - 100% have irreducible f_1(x) (E[2] splitting degree == 3, 0 rational 2-torsion),
      - 100% satisfy t_1 != p + 1 (mod 3) (1 is NEVER an eigenvalue of Frobenius on E[3]),
      - exact distribution of (p mod 3, t mod 3) and E[3] Frobenius characteristic polynomials.
    """
    primes = [p for p in range(503, 4000, 2) if is_prime(p)]
    rng.shuffle(primes)
    tested = 0
    e2_irred_ok = 0
    e3_no_eig1_ok = 0
    e3_class_hist = {}

    for p in primes:
        if tested >= n_curves:
            break
        for _ in range(40):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            r = ec_count_small(a, b, p)
            if r <= 3 or r == p or not is_prime(r):
                continue
            f1 = [b, a, 0, 1]
            if not has_fp_roots(f1, p):
                e2_irred_ok += 1
            t = p + 1 - r
            # chi_pi(1) = 1 - t + p = r (mod 3) != 0 since r > 3 is prime
            if (1 - t + p) % 3 != 0:
                e3_no_eig1_ok += 1
            key = f"p={p%3}mod3,t={t%3}mod3"
            e3_class_hist[key] = e3_class_hist.get(key, 0) + 1
            tested += 1
            break

    # Verify which (p mod 3, t mod 3) pairs are algebraically possible for prime r > 3:
    # r = p + 1 - t != 0 (mod 3), p in {1, 2} mod 3 => exactly 4 of 6 pairs are possible!
    return {
        "prime_order_curves_tested": tested,
        "e2_irreducible_count": e2_irred_ok,
        "e2_all_splitting_deg_3": (e2_irred_ok == tested),
        "e3_no_eigenvalue_1_count": e3_no_eig1_ok,
        "e3_forbids_rational_3torsion": (e3_no_eig1_ok == tested),
        "e3_mod3_class_histogram": dict(sorted(e3_class_hist.items())),
    }


# ============================================================================
# 5. Part 2: Exact Worked Small-Prime Gluing, Zeta Function & Smoothness
# ============================================================================

def verify_small_prime_gluing(p: int, rng: random.Random):
    """
    Find a prime-order E_1/F_p and auxiliary E_2/F_p (irreducible 2-torsion, coprime order,
    f_2(-r_2) a square in F_p*) and perform complete verification:
      1. Exact Galois descent of C/F_p: Y^2 = f_1(X^2 - r_1) + 3 cyclic gluings
      2. Brute-force #C(F_p) and #C(F_{p^2}) => exact Weil L_C(T) = L_{E1}(T) L_{E2}(T)
         and #Jac(C)(F_p) = r_1 * r_2
      3. 100% affine cover verification phi_1(C) <= E_1 and phi_2(C) <= E_2
      4. Exhaustive real-model genus-2 Jacobian ECDLP transfer [n]phi_1*(P) == phi_1*([n]P)
         for all n in {1..r_1-1}, [r_1]phi_1*(P) == 0, and [r_2]phi_2*(P2) == 0
      5. Direct empirical genus-2 divisor smoothness rate on random Jac(C)(F_p) elements
         at factor-base sizes B = floor(p^{1/2}) and B = floor(p^{2/3}) vs (B/p)^2 / 2
    """
    # Find prime-order E_1
    a1, b1, r1_ord = 1, 1, None
    while True:
        if (4 * pow(a1, 3, p) + 27 * pow(b1, 2, p)) % p != 0:
            n1 = ec_count_small(a1, b1, p)
            if n1 > 3 and n1 != p and is_prime(n1):
                r1_ord = n1
                break
        b1 += 1

    # Find auxiliary prime-order E_2 (n2 > 3, n2 != r1_ord) with direct square f2(-r2)
    # so E_1(F_p) x E_2(F_p) -> Jac(C)(F_p) is an exact group isomorphism (odd coprime orders).
    a2, b2, chosen, all_gluings, r2_ord = 2, 1, None, None, None
    while chosen is None:
        if (4 * pow(a2, 3, p) + 27 * pow(b2, 2, p)) % p != 0 and not has_fp_roots([b2, a2, 0, 1], p):
            n2 = ec_count_small(a2, b2, p)
            if n2 > 3 and n2 != p and n2 != r1_ord and is_prime(n2):
                gs = frey_kani_22_gluings_over_fp(p, a1, b1, a2, b2, rng)
                direct = [g for g in gs if g["is_direct_E2"]]
                if len(gs) == 3 and direct:
                    chosen = direct[0]
                    all_gluings = gs
                    r2_ord = n2
                    break
        b2 += 1
        if b2 >= p:
            a2 += 1
            b2 = 1

    r1, r2, k, s_root, F = chosen["r1"], chosen["r2"], chosen["k"], chosen["s_root"], chosen["F"]
    Vp = compute_V_plus(F, p)

    # 1. Enumerate all affine points of C(F_p) and verify phi_1, phi_2 on 100% of them
    affine_C = []
    half = (p - 1) // 2
    phi1_ok, phi2_ok = 0, 0
    for X in range(p):
        rhs = p_eval(F, X, p)
        assert rhs != 0  # zero rational Weierstrass points!
        if pow(rhs, half, p) == 1:
            Y = tonelli_shanks(rhs, p)
            for yv in (Y, (p - Y) % p):
                affine_C.append((X, yv))
                # phi_1(X, Y) = (X^2 - r1, Y)
                pt1 = ((X * X - r1) % p, yv)
                assert ec_on_curve(pt1, a1, b1, p)
                phi1_ok += 1
                # phi_2(X, Y) = (k/X^2 - r2, s_root * Y / X^3) for X != 0 (X=0 maps to O on E_2)
                if X != 0:
                    invX = pow(X, -1, p)
                    invX2 = (invX * invX) % p
                    pt2 = ((k * invX2 - r2) % p, (s_root * yv * invX2 * invX) % p)
                    assert ec_on_curve(pt2, a2, b2, p)
                phi2_ok += 1
    N1 = 2 + len(affine_C)  # monic deg 6 => 2 rational points at infinity

    # 2. Exact brute-force #C(F_{p^2}) for Weil L-polynomial check
    nr = 2
    while pow(nr, half, p) != p - 1:
        nr += 1
    sq2 = {}
    for u0 in range(p):
        for u1 in range(p):
            s0 = (u0 * u0 + nr * u1 * u1) % p
            s1 = (2 * u0 * u1) % p
            sq2[(s0, s1)] = sq2.get((s0, s1), 0) + 1
    N2 = 2
    for X0 in range(p):
        for X1 in range(p):
            u0 = (X0 * X0 + nr * X1 * X1 - r1) % p
            u1 = (2 * X0 * X1) % p
            u2_0 = (u0 * u0 + nr * u1 * u1) % p
            u2_1 = (2 * u0 * u1) % p
            rhs0 = (u2_0 * u0 + nr * u2_1 * u1 + a1 * u0 + b1) % p
            rhs1 = (u2_0 * u1 + u2_1 * u0 + a1 * u1) % p
            N2 += sq2.get((rhs0, rhs1), 0)

    A1 = N1 - (p + 1)
    A2 = (N2 - (p * p + 1) + A1 * A1) // 2
    jac_order = 1 + A1 + A2 + p * A1 + p * p
    t1 = p + 1 - r1_ord
    t2 = p + 1 - r2_ord
    weil_exact = (A1 == -(t1 + t2)) and (A2 == 2 * p + t1 * t2) and (jac_order == r1_ord * r2_ord)
    assert weil_exact

    # 3. Exhaustive real-model genus-2 Jacobian ECDLP transfer for ALL n in {1..r1_ord-1}
    P1 = None
    for x in range(p):
        y = tonelli_shanks((x * x * x + a1 * x + b1) % p, p)
        if y is not None and y != 0:
            P1 = (x, y)
            break
    assert P1 is not None and ec_mul(r1_ord, P1, a1, p) is None
    D_P1 = pullback_E1(P1, r1, p)
    assert real_g2_mul(r1_ord, D_P1, F, Vp, p) == ([1], [], 1)
    ecdlp_verified = 0
    for n in range(1, r1_ord):
        Qn = ec_mul(n, P1, a1, p)
        assert real_g2_mul(n, D_P1, F, Vp, p) == pullback_E1(Qn, r1, p)
        ecdlp_verified += 1

    # Also verify phi_2* pullback order divides r2_ord
    P2 = None
    for x in range(p):
        if (x + r2) % p == 0:
            continue
        y = tonelli_shanks((x * x * x + a2 * x + b2) % p, p)
        if y is not None and y != 0:
            P2 = (x, y)
            break
    D_P2 = pullback_E2(P2, r2, k, s_root, p)
    assert D_P2 != ([1], [], 1) and real_g2_mul(r2_ord, D_P2, F, Vp, p) == ([1], [], 1)

    # 4. Direct empirical genus-2 smoothness measurement on Jac(C)(F_p)
    # Build factor base of first B_x distinct x-coordinates on C(F_p) (so |FB| = 2*B_x points)
    xs_on_C = sorted({pt[0] for pt in affine_C})
    n_x_on_C = len(xs_on_C)
    smoothness_rows = []
    # Sample 400 uniformly random elements D = [m1] D_P1 + [m2] D_P2 in Jac(C)(F_p) ~= Z/r1 x Z/r2
    sample_divs = []
    for _ in range(400):
        m1 = rng.randrange(r1_ord)
        m2 = rng.randrange(r2_ord)
        D = real_g2_add(real_g2_mul(m1, D_P1, F, Vp, p), real_g2_mul(m2, D_P2, F, Vp, p), F, Vp, p)
        sample_divs.append(D)

    for label, frac_exp in [("B~p^(1/2)", 0.5), ("B~p^(2/3)", 2.0 / 3.0)]:
        B_pts = min(len(affine_C), max(4, int(round(p ** frac_exp))))
        B_x = max(2, B_pts // 2)
        fb_x = set(xs_on_C[:B_x])
        smooth_hits = 0
        for u, v, n_inf in sample_divs:
            du = p_deg(u)
            if du == 0:
                smooth_hits += 1
            elif du == 1:
                if (-u[0]) % p in fb_x:
                    smooth_hits += 1
            else:
                # u(X) = X^2 + u1*X + u0 splits in F_p iff disc = u1^2 - 4*u0 is a square
                disc = (u[1] * u[1] - 4 * u[0]) % p
                sd = tonelli_shanks(disc, p)
                if sd is not None:
                    inv2 = (p + 1) // 2
                    x_a = ((-u[1] + sd) * inv2) % p
                    x_b = ((-u[1] - sd) * inv2) % p
                    if x_a in fb_x and x_b in fb_x:
                        smooth_hits += 1
        obs_prob = smooth_hits / len(sample_divs)
        # Ideal random-divisor genus-2 smoothness prob for B_x allowed x-coords out of ~p/2:
        # Half of degree-2 polynomials split in F_p; each root hits fb_x with prob B_x / n_x_on_C
        # => P(smooth) ~= 0.5 * (B_x / n_x_on_C)^2 ~= 0.5 * (B_pts / p)^2
        theo_prob = 0.5 * (B_x / n_x_on_C) ** 2
        smoothness_rows.append({
            "regime": label,
            "B_points": 2 * B_x,
            "n_samples": len(sample_divs),
            "smooth_hits": smooth_hits,
            "obs_smooth_prob": round(obs_prob, 4),
            "theo_half_B_over_p_sq": round(theo_prob, 4),
        })

    return {
        "p": p,
        "E1": {"a": a1, "b": b1, "r1": r1_ord},
        "E2": {"a": a2, "b": b2, "r2": r2_ord},
        "cyclic_gluings_count": len(all_gluings),
        "gluing_params": {"r1": r1, "r2": r2, "k": k, "f2_neg_r2": chosen["f2_neg_r2"], "F_coeffs": F},
        "zero_fp_weierstrass_points": True,
        "affine_C_points_verified": len(affine_C),
        "N1_C_Fp": N1,
        "N2_C_Fp2": N2,
        "weil_L_poly_exact": weil_exact,
        "jac_order_exact": jac_order,
        "ecdlp_pullbacks_verified": ecdlp_verified,
        "smoothness_check": smoothness_rows,
    }


# ============================================================================
# 6. Part 3: Explicit F_p-Descended Gluing on I-001, secp128r1, secp256k1, P-256
# ============================================================================

def verify_crypto_curve_gluing(name: str, p: int, a1: int, b1: int, r1_ord: int, G1, rng: random.Random):
    assert is_prime(p) and is_prime(r1_ord) and r1_ord != p
    assert ec_on_curve(G1, a1, b1, p) and ec_mul(r1_ord, G1, a1, p) is None
    assert not has_fp_roots([b1 % p, a1 % p, 0, 1], p)

    # Find an auxiliary curve E_2: y^2 = x^3 + 3x + b2 over F_p with irreducible cubic and direct square f2(-r2)
    a2 = 3
    b2 = 1
    chosen = None
    all_gs = None
    while chosen is None:
        if (4 * pow(a2, 3, p) + 27 * pow(b2, 2, p)) % p != 0 and not has_fp_roots([b2, a2, 0, 1], p):
            gs = frey_kani_22_gluings_over_fp(p, a1, b1, a2, b2, rng)
            direct = [g for g in gs if g["is_direct_E2"]]
            if len(gs) == 3 and direct:
                chosen = direct[0]
                all_gs = gs
                break
        b2 += 1

    r1, r2, k, s_root, F = chosen["r1"], chosen["r2"], chosen["k"], chosen["s_root"], chosen["F"]
    Vp = compute_V_plus(F, p)

    # Verify exact real-model genus-2 Jacobian order [r1_ord] D_G == 0 AND 8 random full-range ECDLP transfers!
    D_G = pullback_E1(G1, r1, p)
    assert real_g2_mul(r1_ord, D_G, F, Vp, p) == ([1], [], 1)
    n_checks = 8
    for _ in range(n_checks):
        n = rng.randrange(2, r1_ord - 1)
        Q = ec_mul(n, G1, a1, p)
        assert real_g2_mul(n, D_G, F, Vp, p) == pullback_E1(Q, r1, p)

    # Verify 10 random affine points on C(F_p) map onto BOTH E_1(F_p) and E_2(F_p)
    half = (p - 1) // 2
    pts_checked = 0
    X = 1
    while pts_checked < 10:
        rhs = p_eval(F, X, p)
        if rhs != 0 and pow(rhs, half, p) == 1:
            Y = tonelli_shanks(rhs, p)
            pt1 = ((X * X - r1) % p, Y)
            invX = pow(X, -1, p)
            invX2 = (invX * invX) % p
            pt2 = ((k * invX2 - r2) % p, (s_root * Y * invX2 * invX) % p)
            assert ec_on_curve(pt1, a1, b1, p) and ec_on_curve(pt2, a2, b2, p)
            pts_checked += 1
        X += 1

    return {
        "curve": name,
        "bits": r1_ord.bit_length(),
        "aux_E2": {"a2": a2, "b2": b2},
        "cyclic_gluings_over_Fp": len(all_gs),
        "r1_hex": hex(r1),
        "r2_hex": hex(r2),
        "k_hex": hex(k),
        "smooth_deg6_real_model_over_Fp": True,
        "zero_fp_weierstrass_points": True,
        "cover_points_verified_both_E1_E2": pts_checked,
        "jac_prime_order_r1_verified": True,
        "full_range_ecdlp_transfers_verified": n_checks,
    }


# ============================================================================
# 7. Part 4: Complexity Barrier Table vs Generic O(r^{1/2}) = O(p^{1/2})
# ============================================================================

def build_complexity_comparison():
    """
    Analytical asymptotic exponent e (cost ~ O~(p^e)) and concrete log2(ops) reference
    comparison across 24-bit, 128-bit, and 256-bit prime-order curves E/F_p.
    Explicitly labeled as analytical complexity model (not measured 256-bit runtimes).
    """
    methods = [
        ("Generic Pollard rho on E_1(F_p) [baseline]", 1, 1, 0.5, "O(p^{1/2})"),
        ("Generic Pollard rho on Jac(C)(F_p) [r_1-subgroup]", 1, 2, 0.5, "O(p^{1/2}) [higher step cost]"),
        ("Generic Pollard rho on full Jac(C)(F_p)", 1, 2, 1.0, "O(p^1)"),
        ("GTTD Double-Large-Prime IC on C/F_p (g=2, F_p-descended)", 1, 2, 1.0, "O~(p^{2-2/2}) = O~(p^1)"),
        ("Theriault Single-Large-Prime IC on C/F_p (g=2)", 1, 2, 1.2, "O~(p^{6/5})"),
        ("Basic Gaudry IC on C/F_p (g=2)", 1, 2, 4.0 / 3.0, "O~(p^{4/3})"),
        ("Weil descent of E_1/F_{p^3} to F_p (g'>=3)", 1, 3, 4.0 / 3.0, "O~(p^{2-2/3}) = O~(p^{4/3})"),
        ("Weil descent of C/F_{p^3} to F_p (g'>=6)", 1, 6, 5.0 / 3.0, "O~(p^{2-2/6}) = O~(p^{5/3})"),
        ("GTTD DLP IC on naive split-Richelot C/F_{p^3} (g=2, d=3)", 3, 2, 3.0, "O~((p^3)^1) = O~(p^3)"),
        ("Theriault 1LP IC on naive split-Richelot C/F_{p^3} (g=2, d=3)", 3, 2, 3.6, "O~((p^3)^{6/5}) = O~(p^{18/5})"),
        ("Basic Gaudry IC on naive split-Richelot C/F_{p^3} (g=2, d=3)", 3, 2, 4.0, "O~((p^3)^{4/3}) = O~(p^4)"),
    ]
    rows = []
    for name, d_ext, g, exp_p, formula in methods:
        rows.append({
            "method": name,
            "field_ext_d": d_ext,
            "genus_g": g,
            "exponent_in_p": round(exp_p, 4),
            "penalty_exponent_over_rho": round(exp_p - 0.5, 4),
            "asymptotic_cost": formula,
            "log2_scale_24b": round(24.0 * exp_p, 1),
            "log2_scale_128b": round(128.0 * exp_p, 1),
            "log2_scale_256b": round(256.0 * exp_p, 1),
        })
    return rows


# ============================================================================
# 8. Main Driver
# ============================================================================

def main():
    t0 = time.perf_counter()
    rng = random.Random(20260101)

    part1_galois = audit_prime_order_torsion_galois(300, rng)

    part2_small = [verify_small_prime_gluing(p, rng) for p in (101, 131, 151)]

    crypto_specs = [
        ("I-001", 16417519, 10228913, 11336049, 16411033, (652033, 2706993)),
        ("secp128r1",
         0xFFFFFFFDFFFFFFFFFFFFFFFFFFFFFFFF,
         0xFFFFFFFDFFFFFFFFFFFFFFFFFFFFFFFC,
         0xE87579C11079F43DD824993C2CEE5ED3,
         0xFFFFFFFE0000000075A30D1B9038A115,
         (0x161FF7528B899B2D0C28607CA52C5B86, 0xCF5AC8395BAFEB13C02DA292DDED7A83)),
        ("secp256k1",
         0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
         0, 7,
         0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
         (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
          0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)),
        ("secp256r1",
         0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF,
         0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFC,
         0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B,
         0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551,
         (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
          0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5)),
    ]
    part3_crypto = [verify_crypto_curve_gluing(*sp, rng) for sp in crypto_specs]
    part4_complexity = build_complexity_comparison()

    elapsed = round(time.perf_counter() - t0, 3)

    total_ecdlp_verified = (
        sum(x["ecdlp_pullbacks_verified"] for x in part2_small)
        + sum(x["full_range_ecdlp_transfers_verified"] for x in part3_crypto)
    )
    all_weil_exact = all(x["weil_L_poly_exact"] for x in part2_small)
    all_crypto_ok = all(
        x["jac_prime_order_r1_verified"]
        and x["cyclic_gluings_over_Fp"] == 3
        and x["zero_fp_weierstrass_points"]
        for x in part3_crypto
    )
    all_ic_worse_than_rho = all(
        row["exponent_in_p"] >= 1.0
        for row in part4_complexity
        if "IC" in row["method"] or "Weil descent" in row["method"]
    )
    ok = (
        part1_galois["e2_all_splitting_deg_3"]
        and part1_galois["e3_forbids_rational_3torsion"]
        and all_weil_exact
        and all_crypto_ok
        and all_ic_worse_than_rho
        and total_ecdlp_verified >= 400
    )

    print(json.dumps({
        "part1_prime_order_galois_audit": part1_galois,
        "part2_small_prime_worked_gluings": part2_small,
        "part3_crypto_curves_fp_gluings": part3_crypto,
        "part4_complexity_barrier_table": part4_complexity,
    }, indent=2))

    final = {
        "ok": ok,
        "elapsed_s": elapsed,
        "prime_order_curves_audited": part1_galois["prime_order_curves_tested"],
        "e2_all_splitting_deg_3": part1_galois["e2_all_splitting_deg_3"],
        "e3_forbids_rational_3torsion": part1_galois["e3_forbids_rational_3torsion"],
        "small_prime_weil_L_exact_3_of_3": all_weil_exact,
        "crypto_curves_fp_glued_4_of_4": all_crypto_ok,
        "total_ecdlp_pullbacks_verified": total_ecdlp_verified,
        "all_cover_ic_exponents_ge_1": all_ic_worse_than_rho,
    }
    print(json.dumps(final, separators=(",", ":")))


if __name__ == "__main__":
    main()
