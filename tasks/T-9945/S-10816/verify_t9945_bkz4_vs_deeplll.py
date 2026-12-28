#!/usr/bin/env python3
r"""
T-9945 (D-06): Falsifiable test comparing exact-integer BKZ-4 (exact 4D
projected-block Fincke-Pohst SVP enumeration interleaved with exact-integer
Bareiss DeepLLL(99/100)) against exact-integer Bareiss DeepLLL(99/100) alone
on centered Kannan HNP lattices at m in {24, 25, 26} for 2-bit MSB ECDSA HNP
on the certified 48-bit prime-order curve E/F_p : y^2 = x^3 + 5 (p = 2^48 - 513).

Pure Python stdlib, deterministic seeding (SEED = 9945), strictly unreduced
scalar multiplication (NO k %= r anywhere), 100% exact unimodular verification
(U * B_orig == B_red, det_sq(B_red) == det_sq(B_orig), u_target * B_orig == v_target),
100% exact DeepLLL(99/100) and BKZ-4(99/100) postcondition verification on every
instance, flat timing-free ECDLP_RESULT_JSON on the last stdout line.

Scope: biased-nonce ECDSA HNP lattice attack only; makes no general o(sqrt(r))
ECDLP claim.
"""

import json
import math
from operator import mul
import random
import sys
import time

SEED = 9945
M_VALUES = (24, 25, 26)
TRIALS = 30
CTRL_M = 26
CTRL_TRIALS = 20
ELL = 2
ELL_CTRL = 0
DELTA_NUM = 99
DELTA_DEN = 100
BKZ_BETA = 4


# ---------------------------------------------------------------------------
# Deterministic primality, Tonelli-Shanks, Cornacchia, and curve certification
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) >> 1, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(a, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) >> 1, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def cornacchia_3(p: int):
    s = mod_sqrt(-3, p)
    assert s is not None
    if (s & 1) == 0:
        s = p - s
    a, b = 2 * p, s
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    y = math.isqrt(rem // 3)
    assert y * y * 3 == rem
    return b, y


# ---------------------------------------------------------------------------
# Strictly unreduced a = 0 elliptic curve arithmetic (NO k %= r anywhere)
# ---------------------------------------------------------------------------
def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def jac_dbl_a0(P, p: int):
    X1, Y1, Z1 = P
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0)
    A = (X1 * X1) % p
    B = (Y1 * Y1) % p
    C = (B * B) % p
    D = (2 * (((X1 + B) * (X1 + B) - A - C) % p)) % p
    E = (3 * A) % p
    X3 = (E * E - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = (2 * Y1 * Z1) % p
    return (X3, Y3, Z3)


def jac_add_mixed(P, Q_aff, p: int):
    X1, Y1, Z1 = P
    x2, y2 = Q_aff
    if Z1 == 0:
        return (x2, y2, 1)
    Z1Z1 = (Z1 * Z1) % p
    U2 = (x2 * Z1Z1) % p
    S2 = (y2 * Z1 * Z1Z1) % p
    H = (U2 - X1) % p
    R = (S2 - Y1) % p
    if H == 0:
        if R == 0:
            return jac_dbl_a0(P, p)
        return (1, 1, 0)
    HH = (H * H) % p
    HHH = (H * HH) % p
    V = (X1 * HH) % p
    X3 = (R * R - HHH - 2 * V) % p
    Y3 = (R * (V - X3) - Y1 * HHH) % p
    Z3 = (Z1 * H) % p
    return (X3, Y3, Z3)


def jac_to_aff(P, p: int):
    X, Y, Z = P
    if Z == 0:
        return None
    invZ = pow(Z, -1, p)
    invZ2 = (invZ * invZ) % p
    return ((X * invZ2) % p, (Y * invZ2 * invZ) % p)


def ec_mul_unreduced(k: int, P, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = (1, 1, 0)
    for bit in bin(k)[2:]:
        R = jac_dbl_a0(R, p)
        if bit == "1":
            R = jac_add_mixed(R, P, p)
    return jac_to_aff(R, p)


def certify_48bit_curve():
    p = (1 << 48) - 513
    b = 5
    assert p % 3 == 1 and is_prime(p)
    a, y = cornacchia_3(p)
    traces = (
        a, -a,
        (a + 3 * y) // 2, -(a + 3 * y) // 2,
        (a - 3 * y) // 2, -(a - 3 * y) // 2,
    )
    orders = [
        p + 1 - t for t in traces
        if is_prime(p + 1 - t) and (p + 1 - t) != p and (p + 1 - t) > (1 << 47)
    ]
    G = None
    for x in range(1, 200):
        yy = mod_sqrt((x * x * x + b) % p, p)
        if yy is not None and yy != 0:
            G = (x, yy)
            break
    assert G is not None
    for r in orders:
        if ec_mul_unreduced(r, G, p) is None and ec_mul_unreduced(r - 1, G, p) == ec_neg(G, p):
            assert 2 * r > p + 1 + 2 * math.isqrt(p)
            return p, b, r, G
    raise RuntimeError("Curve certification failed")


# ---------------------------------------------------------------------------
# Exact integer Bareiss / de Weger DeepLLL + Unimodular Transformation U
# ---------------------------------------------------------------------------
def round_div(num: int, den: int) -> int:
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (num + (den >> 1)) // den
    return -((-num + (den >> 1)) // den)


def sub_scaled(Bk, Bl, q: int):
    if q == 1:
        return [a - b for a, b in zip(Bk, Bl)]
    if q == -1:
        return [a + b for a, b in zip(Bk, Bl)]
    return [a - q * b for a, b in zip(Bk, Bl)]


def compute_de_weger_gso(B, d=None, lam=None, start_row: int = 0):
    n = len(B)
    if d is None:
        d = [1] * (n + 1)
    if lam is None:
        lam = [[0] * n for _ in range(n)]
    for i in range(start_row, n):
        Bi = B[i]
        li = lam[i]
        for j in range(i + 1):
            u = sum(map(mul, Bi, B[j]))
            lj = lam[j]
            for k in range(j):
                u = (d[k + 1] * u - li[k] * lj[k]) // d[k]
            if j < i:
                li[j] = u
            else:
                d[i + 1] = u
    return d, lam


def fp_unimodular_prereduce(basis, U_in, delta_fp: float, deep: bool, max_ops: int = 6000):
    n = len(basis)
    B = [list(row) for row in basis]
    U = [list(row) for row in U_in]
    mu = [[0.0] * n for _ in range(n)]
    Bnorm = [0.0] * n
    gs = [None] * n
    isfinite = math.isfinite

    def recompute_gs(start: int = 0) -> bool:
        for i in range(start, n):
            vi = [float(x) for x in B[i]]
            mi = mu[i]
            for j in range(i):
                bn = Bnorm[j]
                if bn <= 1e-12 or not isfinite(bn):
                    return False
                gj = gs[j]
                c = sum(map(mul, vi, gj)) / bn
                if not isfinite(c):
                    return False
                mi[j] = c
                if c != 0.0:
                    vi = [a - c * b for a, b in zip(vi, gj)]
            gs[i] = vi
            bn_i = sum(map(mul, vi, vi))
            if not isfinite(bn_i) or bn_i <= 1e-12:
                return False
            Bnorm[i] = bn_i
        return True

    if not recompute_gs(0):
        return B, U

    k = 1
    ops = 0
    while k < n and ops < max_ops:
        mk = mu[k]
        if not deep:
            c = mk[k - 1]
            if not isfinite(c) or abs(c) > 1e14:
                break
            if abs(c) > 0.5:
                q = int(round(c))
                if q != 0:
                    B[k] = sub_scaled(B[k], B[k - 1], q)
                    U[k] = sub_scaled(U[k], U[k - 1], q)
                    mk[k - 1] -= q
                    ml = mu[k - 1]
                    for j in range(k - 1):
                        mk[j] -= q * ml[j]
            mk_prev = mk[k - 1]
            if Bnorm[k] < (delta_fp - mk_prev * mk_prev) * Bnorm[k - 1]:
                B[k], B[k - 1] = B[k - 1], B[k]
                U[k], U[k - 1] = U[k - 1], U[k]
                ops += 1
                mu_old = mk_prev
                bn_k1 = Bnorm[k - 1]
                bn_new = Bnorm[k] + mu_old * mu_old * bn_k1
                if bn_new <= 1e-12 or not isfinite(bn_new):
                    break
                mu_new = mu_old * bn_k1 / bn_new
                Bnorm[k] = Bnorm[k] * bn_k1 / bn_new
                Bnorm[k - 1] = bn_new
                mk[k - 1] = mu_new
                ml = mu[k - 1]
                for j in range(k - 1):
                    mk[j], ml[j] = ml[j], mk[j]
                for i in range(k + 1, n):
                    mi = mu[i]
                    t_val = mi[k]
                    mi[k] = mi[k - 1] - mu_old * t_val
                    mi[k - 1] = t_val + mu_new * mi[k]
                if ops % 400 == 0:
                    if not recompute_gs(0):
                        break
                k = k - 1 if k > 1 else 1
            else:
                aborted = False
                for l in range(k - 2, -1, -1):
                    cl = mk[l]
                    if not isfinite(cl) or abs(cl) > 1e14:
                        aborted = True
                        break
                    if abs(cl) > 0.5:
                        q = int(round(cl))
                        if q != 0:
                            B[k] = sub_scaled(B[k], B[l], q)
                            U[k] = sub_scaled(U[k], U[l], q)
                            mk[l] -= q
                            ml = mu[l]
                            for j in range(l):
                                mk[j] -= q * ml[j]
                if aborted:
                    break
                k += 1
        else:
            aborted = False
            for l in range(k - 1, -1, -1):
                cl = mk[l]
                if not isfinite(cl) or abs(cl) > 1e14:
                    aborted = True
                    break
                if abs(cl) > 0.5:
                    q = int(round(cl))
                    if q != 0:
                        B[k] = sub_scaled(B[k], B[l], q)
                        U[k] = sub_scaled(U[k], U[l], q)
                        mk[l] -= q
                        ml = mu[l]
                        for j in range(l):
                            mk[j] -= q * ml[j]
            if aborted:
                break
            C = float(sum(map(mul, B[k], B[k])))
            if not isfinite(C):
                break
            inserted = False
            for i in range(k):
                if C < delta_fp * Bnorm[i]:
                    for j in range(k, i, -1):
                        B[j], B[j - 1] = B[j - 1], B[j]
                        U[j], U[j - 1] = U[j - 1], U[j]
                        mj = mu[j]
                        mj1 = mu[j - 1]
                        mu_old = mj[j - 1]
                        bn_j1 = Bnorm[j - 1]
                        bn_new = Bnorm[j] + mu_old * mu_old * bn_j1
                        if bn_new <= 1e-12 or not isfinite(bn_new):
                            aborted = True
                            break
                        mu_new = mu_old * bn_j1 / bn_new
                        Bnorm[j] = Bnorm[j] * bn_j1 / bn_new
                        Bnorm[j - 1] = bn_new
                        mj[j - 1] = mu_new
                        for t_idx in range(j - 1):
                            mj[t_idx], mj1[t_idx] = mj1[t_idx], mj[t_idx]
                        for r_idx in range(j + 1, n):
                            mr = mu[r_idx]
                            t_val = mr[j]
                            mr[j] = mr[j - 1] - mu_old * t_val
                            mr[j - 1] = t_val + mu_new * mr[j]
                    if aborted:
                        break
                    ops += 1
                    if ops % 250 == 0:
                        if not recompute_gs(0):
                            aborted = True
                            break
                    k = i if i > 1 else 1
                    inserted = True
                    break
                C -= (mk[i] * mk[i]) * Bnorm[i]
            if aborted:
                break
            if not inserted:
                k += 1
    return B, U


def exact_verify_deeplll(B, delta_num: int, delta_den: int, d=None, lam=None):
    n = len(B)
    if d is None or lam is None:
        d, lam = compute_de_weger_gso(B)
    for i in range(1, n + 1):
        if d[i] <= 0:
            return False, d[n]
    for k in range(1, n):
        lk = lam[k]
        for j in range(k):
            if 2 * abs(lk[j]) > d[j + 1]:
                return False, d[n]
        C = sum(map(mul, B[k], B[k]))
        for i in range(k):
            if delta_den * C < delta_num * d[i + 1]:
                return False, d[n]
            num = d[i + 1] * C - lk[i] * lk[i]
            if num % d[i] != 0:
                return False, d[n]
            C = num // d[i]
        if C != d[k + 1]:
            return False, d[n]
    return True, d[n]


def exact_deeplll_in_place(B, U, d, lam, delta_num: int, delta_den: int, start_k: int = 1):
    n = len(B)
    exact_ins = 0

    def size_reduce(k: int, l: int):
        lk = lam[k]
        v = lk[l]
        dl1 = d[l + 1]
        if 2 * abs(v) > dl1:
            q = round_div(v, dl1)
            B[k] = sub_scaled(B[k], B[l], q)
            U[k] = sub_scaled(U[k], U[l], q)
            lk[l] = v - q * dl1
            ll = lam[l]
            for j in range(l):
                lk[j] -= q * ll[j]

    k = start_k if start_k >= 1 else 1
    while k < n:
        for l in range(k - 1, -1, -1):
            size_reduce(k, l)
        lk = lam[k]
        C = sum(map(mul, B[k], B[k]))
        inserted = False
        for i in range(k):
            if delta_den * C < delta_num * d[i + 1]:
                v_row = B.pop(k)
                B.insert(i, v_row)
                u_row = U.pop(k)
                U.insert(i, u_row)
                compute_de_weger_gso(B, d=d, lam=lam, start_row=i)
                exact_ins += 1
                k = i if i > 1 else 1
                inserted = True
                break
            num = d[i + 1] * C - lk[i] * lk[i]
            assert num % d[i] == 0
            C = num // d[i]
        if not inserted:
            k += 1
    return exact_ins


def exact_de_weger_deeplll(basis, delta_num: int, delta_den: int):
    n = len(basis)
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    B, U = fp_unimodular_prereduce(basis, U, delta_fp=0.992, deep=False)
    B, U = fp_unimodular_prereduce(B, U, delta_fp=0.9905, deep=True)
    d, lam = compute_de_weger_gso(B)
    exact_ins = exact_deeplll_in_place(B, U, d, lam, delta_num, delta_den, start_k=1)
    ok, det_sq = exact_verify_deeplll(B, delta_num, delta_den, d=d, lam=lam)
    return B, U, d, lam, ok, exact_ins, det_sq


# ---------------------------------------------------------------------------
# Exact-Integer BKZ-4: Exact 4D Projected-Block Fincke-Pohst SVP Enumeration
# + Exact Unimodular Block Completion + Exact Bareiss DeepLLL(99/100)
# ---------------------------------------------------------------------------
def exact_svp_block_enum(d, lam, j: int, m_blk: int, delta_num: int, delta_den: int):
    """
    Exact integer Fincke-Pohst SVP enumeration over projected block [j, j+m_blk-1]
    (m_blk <= 4) using exact Bareiss GSO (d, lam) with ZERO floating-point trust.

    Projected norm-squared of v = (v_0, ..., v_{m_blk-1}):
        ||pi_j(sum v_t b_{j+t})||^2 = sum_{i=0}^{m-1} N_i^2 / (d[j+i] * d[j+i+1])
    where N_i = d[j+i+1] * v_i + sum_{t=i+1}^{m-1} lam[j+t][j+i] * v_t.

    Multiplying by P = prod_{r=0}^{m} d[j+r], exact scaled norm-squared is
        Q(v) = sum_{i=0}^{m-1} w_i * N_i^2,   w_i = P // (d[j+i] * d[j+i+1]).
    Returns the shortest nonzero integer tuple v strictly beating
        Q(v) < (delta_num / delta_den) * Q(e_0),
    or None if no such strictly shorter projected vector exists.
    """
    P = 1
    for r in range(m_blk + 1):
        P *= d[j + r]
    w = [P // (d[j + i] * d[j + i + 1]) for i in range(m_blk)]
    # Q(e_0) = w[0] * d[j+1]^2 = (P // (d[j]*d[j+1])) * d[j+1]^2 = (P // d[j]) * d[j+1]
    Q_e0 = (P // d[j]) * d[j + 1]
    # Strict bound: delta_den * Q(v) < delta_num * Q_e0  <=>  Q(v) <= floor((delta_num * Q_e0 - 1) / delta_den)
    best_Q = (delta_num * Q_e0 - 1) // delta_den
    if best_Q < 0:
        return None

    best_v = None
    v = [0] * m_blk
    # Local references for speed
    d_loc = [d[j + i + 1] for i in range(m_blk)]
    lam_blk = [[lam[j + t][j + i] for i in range(t)] for t in range(m_blk)]

    def dfs(idx: int, rem_Q: int, all_zero_above: bool):
        nonlocal best_Q, best_v
        wi = w[idx]
        max_N_sq = rem_Q // wi
        if max_N_sq < 0:
            return
        max_N = math.isqrt(max_N_sq)
        di = d_loc[idx]
        shift = 0
        for t in range(idx + 1, m_blk):
            vt = v[t]
            if vt:
                shift += lam_blk[t][idx] * vt
        # Exact integer bounds: -max_N <= di * vi + shift <= max_N
        # lo = ceil((-max_N - shift) / di) = -((max_N + shift) // di)
        # hi = floor((max_N - shift) / di)
        lo = -((max_N + shift) // di)
        hi = (max_N - shift) // di
        if lo > hi:
            return
        # Symmetry breaking: first nonzero coordinate from the top is positive
        if all_zero_above and lo < 0:
            lo = 0

        if idx == 0:
            # Evaluate directly at leaf; pick closest vi to -shift/di first
            for vi in range(lo, hi + 1):
                if all_zero_above and vi == 0:
                    continue
                N0 = di * vi + shift
                cost = wi * (N0 * N0)
                if cost <= rem_Q:
                    total_Q = best_Q - (rem_Q - cost)
                    if total_Q <= best_Q:
                        v[0] = vi
                        best_Q = total_Q - 1
                        best_v = tuple(v)
                        # Tightened rem_Q for remaining iterations at leaf
                        rem_Q = cost - 1
                        if rem_Q < 0:
                            break
            return

        # Order candidates around center -shift/di (Schnorr-Euchner zigzag)
        center = round_div(-shift, di)
        if center < lo:
            center = lo
        elif center > hi:
            center = hi
        # Generate zigzag order within [lo, hi]
        cands = [center]
        step = 1
        while True:
            added = False
            c1 = center + step
            if c1 <= hi:
                cands.append(c1)
                added = True
            c2 = center - step
            if c2 >= lo:
                cands.append(c2)
                added = True
            if not added:
                break
            step += 1

        for vi in cands:
            Ni = di * vi + shift
            cost = wi * (Ni * Ni)
            if cost > rem_Q:
                continue
            v[idx] = vi
            cur_best_before = best_Q
            dfs(idx - 1, rem_Q - cost, all_zero_above and (vi == 0))
            if best_Q < cur_best_before:
                rem_Q -= (cur_best_before - best_Q)
                if rem_Q < 0:
                    break

    dfs(m_blk - 1, best_Q, True)
    return best_v


def unimodular_complete_primitive(vec):
    """
    Given a nonzero integer tuple vec = (v_0, ..., v_{m-1}), divide by gcd to
    make it primitive and construct an exact m x m unimodular matrix R (|det R|=1)
    with R[0] == primitive(vec).
    """
    m = len(vec)
    g = 0
    for x in vec:
        g = math.gcd(g, abs(x))
    assert g > 0
    c = [x // g for x in vec]
    R = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    # Invariant: sum_t c[t] * R[t] == primitive(vec) and |det(R)| == 1
    while True:
        nz = [i for i in range(m) if c[i] != 0]
        if len(nz) == 1:
            p_idx = nz[0]
            assert abs(c[p_idx]) == 1
            if c[p_idx] == -1:
                R[p_idx] = [-x for x in R[p_idx]]
            if p_idx != 0:
                R[0], R[p_idx] = R[p_idx], R[0]
            return R
        # Pick smallest nonzero |c[b]| and another nonzero a
        nz.sort(key=lambda idx: abs(c[idx]))
        b_idx = nz[0]
        a_idx = nz[1]
        q = c[a_idx] // c[b_idx]
        c[a_idx] -= q * c[b_idx]
        Ra = R[a_idx]
        Rb = R[b_idx]
        R[b_idx] = [Rb[t] + q * Ra[t] for t in range(m)]


def apply_block_unimodular(B, U, j: int, R):
    m_blk = len(R)
    dim = len(B[0])
    n = len(B)
    old_B = [B[j + t] for t in range(m_blk)]
    old_U = [U[j + t] for t in range(m_blk)]
    for i in range(m_blk):
        ri = R[i]
        new_b = [0] * dim
        new_u = [0] * n
        for t in range(m_blk):
            coeff = ri[t]
            if coeff == 0:
                continue
            bt = old_B[t]
            ut = old_U[t]
            if coeff == 1:
                for c_idx in range(dim):
                    new_b[c_idx] += bt[c_idx]
                for c_idx in range(n):
                    new_u[c_idx] += ut[c_idx]
            elif coeff == -1:
                for c_idx in range(dim):
                    new_b[c_idx] -= bt[c_idx]
                for c_idx in range(n):
                    new_u[c_idx] -= ut[c_idx]
            else:
                for c_idx in range(dim):
                    new_b[c_idx] += coeff * bt[c_idx]
                for c_idx in range(n):
                    new_u[c_idx] += coeff * ut[c_idx]
        B[j + i] = new_b
        U[j + i] = new_u


def exact_verify_bkz4(B, d, lam, delta_num: int, delta_den: int, beta: int = BKZ_BETA) -> bool:
    ok_deep, _ = exact_verify_deeplll(B, delta_num, delta_den, d=d, lam=lam)
    if not ok_deep:
        return False
    n = len(B)
    for j in range(n - 1):
        m_blk = min(beta, n - j)
        v = exact_svp_block_enum(d, lam, j, m_blk, delta_num, delta_den)
        if v is not None:
            return False
    return True


def exact_bkz4_from_deeplll(B_in, U_in, d_in, lam_in, delta_num: int, delta_den: int, beta: int = BKZ_BETA):
    """
    Run exact-integer BKZ-beta (beta=4) starting from a DeepLLL(99/100)-reduced
    basis (B_in, U_in), preserving exact unimodularity U * B_orig == B at every
    step, until a full clean tour finds zero strictly shorter projected vectors
    in every block [j, min(j+beta-1, n-1)].
    """
    n = len(B_in)
    B = [list(row) for row in B_in]
    U = [list(row) for row in U_in]
    d = list(d_in)
    lam = [list(row) for row in lam_in]

    tours = 0
    bkz_insertions = 0
    while True:
        tours += 1
        changed = False
        for j in range(n - 1):
            m_blk = min(beta, n - j)
            v = exact_svp_block_enum(d, lam, j, m_blk, delta_num, delta_den)
            if v is not None:
                R = unimodular_complete_primitive(v)
                apply_block_unimodular(B, U, j, R)
                compute_de_weger_gso(B, d=d, lam=lam, start_row=j)
                exact_deeplll_in_place(B, U, d, lam, delta_num, delta_den, start_k=max(1, j))
                bkz_insertions += 1
                changed = True
        if not changed:
            break

    ok_bkz = exact_verify_bkz4(B, d, lam, delta_num, delta_den, beta=beta)
    return B, U, d, lam, ok_bkz, tours, bkz_insertions, d[n]


def verify_unimodular_product(U, B_orig, B_red) -> bool:
    """Verify U * B_orig == B_red coordinate-by-coordinate (exact integers)."""
    n = len(B_orig)
    dim = len(B_orig[0])
    # Exploit sparsity of B_orig (diagonal + last 2 rows) AND verify full product
    for i in range(n):
        ui = U[i]
        bi = B_red[i]
        for col in range(dim):
            acc = 0
            for k in range(n):
                uik = ui[k]
                if uik:
                    b_kc = B_orig[k][col]
                    if b_kc:
                        acc += uik * b_kc
            if acc != bi[col]:
                return False
    return True


# ---------------------------------------------------------------------------
# ECDSA & Centered Kannan HNP Basis Construction
# ---------------------------------------------------------------------------
def ecdsa_sign(d: int, h: int, k: int, G, r: int, p: int):
    R = ec_mul_unreduced(k, G, p)
    if R is None:
        return None
    r_sig = R[0] % r
    if r_sig == 0:
        return None
    s_sig = (pow(k, -1, r) * (h + r_sig * d)) % r
    if s_sig == 0:
        return None
    return (r_sig, s_sig)


def ecdsa_verify(Q, h: int, r_sig: int, s_sig: int, G, r: int, p: int) -> bool:
    if not (1 <= r_sig < r and 1 <= s_sig < r):
        return False
    w = pow(s_sig, -1, r)
    u1 = (h * w) % r
    u2 = (r_sig * w) % r
    P = ec_add(ec_mul_unreduced(u1, G, p), ec_mul_unreduced(u2, Q, p), p)
    return P is not None and (P[0] % r) == r_sig


def build_centered_kannan_basis(sigs, ell: int, r: int):
    """
    Centered Kannan HNP basis for ell known zero MSB nonce bits:
      a_c = (a_i + floor(B/2)) mod r, S = 2^(ell + 1), W = r // 2.
    """
    m = len(sigs)
    B_bound = r >> ell
    shift = B_bound >> 1
    S = 1 << (ell + 1)
    W = r >> 1

    dim = m + 2
    basis = [[0] * dim for _ in range(dim)]
    for i in range(m):
        basis[i][i] = S * r
    for i, (h, r_sig, s_sig) in enumerate(sigs):
        inv_s = pow(s_sig, -1, r)
        t_i = (r_sig * inv_s) % r
        a_i = (-h * inv_s) % r
        a_eff = (a_i + shift) % r
        basis[m][i] = S * t_i
        basis[m + 1][i] = -S * a_eff
    basis[m][m] = 1
    basis[m + 1][m + 1] = W
    return basis, W


def recover_key_from_reduced(red, sigs, ell: int, m: int, W: int, r: int, G, Q, p: int):
    B_bound = r >> ell
    for row in red:
        emb = row[m + 1]
        if emb == W:
            cand = row[m] % r
        elif emb == -W:
            cand = (-row[m]) % r
        else:
            continue
        if cand != 0 and ec_mul_unreduced(cand, G, p) == Q:
            nonces_ok = True
            for h, r_sig, s_sig in sigs:
                k_rec = (pow(s_sig, -1, r) * (h + r_sig * cand)) % r
                if not (0 < k_rec < B_bound):
                    nonces_ok = False
                    break
            return cand, nonces_ok
    return None, True


def exact_basis_det_sq(basis) -> int:
    det = 1
    for i in range(len(basis)):
        det *= basis[i][i]
    return det * det


def lattice_log_det_and_gh(basis):
    dim = len(basis)
    log_det = sum(math.log(abs(basis[i][i])) for i in range(dim))
    log_gh = (math.lgamma(0.5 * dim + 1.0) + log_det) / dim - 0.5 * math.log(math.pi)
    return log_det, log_gh


def hermite_and_gh_of_b0(red, log_det: float, log_gh: float):
    dim = len(red)
    norm_sq = sum(x * x for x in red[0])
    log_b0 = 0.5 * math.log(norm_sq)
    rhf = math.exp((log_b0 - log_det / dim) / dim)
    gh_ratio = math.exp(log_b0 - log_gh)
    return rhf, gh_ratio


def verify_target_and_gh_ratio(basis, sigs, d_sec: int, ell: int, W: int, r: int, log_gh: float):
    m = len(sigs)
    dim = m + 2
    B_bound = r >> ell
    shift = B_bound >> 1
    S = 1 << (ell + 1)

    v_target = [0] * dim
    v_target[m] = d_sec
    v_target[m + 1] = W
    q_list = []
    for i, (h, r_sig, s_sig) in enumerate(sigs):
        inv_s = pow(s_sig, -1, r)
        t_i = (r_sig * inv_s) % r
        a_i = (-h * inv_s) % r
        a_eff = (a_i + shift) % r
        k_i = (inv_s * (h + r_sig * d_sec)) % r
        if not (0 < k_i < B_bound):
            return False, 0.0
        residual = k_i - shift
        diff = t_i * d_sec - a_eff - residual
        if diff % r != 0:
            return False, 0.0
        q_i = diff // r
        q_list.append(q_i)
        v_target[i] = S * residual

    for j in range(m):
        val = (-q_list[j]) * basis[j][j] + d_sec * basis[m][j] + basis[m + 1][j]
        if val != v_target[j]:
            return False, 0.0
    if d_sec * basis[m][m] != v_target[m] or basis[m + 1][m + 1] != v_target[m + 1]:
        return False, 0.0

    norm_sq = sum(x * x for x in v_target)
    ratio = math.exp(0.5 * math.log(norm_sq) - log_gh)
    return True, ratio


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    p, b, r, G = certify_48bit_curve()
    assert p == (1 << 48) - 513 and b == 5 and r == 281474965731367
    assert p.bit_length() == 48 and r.bit_length() == 48

    print("T-9945: Exact-Integer BKZ-4 vs DeepLLL(99/100) on Centered Kannan ECDSA HNP (m=24..26)")
    print("=" * 94)
    print(f"Certified 48-bit curve: E/F_p: y^2=x^3+{b}, p={p} (2^48-513), r={r} ({r.bit_length()}b), G={G}")

    res = {
        "seed": SEED,
        "curve_p": p,
        "curve_b": b,
        "curve_r": r,
        "curve_r_bits": r.bit_length(),
        "curve_Gx": G[0],
        "curve_Gy": G[1],
        "delta_num": DELTA_NUM,
        "delta_den": DELTA_DEN,
        "bkz_beta": BKZ_BETA,
        "ell_bits": ELL,
        "trials_per_m": TRIALS,
        "ctrl_m": CTRL_M,
        "ctrl_trials": CTRL_TRIALS,
        "ctrl_ell": ELL_CTRL,
        "no_sub_sqrt_claim": True,
    }

    total_sigs_verified = 0
    total_deeplll_runs = 0
    total_deeplll_postcond_ok = 0
    total_bkz4_runs = 0
    total_bkz4_postcond_ok = 0
    total_unimodular_ok = 0
    total_det_checks_ok = 0
    total_target_mem_ok = 0
    total_target_mem_checked = 0
    total_recovered_verified = 0
    total_nonces_verified = 0

    B_bound = r >> ELL
    deltas_pp = {}

    for m in M_VALUES:
        deep_rec = 0
        bkz4_rec = 0
        both_rec = 0
        bkz4_only = 0
        deep_only = 0
        target_gh_sum = 0.0
        deep_b0_gh_sum = 0.0
        bkz4_b0_gh_sum = 0.0
        deep_rhf_sum = 0.0
        bkz4_rhf_sum = 0.0
        bkz4_tours_sum = 0
        bkz4_ins_sum = 0

        for _ in range(TRIALS):
            d_sec = rng.randrange(1, r)
            Q = ec_mul_unreduced(d_sec, G, p)
            sigs = []
            while len(sigs) < m:
                k_nonce = rng.randrange(1, B_bound)
                h_msg = rng.randrange(1, r)
                sig = ecdsa_sign(d_sec, h_msg, k_nonce, G, r, p)
                if sig is None:
                    continue
                if not ecdsa_verify(Q, h_msg, sig[0], sig[1], G, r, p):
                    violations += 1
                    continue
                total_sigs_verified += 1
                sigs.append((h_msg, sig[0], sig[1]))

            basis, W = build_centered_kannan_basis(sigs, ELL, r)
            log_det, log_gh = lattice_log_det_and_gh(basis)
            mem_ok, target_gh = verify_target_and_gh_ratio(basis, sigs, d_sec, ELL, W, r, log_gh)
            total_target_mem_checked += 1
            if mem_ok:
                total_target_mem_ok += 1
                target_gh_sum += target_gh
            else:
                violations += 1
            det_exp = exact_basis_det_sq(basis)

            # Arm 1: Exact-integer Bareiss DeepLLL(99/100)
            red_d, U_d, d_gso, lam_gso, ok_d, _, det_d = exact_de_weger_deeplll(basis, DELTA_NUM, DELTA_DEN)
            total_deeplll_runs += 1
            if ok_d:
                total_deeplll_postcond_ok += 1
            else:
                violations += 1
            if det_d == det_exp:
                total_det_checks_ok += 1
            else:
                violations += 1
            if verify_unimodular_product(U_d, basis, red_d):
                total_unimodular_ok += 1
            else:
                violations += 1

            # Arm 2: Exact-integer BKZ-4 (exact 4D projected SVP enum + DeepLLL)
            red_b, U_b, _, _, ok_b, tours, ins_b, det_b = exact_bkz4_from_deeplll(
                red_d, U_d, d_gso, lam_gso, DELTA_NUM, DELTA_DEN, beta=BKZ_BETA
            )
            total_bkz4_runs += 1
            bkz4_tours_sum += tours
            bkz4_ins_sum += ins_b
            if ok_b:
                total_bkz4_postcond_ok += 1
            else:
                violations += 1
            if det_b == det_exp:
                total_det_checks_ok += 1
            else:
                violations += 1
            if verify_unimodular_product(U_b, basis, red_b):
                total_unimodular_ok += 1
            else:
                violations += 1

            rhf_d, b0_gh_d = hermite_and_gh_of_b0(red_d, log_det, log_gh)
            rhf_b, b0_gh_b = hermite_and_gh_of_b0(red_b, log_det, log_gh)
            deep_rhf_sum += rhf_d
            bkz4_rhf_sum += rhf_b
            deep_b0_gh_sum += b0_gh_d
            bkz4_b0_gh_sum += b0_gh_b

            cand_d, nonces_d = recover_key_from_reduced(red_d, sigs, ELL, m, W, r, G, Q, p)
            cand_b, nonces_b = recover_key_from_reduced(red_b, sigs, ELL, m, W, r, G, Q, p)

            got_d = (cand_d == d_sec)
            got_b = (cand_b == d_sec)
            if cand_d is not None:
                if got_d and nonces_d:
                    total_recovered_verified += 1
                    total_nonces_verified += m
                else:
                    violations += 1
            if cand_b is not None:
                if got_b and nonces_b:
                    total_recovered_verified += 1
                    total_nonces_verified += m
                else:
                    violations += 1

            if got_d:
                deep_rec += 1
            if got_b:
                bkz4_rec += 1
            if got_d and got_b:
                both_rec += 1
            elif got_b and not got_d:
                bkz4_only += 1
            elif got_d and not got_b:
                deep_only += 1

        rate_d = round(100.0 * deep_rec / TRIALS, 2)
        rate_b = round(100.0 * bkz4_rec / TRIALS, 2)
        delta_pp = round(rate_b - rate_d, 2)
        deltas_pp[m] = delta_pp

        res[f"m{m}_deeplll_recovered"] = deep_rec
        res[f"m{m}_bkz4_recovered"] = bkz4_rec
        res[f"m{m}_deeplll_rate_pct"] = rate_d
        res[f"m{m}_bkz4_rate_pct"] = rate_b
        res[f"m{m}_delta_pp"] = delta_pp
        res[f"m{m}_both_recovered"] = both_rec
        res[f"m{m}_bkz4_only"] = bkz4_only
        res[f"m{m}_deeplll_only"] = deep_only
        res[f"m{m}_mean_target_gh_ratio"] = round(target_gh_sum / TRIALS, 4)
        res[f"m{m}_deeplll_mean_b0_gh_ratio"] = round(deep_b0_gh_sum / TRIALS, 4)
        res[f"m{m}_bkz4_mean_b0_gh_ratio"] = round(bkz4_b0_gh_sum / TRIALS, 4)
        res[f"m{m}_deeplll_mean_rhf"] = round(deep_rhf_sum / TRIALS, 5)
        res[f"m{m}_bkz4_mean_rhf"] = round(bkz4_rhf_sum / TRIALS, 5)
        res[f"m{m}_bkz4_mean_tours"] = round(bkz4_tours_sum / TRIALS, 2)
        res[f"m{m}_bkz4_mean_insertions"] = round(bkz4_ins_sum / TRIALS, 2)

        print(
            f"  m={m:2d} (dim={m+2:2d}): DeepLLL={deep_rec:2d}/{TRIALS} ({rate_d:5.1f}%, b0/GH={res[f'm{m}_deeplll_mean_b0_gh_ratio']:.3f}) | "
            f"BKZ-4={bkz4_rec:2d}/{TRIALS} ({rate_b:5.1f}%, b0/GH={res[f'm{m}_bkz4_mean_b0_gh_ratio']:.3f}) | "
            f"delta={delta_pp:+6.2f}pp (bkz4_only={bkz4_only}, deep_only={deep_only}, "
            f"tours={res[f'm{m}_bkz4_mean_tours']:.2f}, ins={res[f'm{m}_bkz4_mean_insertions']:.2f})"
        )

    # Unbiased ell = 0 control (N = 20 at m = 26)
    ctrl_deep_rec = 0
    ctrl_bkz4_rec = 0
    ctrl_target_gh_sum = 0.0
    ctrl_deep_b0_gh_sum = 0.0
    ctrl_bkz4_b0_gh_sum = 0.0
    for _ in range(CTRL_TRIALS):
        d_sec = rng.randrange(1, r)
        Q = ec_mul_unreduced(d_sec, G, p)
        sigs = []
        while len(sigs) < CTRL_M:
            k_nonce = rng.randrange(1, r)
            h_msg = rng.randrange(1, r)
            sig = ecdsa_sign(d_sec, h_msg, k_nonce, G, r, p)
            if sig is None:
                continue
            if not ecdsa_verify(Q, h_msg, sig[0], sig[1], G, r, p):
                violations += 1
                continue
            total_sigs_verified += 1
            sigs.append((h_msg, sig[0], sig[1]))

        basis, W = build_centered_kannan_basis(sigs, ELL_CTRL, r)
        log_det, log_gh = lattice_log_det_and_gh(basis)
        mem_ok, target_gh = verify_target_and_gh_ratio(basis, sigs, d_sec, ELL_CTRL, W, r, log_gh)
        total_target_mem_checked += 1
        if mem_ok:
            total_target_mem_ok += 1
            ctrl_target_gh_sum += target_gh
        else:
            violations += 1
        det_exp = exact_basis_det_sq(basis)

        red_d, U_d, d_gso, lam_gso, ok_d, _, det_d = exact_de_weger_deeplll(basis, DELTA_NUM, DELTA_DEN)
        total_deeplll_runs += 1
        if ok_d:
            total_deeplll_postcond_ok += 1
        else:
            violations += 1
        if det_d == det_exp:
            total_det_checks_ok += 1
        else:
            violations += 1
        if verify_unimodular_product(U_d, basis, red_d):
            total_unimodular_ok += 1
        else:
            violations += 1

        red_b, U_b, _, _, ok_b, _, _, det_b = exact_bkz4_from_deeplll(
            red_d, U_d, d_gso, lam_gso, DELTA_NUM, DELTA_DEN, beta=BKZ_BETA
        )
        total_bkz4_runs += 1
        if ok_b:
            total_bkz4_postcond_ok += 1
        else:
            violations += 1
        if det_b == det_exp:
            total_det_checks_ok += 1
        else:
            violations += 1
        if verify_unimodular_product(U_b, basis, red_b):
            total_unimodular_ok += 1
        else:
            violations += 1

        _, b0_gh_d = hermite_and_gh_of_b0(red_d, log_det, log_gh)
        _, b0_gh_b = hermite_and_gh_of_b0(red_b, log_det, log_gh)
        ctrl_deep_b0_gh_sum += b0_gh_d
        ctrl_bkz4_b0_gh_sum += b0_gh_b

        cand_d, _ = recover_key_from_reduced(red_d, sigs, ELL_CTRL, CTRL_M, W, r, G, Q, p)
        cand_b, _ = recover_key_from_reduced(red_b, sigs, ELL_CTRL, CTRL_M, W, r, G, Q, p)
        if cand_d == d_sec:
            ctrl_deep_rec += 1
        if cand_b == d_sec:
            ctrl_bkz4_rec += 1

    ctrl_zero = (ctrl_deep_rec == 0 and ctrl_bkz4_rec == 0)
    delta_ge_10pp = (deltas_pp[24] >= 10.0 or deltas_pp[25] >= 10.0)
    hypothesis_supported = bool(delta_ge_10pp and ctrl_zero and violations == 0)
    verdict = "supports" if hypothesis_supported else "refutes"

    res.update({
        "ctrl_deeplll_recovered": ctrl_deep_rec,
        "ctrl_bkz4_recovered": ctrl_bkz4_rec,
        "ctrl_zero_recovery": ctrl_zero,
        "ctrl_mean_target_gh_ratio": round(ctrl_target_gh_sum / CTRL_TRIALS, 4),
        "ctrl_deeplll_mean_b0_gh_ratio": round(ctrl_deep_b0_gh_sum / CTRL_TRIALS, 4),
        "ctrl_bkz4_mean_b0_gh_ratio": round(ctrl_bkz4_b0_gh_sum / CTRL_TRIALS, 4),
        "m24_or_m25_delta_ge_10pp": delta_ge_10pp,
        "hypothesis_supported": hypothesis_supported,
        "verdict": verdict,
        "total_sigs_verified": total_sigs_verified,
        "total_deeplll_runs": total_deeplll_runs,
        "total_deeplll_postcond_ok": total_deeplll_postcond_ok,
        "total_bkz4_runs": total_bkz4_runs,
        "total_bkz4_postcond_ok": total_bkz4_postcond_ok,
        "total_unimodular_ok": total_unimodular_ok,
        "total_det_checks_ok": total_det_checks_ok,
        "total_target_mem_checked": total_target_mem_checked,
        "total_target_mem_ok": total_target_mem_ok,
        "total_recovered_verified": total_recovered_verified,
        "total_nonces_verified": total_nonces_verified,
        "violations": violations,
        "ok": (
            violations == 0
            and ctrl_zero
            and total_deeplll_postcond_ok == total_deeplll_runs
            and total_bkz4_postcond_ok == total_bkz4_runs
            and total_unimodular_ok == total_deeplll_runs + total_bkz4_runs
            and total_det_checks_ok == total_deeplll_runs + total_bkz4_runs
            and total_target_mem_ok == total_target_mem_checked
        ),
    })

    elapsed = time.perf_counter() - t0
    print(
        f"  Control (ell={ELL_CTRL}, m={CTRL_M}): DeepLLL={ctrl_deep_rec}/{CTRL_TRIALS}, "
        f"BKZ-4={ctrl_bkz4_rec}/{CTRL_TRIALS}, target||v||/GH={res['ctrl_mean_target_gh_ratio']:.3f}"
    )
    print(
        f"Postconditions: DeepLLL={total_deeplll_postcond_ok}/{total_deeplll_runs}, "
        f"BKZ-4={total_bkz4_postcond_ok}/{total_bkz4_runs}, "
        f"U*B=B'={total_unimodular_ok}/{total_deeplll_runs + total_bkz4_runs}, "
        f"det={total_det_checks_ok}/{total_deeplll_runs + total_bkz4_runs}, "
        f"target_mem={total_target_mem_ok}/{total_target_mem_checked}, sigs={total_sigs_verified}"
    )
    print(f"Verdict: {verdict} (m24_delta={deltas_pp[24]:+.2f}pp, m25_delta={deltas_pp[25]:+.2f}pp, m26_delta={deltas_pp[26]:+.2f}pp, violations={violations}, ok={res['ok']})")
    print(f"[verify_t9945_bkz4_vs_deeplll] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
