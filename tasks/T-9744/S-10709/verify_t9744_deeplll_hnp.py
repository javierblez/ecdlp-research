#!/usr/bin/env python3
r"""
T-9744 (D-06): Falsifiable test comparing exact-integer Deep-Insertion LLL
(DeepLLL, Schnorr-Euchner 1994, delta = 99/100) vs standard exact-integer LLL
(delta = 99/100) on 2-bit MSB ECDSA Hidden Number Problem (HNP) near the
information-theoretic floor m_0 = 24 on a certified 48-bit prime-order curve.

Architecture (zero floating-point trust):
  - Stage 1: Exact integer unimodular pre-reduction guided by float GSO
    (every update on B is strictly an exact integer row subtraction, swap, or
    cyclic deep-insertion permutation, preserving Z-span identically).
  - Stage 2: Exact integer Bareiss / de Weger LLL and DeepLLL (delta = 99/100)
    using exact Gram-determinant projections:
      C_0 = ||b_k||^2,   C_{i+1} = (d_{i+1} * C_i - lam[k][i]^2) // d[i],
    where C_i = d[i] * ||pi_i(b_k)||^2 is exact integer and deep-Lovasz is
    exactly `delta_den * C_i < delta_num * d[i + 1]`.
  - Independent exact integer postcondition audit on every reduced basis:
    verifies 100% of exact size-reduction (|2*lam[k][j]| <= d[j+1]), exact
    Lovasz (std LLL) and full deep-Lovasz (DeepLLL, all 0 <= i < k < n), and
    exact determinant preservation (d[n] unchanged).

Pure Python stdlib, deterministic seeding (SEED = 9744), strictly unreduced
scalar multiplication (NO k %= r), flat timing-free ECDLP_RESULT_JSON.
Scope: biased-nonce ECDSA HNP only; makes no general o(sqrt(r)) ECDLP claim.
"""

import json
import math
from operator import mul
import random
import sys
import time

SEED = 9744
TRIALS = 20
M_VALUES = (25, 27, 29, 31)
CTRL_M = 31
ELL = 2
DELTA_NUM = 99
DELTA_DEN = 100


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
    """Certify 48-bit prime-order curve E/F_p : y^2 = x^3 + 5 (p = 2^48 - 513)."""
    base = 1 << 48
    for c in range(1, 5000, 2):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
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
        if not orders:
            continue
        for b in range(1, 30):
            G = None
            for x in range(1, 200):
                yy = mod_sqrt((x * x * x + b) % p, p)
                if yy is not None and yy != 0:
                    G = (x, yy)
                    break
            if G is None:
                continue
            for r in orders:
                if ec_mul_unreduced(r, G, p) is None and ec_mul_unreduced(r - 1, G, p) == ec_neg(G, p):
                    assert 2 * r > p + 1 + 2 * math.isqrt(p)
                    return p, b, r, G
    raise RuntimeError("No 48-bit prime-order curve found")


# ---------------------------------------------------------------------------
# Exact integer vector helpers & Bareiss / de Weger GSO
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
    """Compute exact integer de Weger Gram-Schmidt determinants d and lam from start_row."""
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
                num = d[k + 1] * u - li[k] * lj[k]
                u = num // d[k]
            if j < i:
                li[j] = u
            else:
                d[i + 1] = u
    return d, lam


def fp_unimodular_prereduce(basis, delta_fp: float, deep: bool, max_ops: int = 6000):
    """
    Stage-1 exact-integer unimodular pre-reduction guided by float GSO.
    Supports both standard LLL (deep=False) and Schnorr-Euchner DeepLLL (deep=True).
    Every basis operation is strictly an exact integer unimodular row op or permutation.
    """
    n = len(basis)
    B = [list(row) for row in basis]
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
        return B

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
                    mk[k - 1] -= q
                    ml = mu[k - 1]
                    for j in range(k - 1):
                        mk[j] -= q * ml[j]
            mk_prev = mk[k - 1]
            if Bnorm[k] < (delta_fp - mk_prev * mk_prev) * Bnorm[k - 1]:
                B[k], B[k - 1] = B[k - 1], B[k]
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
                            mk[l] -= q
                            ml = mu[l]
                            for j in range(l):
                                mk[j] -= q * ml[j]
                if aborted:
                    break
                k += 1
        else:
            # Schnorr-Euchner DeepLLL: full size-reduce B[k] first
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
                        mk[l] -= q
                        ml = mu[l]
                        for j in range(l):
                            mk[j] -= q * ml[j]
            if aborted:
                break
            # Compute ||pi_i(B[k])||^2 from i = 0 .. k-1
            C = float(sum(map(mul, B[k], B[k])))
            if not isfinite(C):
                break
            inserted = False
            for i in range(k):
                if C < delta_fp * Bnorm[i]:
                    # Deep insertion of B[k] at index i = sequence of adjacent swaps j = k down to i+1
                    for j in range(k, i, -1):
                        B[j], B[j - 1] = B[j - 1], B[j]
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
    return B


def exact_verify_postconditions(B, delta_num: int, delta_den: int, deep: bool, d=None, lam=None):
    """
    Exact-integer verification of size-reduction, Lovasz (deep=False)
    or full deep-Lovasz (deep=True), returning (ok, det_sq).
    Zero floating-point operations anywhere.
    """
    n = len(B)
    if d is None or lam is None:
        d, lam = compute_de_weger_gso(B)
    for i in range(1, n + 1):
        if d[i] <= 0:
            return False, d[n]
    for k in range(1, n):
        lk = lam[k]
        # 1. Exact size-reduction: |2 * lam[k][j]| <= d[j + 1]
        for j in range(k):
            if 2 * abs(lk[j]) > d[j + 1]:
                return False, d[n]
        # 2. Exact Lovasz / deep-Lovasz
        if not deep:
            lk_prev = lk[k - 1]
            if delta_den * (d[k + 1] * d[k - 1] + lk_prev * lk_prev) < delta_num * d[k] * d[k]:
                return False, d[n]
        else:
            C = sum(map(mul, B[k], B[k]))  # C_0 = d[0] * ||pi_0(b_k)||^2
            for i in range(k):
                if delta_den * C < delta_num * d[i + 1]:
                    return False, d[n]
                num = d[i + 1] * C - lk[i] * lk[i]
                if num % d[i] != 0:
                    return False, d[n]
                C = num // d[i]
            # Final C_k must equal d[k + 1] identically!
            if C != d[k + 1]:
                return False, d[n]
    return True, d[n]


def exact_de_weger_lll(basis, delta_num: int, delta_den: int):
    """
    Two-stage exact-integer standard LLL (delta = delta_num / delta_den).
    Returns (B, ok, exact_swaps, det_sq).
    """
    B = fp_unimodular_prereduce(basis, delta_fp=0.992, deep=False)
    n = len(B)
    d, lam = compute_de_weger_gso(B)
    modified = False

    def size_reduce(k: int, l: int):
        nonlocal modified
        lk = lam[k]
        v = lk[l]
        dl1 = d[l + 1]
        if 2 * abs(v) > dl1:
            q = round_div(v, dl1)
            B[k] = sub_scaled(B[k], B[l], q)
            lk[l] = v - q * dl1
            ll = lam[l]
            for j in range(l):
                lk[j] -= q * ll[j]
            modified = True

    k = 1
    exact_swaps = 0
    while k < n:
        size_reduce(k, k - 1)
        lk_prev = lam[k][k - 1]
        if delta_den * (d[k + 1] * d[k - 1] + lk_prev * lk_prev) < delta_num * d[k] * d[k]:
            B[k], B[k - 1] = B[k - 1], B[k]
            lk = lam[k]
            lm = lam[k - 1]
            for j in range(k - 1):
                lk[j], lm[j] = lm[j], lk[j]
            dk_old = d[k]
            dk_new = (d[k + 1] * d[k - 1] + lk_prev * lk_prev) // dk_old
            dk1 = d[k + 1]
            for i in range(k + 1, n):
                li = lam[i]
                t = li[k]
                li[k] = (dk1 * li[k - 1] - lk_prev * t) // dk_old
                li[k - 1] = (dk_new * t + lk_prev * li[k]) // dk1
            d[k] = dk_new
            exact_swaps += 1
            modified = True
            k = k - 1 if k > 1 else 1
        else:
            for l in range(k - 2, -1, -1):
                size_reduce(k, l)
            k += 1

    if modified:
        ok, det_sq = exact_verify_postconditions(B, delta_num, delta_den, deep=False)
    else:
        ok, det_sq = exact_verify_postconditions(B, delta_num, delta_den, deep=False, d=d, lam=lam)
    return B, ok, exact_swaps, det_sq


def exact_de_weger_deeplll(basis, delta_num: int, delta_den: int):
    """
    Two-stage exact-integer Schnorr-Euchner DeepLLL (delta = delta_num / delta_den).
    Stage 1 runs float-guided exact unimodular LLL + DeepLLL pre-reduction;
    Stage 2 runs pure exact-integer DeepLLL using the exact Gram-determinant
    projection recursion C_{i+1} = (d[i+1]*C_i - lam[k][i]^2) // d[i] and exact
    deep-Lovasz check delta_den * C_i < delta_num * d[i+1].
    Termination is strictly guaranteed because every deep insertion decreases
    the integer LLL potential prod_{j=1}^{n-1} d[j] by at least factor delta < 1.
    Returns (B, ok, exact_insertions, det_sq).
    """
    B = fp_unimodular_prereduce(basis, delta_fp=0.992, deep=False)
    B = fp_unimodular_prereduce(B, delta_fp=0.9905, deep=True)
    n = len(B)
    d, lam = compute_de_weger_gso(B)
    modified = False

    def size_reduce(k: int, l: int):
        nonlocal modified
        lk = lam[k]
        v = lk[l]
        dl1 = d[l + 1]
        if 2 * abs(v) > dl1:
            q = round_div(v, dl1)
            B[k] = sub_scaled(B[k], B[l], q)
            lk[l] = v - q * dl1
            ll = lam[l]
            for j in range(l):
                lk[j] -= q * ll[j]
            modified = True

    k = 1
    exact_insertions = 0
    while k < n:
        for l in range(k - 1, -1, -1):
            size_reduce(k, l)
        lk = lam[k]
        C = sum(map(mul, B[k], B[k]))
        inserted = False
        for i in range(k):
            if delta_den * C < delta_num * d[i + 1]:
                v = B.pop(k)
                B.insert(i, v)
                compute_de_weger_gso(B, d=d, lam=lam, start_row=i)
                exact_insertions += 1
                modified = True
                k = i if i > 1 else 1
                inserted = True
                break
            num = d[i + 1] * C - lk[i] * lk[i]
            assert num % d[i] == 0
            C = num // d[i]
        if not inserted:
            k += 1

    if modified:
        ok, det_sq = exact_verify_postconditions(B, delta_num, delta_den, deep=True)
    else:
        ok, det_sq = exact_verify_postconditions(B, delta_num, delta_den, deep=True, d=d, lam=lam)
    return B, ok, exact_insertions, det_sq


# ---------------------------------------------------------------------------
# ECDSA signing, unreduced verification, Kannan HNP basis, recovery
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


def build_hnp_kannan_basis(sigs, ell: int, r: int):
    m = len(sigs)
    B_bound = r >> ell
    half_B = B_bound >> 1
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
        a_c = (a_i + half_B) % r
        basis[m][i] = S * t_i
        basis[m + 1][i] = -S * a_c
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
            # Verify all m implied nonces satisfy the ell-bit MSB bound 0 < k_i < floor(r / 2^ell)
            nonces_ok = True
            for h, r_sig, s_sig in sigs:
                k_rec = (pow(s_sig, -1, r) * (h + r_sig * cand)) % r
                if not (0 < k_rec < B_bound):
                    nonces_ok = False
                    break
            return cand, nonces_ok
    return None, True


def exact_basis_det_sq(basis) -> int:
    """Exact squared determinant of the upper-triangular Kannan HNP basis."""
    det = 1
    for i in range(len(basis)):
        det *= basis[i][i]
    return det * det


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    p, b, r, G = certify_48bit_curve()
    assert p.bit_length() == 48 and r.bit_length() == 48 and r > (1 << 47)

    print("T-9744: Exact-Integer DeepLLL (delta=99/100) vs Standard LLL (delta=99/100) on 2-Bit ECDSA HNP")
    print("=" * 94)
    print(f"Certified 48-bit curve: E/F_p: y^2=x^3+{b}, p={p} (2^48-{(1<<48)-p}), r={r} ({r.bit_length()}b), G={G}")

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
        "ell_bits": ELL,
        "trials_per_cell": TRIALS,
    }

    total_sigs_verified = 0
    total_lll_runs = 0
    total_lll_postcond_ok = 0
    total_deeplll_runs = 0
    total_deeplll_postcond_ok = 0
    total_det_checks_ok = 0
    total_recovered_verified = 0
    total_nonces_verified = 0

    B_bound = r >> ELL
    gains_pp = {}

    for m in M_VALUES:
        lll_rec = 0
        deep_rec = 0
        both_rec = 0
        deep_only = 0
        lll_only = 0
        lll_swaps_sum = 0
        deep_ins_sum = 0
        b1_ratio_sum = 0.0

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

            basis, W = build_hnp_kannan_basis(sigs, ELL, r)
            expected_det_sq = exact_basis_det_sq(basis)

            # Arm 1: Standard exact-integer LLL (delta = 99/100)
            red_lll, ok_lll, sw_lll, det_lll = exact_de_weger_lll(basis, DELTA_NUM, DELTA_DEN)
            total_lll_runs += 1
            lll_swaps_sum += sw_lll
            if ok_lll:
                total_lll_postcond_ok += 1
            else:
                violations += 1
            if det_lll == expected_det_sq:
                total_det_checks_ok += 1
            else:
                violations += 1

            # Arm 2: Exact-integer DeepLLL (delta = 99/100)
            red_deep, ok_deep, ins_deep, det_deep = exact_de_weger_deeplll(basis, DELTA_NUM, DELTA_DEN)
            total_deeplll_runs += 1
            deep_ins_sum += ins_deep
            if ok_deep:
                total_deeplll_postcond_ok += 1
            else:
                violations += 1
            if det_deep == expected_det_sq:
                total_det_checks_ok += 1
            else:
                violations += 1

            b1_lll = math.sqrt(sum(map(mul, red_lll[0], red_lll[0])))
            b1_deep = math.sqrt(sum(map(mul, red_deep[0], red_deep[0])))
            b1_ratio_sum += b1_deep / b1_lll

            cand_lll, nonces_lll = recover_key_from_reduced(red_lll, sigs, ELL, m, W, r, G, Q, p)
            cand_deep, nonces_deep = recover_key_from_reduced(red_deep, sigs, ELL, m, W, r, G, Q, p)

            got_lll = (cand_lll == d_sec)
            got_deep = (cand_deep == d_sec)
            if cand_lll is not None:
                if got_lll and nonces_lll:
                    total_recovered_verified += 1
                    total_nonces_verified += m
                else:
                    violations += 1
            if cand_deep is not None:
                if got_deep and nonces_deep:
                    total_recovered_verified += 1
                    total_nonces_verified += m
                else:
                    violations += 1

            if got_lll:
                lll_rec += 1
            if got_deep:
                deep_rec += 1
            if got_lll and got_deep:
                both_rec += 1
            elif got_deep and not got_lll:
                deep_only += 1
            elif got_lll and not got_deep:
                lll_only += 1

        rate_lll = round(100.0 * lll_rec / TRIALS, 2)
        rate_deep = round(100.0 * deep_rec / TRIALS, 2)
        gain_pp = round(rate_deep - rate_lll, 2)
        gains_pp[m] = gain_pp
        mean_b1_ratio = round(b1_ratio_sum / TRIALS, 4)

        res[f"m{m}_lll_recovered"] = lll_rec
        res[f"m{m}_deeplll_recovered"] = deep_rec
        res[f"m{m}_lll_rate_pct"] = rate_lll
        res[f"m{m}_deeplll_rate_pct"] = rate_deep
        res[f"m{m}_gain_pp"] = gain_pp
        res[f"m{m}_both_recovered"] = both_rec
        res[f"m{m}_deeplll_only"] = deep_only
        res[f"m{m}_lll_only"] = lll_only
        res[f"m{m}_mean_b1_ratio"] = mean_b1_ratio
        res[f"m{m}_mean_lll_exact_swaps"] = round(lll_swaps_sum / TRIALS, 2)
        res[f"m{m}_mean_deeplll_exact_ins"] = round(deep_ins_sum / TRIALS, 2)

        print(
            f"  m={m:2d} (dim={m+2:2d}): LLL={lll_rec:2d}/{TRIALS} ({rate_lll:5.1f}%) | "
            f"DeepLLL={deep_rec:2d}/{TRIALS} ({rate_deep:5.1f}%) | gain={gain_pp:+6.1f}pp "
            f"(deep_only={deep_only}, lll_only={lll_only}) | ||b1_deep||/||b1_lll||={mean_b1_ratio:.4f}"
        )

    # Unbiased ell = 0 control at m = CTRL_M (31)
    ctrl_lll_rec = 0
    ctrl_deep_rec = 0
    for _ in range(TRIALS):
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

        # Use the identical ell = 2 Kannan HNP basis construction on unbiased nonces
        basis, W = build_hnp_kannan_basis(sigs, ELL, r)
        expected_det_sq = exact_basis_det_sq(basis)

        red_lll, ok_lll, _, det_lll = exact_de_weger_lll(basis, DELTA_NUM, DELTA_DEN)
        total_lll_runs += 1
        if ok_lll:
            total_lll_postcond_ok += 1
        else:
            violations += 1
        if det_lll == expected_det_sq:
            total_det_checks_ok += 1
        else:
            violations += 1

        red_deep, ok_deep, _, det_deep = exact_de_weger_deeplll(basis, DELTA_NUM, DELTA_DEN)
        total_deeplll_runs += 1
        if ok_deep:
            total_deeplll_postcond_ok += 1
        else:
            violations += 1
        if det_deep == expected_det_sq:
            total_det_checks_ok += 1
        else:
            violations += 1

        cand_lll, _ = recover_key_from_reduced(red_lll, sigs, ELL, CTRL_M, W, r, G, Q, p)
        cand_deep, _ = recover_key_from_reduced(red_deep, sigs, ELL, CTRL_M, W, r, G, Q, p)
        if cand_lll == d_sec:
            ctrl_lll_rec += 1
        if cand_deep == d_sec:
            ctrl_deep_rec += 1

    # Evaluate pre-registered hypothesis: >= +15pp gain at BOTH m=25 and m=27 + 0% control
    both_m25_m27_ge_15pp = (gains_pp[25] >= 15.0 and gains_pp[27] >= 15.0)
    ctrl_zero = (ctrl_lll_rec == 0 and ctrl_deep_rec == 0)
    hypothesis_supported = bool(both_m25_m27_ge_15pp and ctrl_zero)

    res.update({
        "ctrl_m": CTRL_M,
        "ctrl_lll_recovered": ctrl_lll_rec,
        "ctrl_deeplll_recovered": ctrl_deep_rec,
        "ctrl_zero_recovery": ctrl_zero,
        "m25_gain_ge_15pp": gains_pp[25] >= 15.0,
        "m27_gain_ge_15pp": gains_pp[27] >= 15.0,
        "hypothesis_supported": hypothesis_supported,
        "verdict": "supports" if hypothesis_supported else "refutes",
        "total_sigs_verified": total_sigs_verified,
        "total_lll_runs": total_lll_runs,
        "total_lll_postcond_ok": total_lll_postcond_ok,
        "total_deeplll_runs": total_deeplll_runs,
        "total_deeplll_postcond_ok": total_deeplll_postcond_ok,
        "total_det_checks_ok": total_det_checks_ok,
        "total_recovered_verified": total_recovered_verified,
        "total_nonces_verified": total_nonces_verified,
        "violations": violations,
        "ok": (
            violations == 0
            and total_lll_postcond_ok == total_lll_runs
            and total_deeplll_postcond_ok == total_deeplll_runs
            and total_det_checks_ok == total_lll_runs + total_deeplll_runs
        ),
    })

    elapsed = time.perf_counter() - t0
    print(f"  Control (ell=0, m={CTRL_M}): LLL={ctrl_lll_rec}/{TRIALS}, DeepLLL={ctrl_deep_rec}/{TRIALS}")
    print(
        f"Postconditions: LLL={total_lll_postcond_ok}/{total_lll_runs}, "
        f"DeepLLL={total_deeplll_postcond_ok}/{total_deeplll_runs}, "
        f"det={total_det_checks_ok}/{total_lll_runs + total_deeplll_runs}, "
        f"sigs={total_sigs_verified}"
    )
    print(f"Verdict: {res['verdict']} (m25 gain={gains_pp[25]:+.1f}pp, m27 gain={gains_pp[27]:+.1f}pp, violations={violations}, ok={res['ok']})")
    print(f"[verify_t9744_deeplll_hnp] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
