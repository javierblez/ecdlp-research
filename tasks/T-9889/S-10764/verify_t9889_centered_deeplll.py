#!/usr/bin/env python3
r"""
T-9889 (D-06): Falsifiable test comparing centered vs uncentered Kannan HNP
lattice bases under exact-integer Deep-Insertion LLL (Schnorr-Euchner DeepLLL,
delta = 99/100) on 2-bit MSB ECDSA HNP on a certified 48-bit prime-order curve.

Both arms use the identical exact-integer Bareiss/de Weger DeepLLL reducer
(zero floating-point trust) on the identical paired ECDSA datasets:
  - Centered arm   : a_c = (a_i + floor(B/2)) mod r, scale S = 2^(ell+1) = 8, W = r // 2
  - Uncentered arm : a_i (unshifted),                scale S = 2^ell     = 4, W = r // 2

Pure Python stdlib, deterministic seeding (SEED = 9889), strictly unreduced
scalar multiplication (NO k %= r), 100% exact deep-Lovasz + size-reduction +
determinant-invariance postconditions verified on every reduction, flat
timing-free ECDLP_RESULT_JSON on last stdout line.
Scope: biased-nonce ECDSA HNP only; makes no general o(sqrt(r)) ECDLP claim.
"""

import json
import math
from operator import mul
import random
import sys
import time

SEED = 9889
TRIALS = 20
M_VALUES = (25, 27, 29, 31)
CTRL_M = 31
ELL = 2
ELL_CTRL = 0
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
# Exact integer Bareiss / de Weger DeepLLL (delta = 99/100)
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


def fp_unimodular_prereduce(basis, delta_fp: float, deep: bool, max_ops: int = 6000):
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
            C = float(sum(map(mul, B[k], B[k])))
            if not isfinite(C):
                break
            inserted = False
            for i in range(k):
                if C < delta_fp * Bnorm[i]:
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


def exact_de_weger_deeplll(basis, delta_num: int, delta_den: int):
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
    exact_ins = 0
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
                exact_ins += 1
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
        ok, det_sq = exact_verify_deeplll(B, delta_num, delta_den)
    else:
        ok, det_sq = exact_verify_deeplll(B, delta_num, delta_den, d=d, lam=lam)
    return B, ok, exact_ins, det_sq


# ---------------------------------------------------------------------------
# ECDSA & Centered vs Uncentered Kannan HNP Basis Construction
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


def build_hnp_kannan_basis(sigs, ell: int, r: int, centered: bool):
    """
    Build exact-integer (m+2)-dim Kannan HNP basis for ell known zero MSB nonce bits:
      - centered=True : a_c = (a_i + floor(B/2)) mod r, S = 2^(ell + 1) = 8, W = r // 2
      - centered=False: a_i (unshifted),                S = 2^ell       = 4, W = r // 2
    """
    m = len(sigs)
    B_bound = r >> ell
    shift = (B_bound >> 1) if centered else 0
    S = (1 << (ell + 1)) if centered else (1 << ell)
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


def verify_target_and_gh_ratio(basis, sigs, d_sec: int, ell: int, W: int, r: int, centered: bool):
    """
    Construct the exact integer combination u = (-q_0, ..., -q_{m-1}, d_sec, 1)
    and verify u * basis == v_target coordinate-by-coordinate, proving v_target
    lies strictly in the lattice for BOTH centered and uncentered arms.
    Returns (membership_ok, ||v_target||_2 / exact_GH(Lambda)).
    """
    m = len(sigs)
    dim = m + 2
    B_bound = r >> ell
    shift = (B_bound >> 1) if centered else 0
    S = (1 << (ell + 1)) if centered else (1 << ell)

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

    # Verify u * basis == v_target exactly
    for j in range(m):
        val = (-q_list[j]) * basis[j][j] + d_sec * basis[m][j] + basis[m + 1][j]
        if val != v_target[j]:
            return False, 0.0
    if d_sec * basis[m][m] != v_target[m] or basis[m + 1][m + 1] != v_target[m + 1]:
        return False, 0.0

    # Exact Gamma-function Gaussian Heuristic:
    # GH(Lambda) = Gamma(dim/2 + 1)^(1/dim) / sqrt(pi) * det(Lambda)^(1/dim)
    log_det = 0.0
    for i in range(dim):
        log_det += math.log(abs(basis[i][i]))
    log_gh = (math.lgamma(0.5 * dim + 1.0) + log_det) / dim - 0.5 * math.log(math.pi)
    norm_sq = sum(x * x for x in v_target)
    ratio = math.exp(0.5 * math.log(norm_sq) - log_gh)
    return True, ratio


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    p, b, r, G = certify_48bit_curve()
    assert p.bit_length() == 48 and r.bit_length() == 48 and r > (1 << 47)

    print("T-9889: Centered vs Uncentered Kannan HNP Basis under Exact-Integer DeepLLL (delta=99/100)")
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
    total_cen_runs = 0
    total_cen_postcond_ok = 0
    total_unc_runs = 0
    total_unc_postcond_ok = 0
    total_det_checks_ok = 0
    total_target_membership_ok = 0
    total_target_membership_checked = 0
    total_recovered_verified = 0
    total_nonces_verified = 0

    B_bound = r >> ELL
    gains_pp = {}

    for m in M_VALUES:
        cen_rec = 0
        unc_rec = 0
        both_rec = 0
        cen_only = 0
        unc_only = 0
        cen_gh_sum = 0.0
        unc_gh_sum = 0.0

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

            # Arm 1: Centered Kannan basis (a_c = a_i + B/2, S = 8)
            basis_c, W_c = build_hnp_kannan_basis(sigs, ELL, r, centered=True)
            mem_c, gh_c = verify_target_and_gh_ratio(basis_c, sigs, d_sec, ELL, W_c, r, centered=True)
            total_target_membership_checked += 1
            if mem_c:
                total_target_membership_ok += 1
                cen_gh_sum += gh_c
            else:
                violations += 1
            det_c_exp = exact_basis_det_sq(basis_c)
            red_c, ok_c, _, det_c = exact_de_weger_deeplll(basis_c, DELTA_NUM, DELTA_DEN)
            total_cen_runs += 1
            if ok_c:
                total_cen_postcond_ok += 1
            else:
                violations += 1
            if det_c == det_c_exp:
                total_det_checks_ok += 1
            else:
                violations += 1

            # Arm 2: Uncentered Kannan basis (a_i, S = 4)
            basis_u, W_u = build_hnp_kannan_basis(sigs, ELL, r, centered=False)
            mem_u, gh_u = verify_target_and_gh_ratio(basis_u, sigs, d_sec, ELL, W_u, r, centered=False)
            total_target_membership_checked += 1
            if mem_u:
                total_target_membership_ok += 1
                unc_gh_sum += gh_u
            else:
                violations += 1
            det_u_exp = exact_basis_det_sq(basis_u)
            red_u, ok_u, _, det_u = exact_de_weger_deeplll(basis_u, DELTA_NUM, DELTA_DEN)
            total_unc_runs += 1
            if ok_u:
                total_unc_postcond_ok += 1
            else:
                violations += 1
            if det_u == det_u_exp:
                total_det_checks_ok += 1
            else:
                violations += 1

            cand_c, nonces_c = recover_key_from_reduced(red_c, sigs, ELL, m, W_c, r, G, Q, p)
            cand_u, nonces_u = recover_key_from_reduced(red_u, sigs, ELL, m, W_u, r, G, Q, p)

            got_c = (cand_c == d_sec)
            got_u = (cand_u == d_sec)
            if cand_c is not None:
                if got_c and nonces_c:
                    total_recovered_verified += 1
                    total_nonces_verified += m
                else:
                    violations += 1
            if cand_u is not None:
                if got_u and nonces_u:
                    total_recovered_verified += 1
                    total_nonces_verified += m
                else:
                    violations += 1

            if got_c:
                cen_rec += 1
            if got_u:
                unc_rec += 1
            if got_c and got_u:
                both_rec += 1
            elif got_c and not got_u:
                cen_only += 1
            elif got_u and not got_c:
                unc_only += 1

        rate_c = round(100.0 * cen_rec / TRIALS, 2)
        rate_u = round(100.0 * unc_rec / TRIALS, 2)
        gain_pp = round(rate_c - rate_u, 2)
        gains_pp[m] = gain_pp
        mean_gh_c = round(cen_gh_sum / TRIALS, 4)
        mean_gh_u = round(unc_gh_sum / TRIALS, 4)

        res[f"m{m}_centered_recovered"] = cen_rec
        res[f"m{m}_uncentered_recovered"] = unc_rec
        res[f"m{m}_centered_rate_pct"] = rate_c
        res[f"m{m}_uncentered_rate_pct"] = rate_u
        res[f"m{m}_gain_pp"] = gain_pp
        res[f"m{m}_both_recovered"] = both_rec
        res[f"m{m}_centered_only"] = cen_only
        res[f"m{m}_uncentered_only"] = unc_only
        res[f"m{m}_centered_mean_gh_ratio"] = mean_gh_c
        res[f"m{m}_uncentered_mean_gh_ratio"] = mean_gh_u

        print(
            f"  m={m:2d} (dim={m+2:2d}): Uncentered={unc_rec:2d}/{TRIALS} ({rate_u:5.1f}%, ||v||/GH={mean_gh_u:.3f}) | "
            f"Centered={cen_rec:2d}/{TRIALS} ({rate_c:5.1f}%, ||v||/GH={mean_gh_c:.3f}) | gain={gain_pp:+6.1f}pp "
            f"(cen_only={cen_only}, unc_only={unc_only})"
        )

    # Unbiased ell = ELL_CTRL (0) control at m = CTRL_M (31)
    ctrl_cen_rec = 0
    ctrl_unc_rec = 0
    ctrl_cen_gh_sum = 0.0
    ctrl_unc_gh_sum = 0.0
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

        basis_c, W_c = build_hnp_kannan_basis(sigs, ELL_CTRL, r, centered=True)
        mem_c, gh_c = verify_target_and_gh_ratio(basis_c, sigs, d_sec, ELL_CTRL, W_c, r, centered=True)
        total_target_membership_checked += 1
        if mem_c:
            total_target_membership_ok += 1
            ctrl_cen_gh_sum += gh_c
        else:
            violations += 1
        det_c_exp = exact_basis_det_sq(basis_c)
        red_c, ok_c, _, det_c = exact_de_weger_deeplll(basis_c, DELTA_NUM, DELTA_DEN)
        total_cen_runs += 1
        if ok_c:
            total_cen_postcond_ok += 1
        else:
            violations += 1
        if det_c == det_c_exp:
            total_det_checks_ok += 1
        else:
            violations += 1

        basis_u, W_u = build_hnp_kannan_basis(sigs, ELL_CTRL, r, centered=False)
        mem_u, gh_u = verify_target_and_gh_ratio(basis_u, sigs, d_sec, ELL_CTRL, W_u, r, centered=False)
        total_target_membership_checked += 1
        if mem_u:
            total_target_membership_ok += 1
            ctrl_unc_gh_sum += gh_u
        else:
            violations += 1
        det_u_exp = exact_basis_det_sq(basis_u)
        red_u, ok_u, _, det_u = exact_de_weger_deeplll(basis_u, DELTA_NUM, DELTA_DEN)
        total_unc_runs += 1
        if ok_u:
            total_unc_postcond_ok += 1
        else:
            violations += 1
        if det_u == det_u_exp:
            total_det_checks_ok += 1
        else:
            violations += 1

        cand_c, _ = recover_key_from_reduced(red_c, sigs, ELL_CTRL, CTRL_M, W_c, r, G, Q, p)
        cand_u, _ = recover_key_from_reduced(red_u, sigs, ELL_CTRL, CTRL_M, W_u, r, G, Q, p)
        if cand_c == d_sec:
            ctrl_cen_rec += 1
        if cand_u == d_sec:
            ctrl_unc_rec += 1

    # Positive pipeline sanity check on the identical uncentered code path at ell=3, m=29
    sanity_trials = 5
    sanity_ell = 3
    sanity_m = 29
    sanity_B = r >> sanity_ell
    unc_sanity_rec = 0
    unc_sanity_gh_sum = 0.0
    for _ in range(sanity_trials):
        d_sec = rng.randrange(1, r)
        Q = ec_mul_unreduced(d_sec, G, p)
        sigs = []
        while len(sigs) < sanity_m:
            k_nonce = rng.randrange(1, sanity_B)
            h_msg = rng.randrange(1, r)
            sig = ecdsa_sign(d_sec, h_msg, k_nonce, G, r, p)
            if sig is None:
                continue
            if not ecdsa_verify(Q, h_msg, sig[0], sig[1], G, r, p):
                violations += 1
                continue
            total_sigs_verified += 1
            sigs.append((h_msg, sig[0], sig[1]))

        basis_u, W_u = build_hnp_kannan_basis(sigs, sanity_ell, r, centered=False)
        mem_u, gh_u = verify_target_and_gh_ratio(basis_u, sigs, d_sec, sanity_ell, W_u, r, centered=False)
        total_target_membership_checked += 1
        if mem_u:
            total_target_membership_ok += 1
            unc_sanity_gh_sum += gh_u
        else:
            violations += 1
        det_u_exp = exact_basis_det_sq(basis_u)
        red_u, ok_u, _, det_u = exact_de_weger_deeplll(basis_u, DELTA_NUM, DELTA_DEN)
        total_unc_runs += 1
        if ok_u:
            total_unc_postcond_ok += 1
        else:
            violations += 1
        if det_u == det_u_exp:
            total_det_checks_ok += 1
        else:
            violations += 1

        cand_u, nonces_u = recover_key_from_reduced(red_u, sigs, sanity_ell, sanity_m, W_u, r, G, Q, p)
        if cand_u is not None:
            if cand_u == d_sec and nonces_u:
                unc_sanity_rec += 1
                total_recovered_verified += 1
                total_nonces_verified += sanity_m
            else:
                violations += 1

    both_m27_m29_ge_25pp = (gains_pp[27] >= 25.0 and gains_pp[29] >= 25.0)
    ctrl_zero = (ctrl_cen_rec == 0 and ctrl_unc_rec == 0)
    hypothesis_supported = bool(both_m27_m29_ge_25pp and ctrl_zero)

    res.update({
        "ctrl_ell": ELL_CTRL,
        "ctrl_m": CTRL_M,
        "ctrl_centered_recovered": ctrl_cen_rec,
        "ctrl_uncentered_recovered": ctrl_unc_rec,
        "ctrl_centered_mean_gh_ratio": round(ctrl_cen_gh_sum / TRIALS, 4),
        "ctrl_uncentered_mean_gh_ratio": round(ctrl_unc_gh_sum / TRIALS, 4),
        "ctrl_zero_recovery": ctrl_zero,
        "unc_sanity_ell3_m29_trials": sanity_trials,
        "unc_sanity_ell3_m29_recovered": unc_sanity_rec,
        "unc_sanity_ell3_m29_mean_gh_ratio": round(unc_sanity_gh_sum / sanity_trials, 4),
        "m27_gain_ge_25pp": gains_pp[27] >= 25.0,
        "m29_gain_ge_25pp": gains_pp[29] >= 25.0,
        "hypothesis_supported": hypothesis_supported,
        "verdict": "supports" if hypothesis_supported else "refutes",
        "total_sigs_verified": total_sigs_verified,
        "total_centered_runs": total_cen_runs,
        "total_centered_postcond_ok": total_cen_postcond_ok,
        "total_uncentered_runs": total_unc_runs,
        "total_uncentered_postcond_ok": total_unc_postcond_ok,
        "total_det_checks_ok": total_det_checks_ok,
        "total_target_membership_checked": total_target_membership_checked,
        "total_target_membership_ok": total_target_membership_ok,
        "total_recovered_verified": total_recovered_verified,
        "total_nonces_verified": total_nonces_verified,
        "violations": violations,
        "ok": (
            violations == 0
            and total_cen_postcond_ok == total_cen_runs
            and total_unc_postcond_ok == total_unc_runs
            and total_det_checks_ok == total_cen_runs + total_unc_runs
            and total_target_membership_ok == total_target_membership_checked
            and unc_sanity_rec == sanity_trials
        ),
    })

    elapsed = time.perf_counter() - t0
    print(
        f"  Control (ell={ELL_CTRL}, m={CTRL_M}): Uncentered={ctrl_unc_rec}/{TRIALS} "
        f"(||v||/GH={res['ctrl_uncentered_mean_gh_ratio']:.3f}), Centered={ctrl_cen_rec}/{TRIALS} "
        f"(||v||/GH={res['ctrl_centered_mean_gh_ratio']:.3f})"
    )
    print(
        f"  Uncentered positive sanity (ell=3, m={sanity_m}): {unc_sanity_rec}/{sanity_trials} "
        f"(||v||/GH={res['unc_sanity_ell3_m29_mean_gh_ratio']:.3f})"
    )
    print(
        f"Postconditions: Centered={total_cen_postcond_ok}/{total_cen_runs}, "
        f"Uncentered={total_unc_postcond_ok}/{total_unc_runs}, "
        f"det={total_det_checks_ok}/{total_cen_runs + total_unc_runs}, "
        f"target_mem={total_target_membership_ok}/{total_target_membership_checked}, "
        f"sigs={total_sigs_verified}"
    )
    print(f"Verdict: {res['verdict']} (m27 gain={gains_pp[27]:+.1f}pp, m29 gain={gains_pp[29]:+.1f}pp, violations={violations}, ok={res['ok']})")
    print(f"[verify_t9889_centered_deeplll] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
