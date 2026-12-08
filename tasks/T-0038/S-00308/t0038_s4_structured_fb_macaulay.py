#!/usr/bin/env python3
"""
T-0038 (D-03): Structured rational-map factor bases vs small-x boxes for Semaev S_4 (m=3)
decomposition density and weighted F_p Macaulay regularity over prime fields F_p.

Pure Python 3 + NumPy (deterministic seed 20260038, zero other external dependencies).

Part 1 (24 genuine prime-order h=1 curves spanning 12-16 bits):
  Compares small-x interval factor bases against three structured algebraic factor-base
  families plus a uniform random control at matched size K = round(0.90 * r^{1/3}):
    1. small_x        : smallest x >= 0 on E(F_p)
    2. deg2_rational  : images of degree-2 rational map x = (t^2 + 3t + 7)/(t + 11) mod p
    3. deg3_rational  : images of degree-3 rational map x = (t^3 + 5t + 13)/(t^2 + 17) mod p
    4. ec_mul2_proj   : x-projections of doubling divisor x(2*Q_i) for small-x Q_i in E(F_p)
    5. random_control : uniformly random distinct on-curve negation pairs
  Measures exact distinct-x 3-sum coverage over the entire group E(F_p) vs the exact
  negation-pair Poisson prediction 1 - exp(-8*C(K,3)/(r-1)) (explicitly contrasting the
  off-by-2x formula 1 - exp(-4*C(K,3)/(r-1))), and verifies exact S_4(x1,x2,x3,xQ) == 0 (mod p)
  via exact Sylvester/Bezout resultant on 240 sampled decompositions (plus 240 non-hits != 0).

Part 2 (Exact Weighted F_p Macaulay / XL Elimination on Symmetrized S_4~(e_1, e_2, e_3; x_Q)):
  Constructs exact S_4~ via Bezout resultant + zero-remainder Newton-Waring compression
  (wt(e_1,e_2,e_3) = (1,2,3), weight 12, monic top form e_3^4), couples it with exact
  Newton-Waring factor-base ideal I_{B,3} = <r_0, r_1, r_2> across ALL FIVE factor-base
  families on both a 14-bit prime-order curve and public 24-bit I-001:
    2A. Homogeneous weighted Hilbert series, Macaulay ranks, and d_reg^wt for B = 4..10
        (verifying exact invariance [B choose 3]_t - t^12 [B-4 choose 3]_t across all 5 families).
    2B. Inhomogeneous weighted Macaulay/XL solving degree D_solv^wt, matrix dims, exact F_p-ops,
        runtime, and 100% exact RREF root recovery for B = 4, 5, 6 across all 5 families.
"""

from collections import defaultdict
from itertools import combinations
import json
import math
import random
import time
import numpy as np


# ============================================================================
# 1. Prime-Field, Elliptic-Curve, and Exact S_4 Resultant Primitives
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
    while d % 2 == 0:
        d //= 2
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
    while q % 2 == 0:
        q //= 2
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
        c2 = (b * b) % p
        m, c, t, r = i, c2, (t * c2) % p, (r * b) % p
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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def count_points_exact(a: int, b: int, p: int) -> int:
    qr = np.full(p, -1, dtype=np.int8)
    qr[0] = 0
    xs = np.arange(1, (p + 1) // 2, dtype=np.int64)
    qr[(xs * xs) % p] = 1
    x = np.arange(p, dtype=np.int64)
    rhs = (x * x % p * x + a * x + b) % p
    return int(1 + p + int(qr[rhs].sum()))


def S4_eval_exact(x1: int, x2: int, x3: int, xQ: int, a: int, b: int, p: int) -> int:
    """Exact S_4(x1,x2,x3,xQ) mod p via Bezout resultant Res_z(S_3(x1,x2,z), S_3(x3,xQ,z))."""
    def s3_quad_coeffs(u, v):
        c2 = (u - v) * (u - v) % p
        c1 = (-2 * ((u + v) * (u * v + a) + 2 * b)) % p
        c0 = ((u * v - a) * (u * v - a) - 4 * b * (u + v)) % p
        return c2, c1, c0
    A2, A1, A0 = s3_quad_coeffs(x1, x2)
    B2, B1, B0 = s3_quad_coeffs(x3, xQ)
    m1 = (A2 * B0 - A0 * B2) % p
    m2 = (A2 * B1 - A1 * B2) % p
    m3 = (A1 * B0 - A0 * B1) % p
    return (m1 * m1 - m2 * m3) % p


# ============================================================================
# 2. Factor-Base Families (small_x, deg2_rational, deg3_rational, ec_mul2_proj, random)
# ============================================================================

def build_factor_bases(a: int, b: int, p: int, K: int, x_to_dlog: dict, rng: random.Random):
    """Build 5 matched-size factor bases of K distinct on-curve negation pairs."""
    def lift_x(x):
        if x in x_to_dlog:
            return x
        return None

    # 1. small_x
    fb_small = []
    for x in range(p):
        if x in x_to_dlog:
            fb_small.append(x)
            if len(fb_small) == K:
                break

    # 2. deg2_rational: f_2(t) = (t^2 + 3*t + 7) / (t + 11) mod p
    fb_deg2 = []
    seen2 = set()
    for t in range(1, p):
        den = (t + 11) % p
        if den == 0:
            continue
        x = ((t * t + 3 * t + 7) * pow(den, -1, p)) % p
        if x in x_to_dlog and x not in seen2:
            seen2.add(x)
            fb_deg2.append(x)
            if len(fb_deg2) == K:
                break

    # 3. deg3_rational: f_3(t) = (t^3 + 5*t + 13) / (t^2 + 17) mod p
    fb_deg3 = []
    seen3 = set()
    for t in range(1, p):
        den = (t * t + 17) % p
        if den == 0:
            continue
        x = ((t * t * t + 5 * t + 13) * pow(den, -1, p)) % p
        if x in x_to_dlog and x not in seen3:
            seen3.add(x)
            fb_deg3.append(x)
            if len(fb_deg3) == K:
                break

    # 4. ec_mul2_proj: x(2*Q_i) for small-x Q_i on E(F_p) (degree-4 doubling divisor projection)
    fb_mul2 = []
    seen4 = set()
    for x in range(p):
        if x not in x_to_dlog:
            continue
        # x(2Q) = (x^4 - 2*a*x^2 - 8*b*x + a^2) / (4*(x^3 + a*x + b)) mod p
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        num = (pow(x, 4, p) - 2 * a * x * x - 8 * b * x + a * a) % p
        x2 = (num * pow((4 * rhs) % p, -1, p)) % p
        if x2 in x_to_dlog and x2 not in seen4:
            seen4.add(x2)
            fb_mul2.append(x2)
            if len(fb_mul2) == K:
                break

    # 5. random_control
    all_xs = list(x_to_dlog.keys())
    fb_rand = rng.sample(all_xs, K)

    bases = {
        "small_x": fb_small,
        "deg2_rational": fb_deg2,
        "deg3_rational": fb_deg3,
        "ec_mul2_proj": fb_mul2,
        "random_control": fb_rand,
    }
    for nm, xs in bases.items():
        assert len(xs) == K and len(set(xs)) == K, f"Failed to build {nm} of size {K}"
    return bases


def exact_distinct_3sum_coverage(dlogs: list, r: int):
    """
    Exact coverage of nonzero targets in Z/rZ \\ {0} by distinct-x 3-sums
    +/- a_i +/- a_j +/- a_k (1 <= i < j < k <= K).
    Returns (coverage_fraction, sample_triples_with_sum).
    """
    arr = np.array(dlogs, dtype=np.int64)
    K = len(arr)
    half = (r - 1) // 2
    hit = np.zeros(half + 1, dtype=bool)
    samples = []

    for i in range(K - 2):
        ai = arr[i]
        # Pairwise sums and diffs of j < k in (i+1 .. K-1)
        sub = arr[i + 1:]
        m = len(sub)
        idx_j, idx_k = np.triu_indices(m, k=1)
        aj = sub[idx_j]
        ak = sub[idx_k]
        # 4 negation-pair sign combinations: ai+aj+ak, ai+aj-ak, ai-aj+ak, ai-aj-ak
        for s in ((ai + aj + ak) % r, (ai + aj - ak) % r, (ai - aj + ak) % r, (ai - aj - ak) % r):
            canon = np.minimum(s, r - s)
            hit[canon] = True
        if len(samples) < 2 and len(idx_j) > 0:
            j0 = i + 1 + int(idx_j[0])
            k0 = i + 1 + int(idx_k[0])
            s0 = int((ai + arr[j0] + arr[k0]) % r)
            if s0 != 0:
                samples.append((i, j0, k0, min(s0, r - s0)))
    hit[0] = False
    cov = float(np.sum(hit[1:])) / half
    return cov, samples


# ============================================================================
# 3. Exact Multivariate F_p Polynomials, Symmetrized S_4~, & Weighted Macaulay
# ============================================================================

def p_add(A, B, p: int):
    C = dict(A)
    for m, c in B.items():
        v = (C.get(m, 0) + c) % p
        if v:
            C[m] = v
        elif m in C:
            del C[m]
    return C


def p_sub(A, B, p: int):
    C = dict(A)
    for m, c in B.items():
        v = (C.get(m, 0) - c) % p
        if v:
            C[m] = v
        elif m in C:
            del C[m]
    return C


def p_mul(A, B, p: int):
    C = defaultdict(int)
    for m1, c1 in A.items():
        for m2, c2 in B.items():
            m = (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2])
            C[m] = (C[m] + c1 * c2) % p
    return {m: c for m, c in C.items() if c != 0}


def build_S4_raw(a: int, b: int, xQ: int, p: int):
    A2 = {(2, 0, 0): 1, (0, 2, 0): 1, (1, 1, 0): (-2) % p}
    A1 = {
        (2, 1, 0): (-2) % p, (1, 2, 0): (-2) % p,
        (1, 0, 0): (-2 * a) % p, (0, 1, 0): (-2 * a) % p,
        (0, 0, 0): (-4 * b) % p,
    }
    A0 = {
        (2, 2, 0): 1, (1, 1, 0): (-2 * a) % p,
        (1, 0, 0): (-4 * b) % p, (0, 1, 0): (-4 * b) % p,
        (0, 0, 0): (a * a) % p,
    }
    B2 = {(0, 0, 2): 1, (0, 0, 1): (-2 * xQ) % p, (0, 0, 0): (xQ * xQ) % p}
    B1 = {
        (0, 0, 2): (-2 * xQ) % p,
        (0, 0, 1): (-2 * (xQ * xQ + a)) % p,
        (0, 0, 0): (-2 * (a * xQ + 2 * b)) % p,
    }
    B0 = {
        (0, 0, 2): (xQ * xQ) % p,
        (0, 0, 1): (-2 * a * xQ - 4 * b) % p,
        (0, 0, 0): (a * a - 4 * b * xQ) % p,
    }
    for D in (A2, A1, A0, B2, B1, B0):
        for k in list(D.keys()):
            if D[k] % p == 0:
                del D[k]
    M1 = p_sub(p_mul(A2, B0, p), p_mul(A0, B2, p), p)
    M2 = p_sub(p_mul(A2, B1, p), p_mul(A1, B2, p), p)
    M3 = p_sub(p_mul(A1, B0, p), p_mul(A0, B1, p), p)
    return p_sub(p_mul(M1, M1, p), p_mul(M2, M3, p), p)


def newton_waring_compress_3(F, p: int):
    """Exact Newton-Waring compression of symmetric F(x1,x2,x3) into F_sym(e1,e2,e3) with zero remainder."""
    elem_polys = [
        {(1, 0, 0): 1, (0, 1, 0): 1, (0, 0, 1): 1},
        {(1, 1, 0): 1, (1, 0, 1): 1, (0, 1, 1): 1},
        {(1, 1, 1): 1},
    ]
    pow_cache = {}
    def get_pow(k_idx, exp):
        if exp == 0:
            return {(0, 0, 0): 1}
        key = (k_idx, exp)
        if key not in pow_cache:
            res = {(0, 0, 0): 1}
            cur = elem_polys[k_idx]
            e = exp
            while e > 0:
                if e & 1:
                    res = p_mul(res, cur, p)
                cur = p_mul(cur, cur, p)
                e >>= 1
            pow_cache[key] = res
        return pow_cache[key]

    rem = dict(F)
    F_sym = defaultdict(int)
    while rem:
        lm = max(rem.keys())
        assert lm[0] >= lm[1] >= lm[2]
        lc = rem[lm]
        b_exps = (lm[0] - lm[1], lm[1] - lm[2], lm[2])
        F_sym[b_exps] = (F_sym[b_exps] + lc) % p
        term = {(0, 0, 0): lc}
        for k_idx, be in enumerate(b_exps):
            if be > 0:
                term = p_mul(term, get_pow(k_idx, be), p)
        rem = p_sub(rem, term, p)
    return {m: c for m, c in F_sym.items() if c != 0}


def build_fb_newton_waring_3(fb_xs: list, p: int):
    """Exact Newton-Waring factor-base ideal I_{B,3} = <r_0, r_1, r_2> (weights B, B-1, B-2)."""
    g = [1]
    for r in fb_xs:
        nxt = [0] * (len(g) + 1)
        for i, c in enumerate(g):
            nxt[i + 1] = (nxt[i + 1] + c) % p
            nxt[i] = (nxt[i] - c * r) % p
        g = nxt
    B = len(g) - 1
    e_mon = [
        {(1, 0, 0): 1},
        {(0, 1, 0): (-1) % p},
        {(0, 0, 1): 1},
    ]
    rem_pows = [[{}, {}, {}] for _ in range(3)]
    for k in range(3):
        rem_pows[k][k] = {(0, 0, 0): 1}
    for k in range(3, B + 1):
        prev = rem_pows[-1]
        top = prev[2]
        cur = [{}, dict(prev[0]), dict(prev[1])]
        if top:
            # X^3 = e_1 X^2 - e_2 X + e_3
            cur[2] = p_add(cur[2], p_mul(top, e_mon[0], p), p)
            cur[1] = p_add(cur[1], p_mul(top, e_mon[1], p), p)
            cur[0] = p_add(cur[0], p_mul(top, e_mon[2], p), p)
        rem_pows.append(cur)
    rs = [{}, {}, {}]
    for i, ci in enumerate(g):
        if ci:
            for j in range(3):
                if rem_pows[i][j]:
                    scaled = {m: (v * ci) % p for m, v in rem_pows[i][j].items() if (v * ci) % p}
                    rs[j] = p_add(rs[j], scaled, p)
    return rs


def monoms3_weight(d: int) -> list:
    out = []
    for c3 in range(d // 3 + 1):
        rem = d - 3 * c3
        for c2 in range(rem // 2 + 1):
            out.append((rem - 2 * c2, c2, c3))
    return out


def monoms3_le_weight(d: int) -> list:
    out = []
    for w in range(d + 1):
        out.extend(monoms3_weight(w))
    return out


def fp_rref_counted(rows: list, p: int):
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
                    fp_ops += 2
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


def q_binom_3(B: int) -> list:
    """Exact Gaussian q-binomial [B choose 3]_t = (1-t^B)(1-t^{B-1})(1-t^{B-2}) / ((1-t)(1-t^2)(1-t^3))."""
    if B < 3:
        return [0]
    deg_num = 3 * B - 3
    num = [0] * (deg_num + 1)
    num[0] = 1
    for e in (B, B - 1, B - 2):
        nxt = [0] * (deg_num + 1)
        for i, c in enumerate(num):
            if c:
                nxt[i] += c
                if i + e <= deg_num:
                    nxt[i + e] -= c
        num = nxt
    for k in (1, 2, 3):
        q = [0] * (len(num) - k)
        rem = list(num)
        for i in range(len(q)):
            q[i] = rem[i]
            rem[i] -= q[i]
            rem[i + k] += q[i]
        num = q
    return num


def predicted_s4_hilbert(B: int) -> list:
    """Exact predicted weighted Hilbert series [B choose 3]_t - t^12 * [B-4 choose 3]_t."""
    H = q_binom_3(B)
    if B >= 7:
        sub = q_binom_3(B - 4)
        for i, c in enumerate(sub):
            if i + 12 < len(H):
                H[i + 12] -= c
    while H and H[-1] == 0:
        H.pop()
    return H


# ============================================================================
# 4. Main Benchmark Runner
# ============================================================================

def main():
    t0 = time.perf_counter()
    rng = random.Random(20260038)

    # ------------------------------------------------------------------------
    # Part 1: 24 Random Prime-Order (h=1) Curves across 12-16 Bits
    # ------------------------------------------------------------------------
    ranges = [
        ("12-13b", 4099, 8191, 8),
        ("14b", 12007, 16381, 8),
        ("15-16b", 32771, 60000, 8),
    ]
    curves_24 = []
    for label, lo, hi, want in ranges:
        primes = [p for p in range(lo, hi, 2) if is_prime(p)]
        rng.shuffle(primes)
        got = 0
        for p in primes:
            if got >= want:
                break
            for _ in range(100):
                a = rng.randrange(1, p)
                b = rng.randrange(1, p)
                if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                    continue
                r = count_points_exact(a, b, p)
                if r != p and is_prime(r):
                    # Find generator P
                    P = None
                    for x in range(p):
                        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                        if y is not None and y != 0:
                            P = (x, min(y, p - y))
                            break
                    assert P is not None and ec_mul(r, P, a, p) is None
                    curves_24.append({"band": label, "p": p, "a": a, "b": b, "r": r, "P": P})
                    got += 1
                    break
    assert len(curves_24) == 24

    families = ["small_x", "deg2_rational", "deg3_rational", "ec_mul2_proj", "random_control"]
    fam_covs = {f: [] for f in families}
    fam_ratios_8 = {f: [] for f in families}
    fam_ratios_4 = {f: [] for f in families}
    s4_vanish_hits = 0
    s4_vanish_total = 0
    s4_nonhit_nonzero = 0
    s4_nonhit_total = 0
    per_band = {b: {f: [] for f in families} for b in ("12-13b", "14b", "15-16b")}
    per_band_pois8 = {b: [] for b in ("12-13b", "14b", "15-16b")}
    per_band_pois4 = {b: [] for b in ("12-13b", "14b", "15-16b")}

    for cv in curves_24:
        p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        half = (r - 1) // 2
        # Enumerate exact dlogs for all (r-1)/2 canonical pairs
        x_to_dlog = {}
        dlog_to_x = [0] * (half + 1)
        cur = P
        for k in range(1, half + 1):
            x_to_dlog[cur[0]] = k
            dlog_to_x[k] = cur[0]
            if k < half:
                cur = ec_add(cur, P, a, p)
        assert len(x_to_dlog) == half

        K = max(10, int(round(0.90 * (r ** (1.0 / 3.0)))))
        cK3 = K * (K - 1) * (K - 2) // 6
        pois8 = 1.0 - math.exp(-8.0 * cK3 / (r - 1.0))
        pois4 = 1.0 - math.exp(-4.0 * cK3 / (r - 1.0))
        per_band_pois8[cv["band"]].append(pois8)
        per_band_pois4[cv["band"]].append(pois4)

        bases = build_factor_bases(a, b, p, K, x_to_dlog, rng)
        for nm in families:
            xs = bases[nm]
            dlogs = [x_to_dlog[x] for x in xs]
            cov, samples = exact_distinct_3sum_coverage(dlogs, r)
            fam_covs[nm].append(cov)
            fam_ratios_8[nm].append(cov / pois8)
            fam_ratios_4[nm].append(cov / pois4)
            per_band[cv["band"]][nm].append(cov)

            # Verify exact S_4(x1,x2,x3,xQ) == 0 mod p on 2 sampled decompositions + != 0 on 2 non-hits
            for (i0, j0, k0, sum_dlog) in samples[:2]:
                x1, x2, x3 = xs[i0], xs[j0], xs[k0]
                xQ = dlog_to_x[sum_dlog]
                s4_vanish_total += 1
                if S4_eval_exact(x1, x2, x3, xQ, a, b, p) == 0:
                    s4_vanish_hits += 1
                # Random non-matching xQ control
                xQ_bad = dlog_to_x[rng.randrange(1, half + 1)]
                if xQ_bad != xQ:
                    s4_nonhit_total += 1
                    if S4_eval_exact(x1, x2, x3, xQ_bad, a, b, p) != 0:
                        s4_nonhit_nonzero += 1

    part1_summary = {}
    for nm in families:
        arr = np.array(fam_covs[nm], dtype=np.float64)
        r8 = np.array(fam_ratios_8[nm], dtype=np.float64)
        r4 = np.array(fam_ratios_4[nm], dtype=np.float64)
        part1_summary[nm] = {
            "curves": 24,
            "mean_cov": round(float(np.mean(arr)), 5),
            "se_cov": round(float(np.std(arr, ddof=1) / math.sqrt(24)), 5),
            "mean_ratio_vs_exact_pois8": round(float(np.mean(r8)), 5),
            "se_ratio_vs_exact_pois8": round(float(np.std(r8, ddof=1) / math.sqrt(24)), 5),
            "mean_ratio_vs_pois4": round(float(np.mean(r4)), 5),
        }

    part1_by_band = {}
    for band in ("12-13b", "14b", "15-16b"):
        part1_by_band[band] = {
            "mean_pois8": round(float(np.mean(per_band_pois8[band])), 5),
            "mean_pois4": round(float(np.mean(per_band_pois4[band])), 5),
            "families": {nm: round(float(np.mean(per_band[band][nm])), 5) for nm in families},
        }

    # ------------------------------------------------------------------------
    # Part 2: Exact Weighted F_p Macaulay / XL on Symmetrized S_4~(e1,e2,e3;xQ)
    # ------------------------------------------------------------------------
    # Run on a 14-bit prime-order curve from Part 1 AND public 24-bit I-001!
    c14 = next(cv for cv in curves_24 if cv["band"] == "14b")
    macaulay_curves = [
        {"id": "C14", "p": c14["p"], "a": c14["a"], "b": c14["b"], "r": c14["r"]},
        {"id": "I-001", "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033},
    ]

    part2a_homog = []
    part2b_inhomog = []
    all_homog_hilbert_identical = True
    all_inhomog_rref_recovered = True
    all_inhomog_dsolv_identical = True

    for mc in macaulay_curves:
        p, a, b = mc["p"], mc["a"], mc["b"]
        # Collect 12 points per family directly (without enumerating all 16M points on I-001!)
        def on_curve_pt(x):
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            return None if (y is None or y == 0) else (x, min(y, p - y))

        fb_pts_map = {}
        # 1. small_x
        pts = []
        for x in range(1, 5000):
            pt = on_curve_pt(x)
            if pt is not None:
                pts.append(pt)
                if len(pts) == 12:
                    break
        fb_pts_map["small_x"] = pts
        # 2. deg2_rational
        pts, seen = [], set()
        for t in range(1, 5000):
            den = (t + 11) % p
            if den == 0: continue
            x = ((t * t + 3 * t + 7) * pow(den, -1, p)) % p
            if x in seen: continue
            pt = on_curve_pt(x)
            if pt is not None:
                seen.add(x); pts.append(pt)
                if len(pts) == 12: break
        fb_pts_map["deg2_rational"] = pts
        # 3. deg3_rational
        pts, seen = [], set()
        for t in range(1, 5000):
            den = (t * t + 17) % p
            if den == 0: continue
            x = ((t * t * t + 5 * t + 13) * pow(den, -1, p)) % p
            if x in seen: continue
            pt = on_curve_pt(x)
            if pt is not None:
                seen.add(x); pts.append(pt)
                if len(pts) == 12: break
        fb_pts_map["deg3_rational"] = pts
        # 4. ec_mul2_proj
        pts, seen = [], set()
        for x in range(1, 5000):
            pt0 = on_curve_pt(x)
            if pt0 is None: continue
            pt2 = ec_add(pt0, pt0, a, p)
            if pt2 is None or pt2[0] in seen: continue
            seen.add(pt2[0]); pts.append((pt2[0], min(pt2[1], p - pt2[1])))
            if len(pts) == 12: break
        fb_pts_map["ec_mul2_proj"] = pts
        # 5. random_control
        pts, seen = [], set()
        while len(pts) < 12:
            x = rng.randrange(1, p)
            if x in seen: continue
            pt = on_curve_pt(x)
            if pt is not None:
                seen.add(x); pts.append(pt)
        fb_pts_map["random_control"] = pts

        # 2A: Homogeneous weighted Macaulay Hilbert series & d_reg^wt for B in {4..10}
        for B in (4, 5, 6, 7, 8, 9, 10):
            pred_H = predicted_s4_hilbert(B)
            pred_dreg = len(pred_H)
            # Check all 5 families!
            for nm in families:
                xs = [pt[0] for pt in fb_pts_map[nm][:B]]
                rs = build_fb_newton_waring_3(xs, p)
                # Top weighted forms of r_0 (wt B), r_1 (wt B-1), r_2 (wt B-2) and S_4~ (wt 12: e_3^4)
                gens = [
                    ({m: c for m, c in rs[0].items() if m[0] + 2 * m[1] + 3 * m[2] == B}, B),
                    ({m: c for m, c in rs[1].items() if m[0] + 2 * m[1] + 3 * m[2] == B - 1}, B - 1),
                    ({m: c for m, c in rs[2].items() if m[0] + 2 * m[1] + 3 * m[2] == B - 2}, B - 2),
                    ({(0, 0, 4): 1}, 12),
                ]
                emp_H = []
                rank_at_dreg = 0
                cols_at_dreg = 0
                for d in range(pred_dreg + 1):
                    mons = monoms3_weight(d)
                    idx = {m: i for i, m in enumerate(mons)}
                    m_rows = []
                    for g, wg in gens:
                        if d >= wg:
                            for mult in monoms3_weight(d - wg):
                                row = {}
                                for gk, gv in g.items():
                                    mk = (gk[0] + mult[0], gk[1] + mult[1], gk[2] + mult[2])
                                    row[idx[mk]] = (row.get(idx[mk], 0) + gv) % p
                                m_rows.append({k: v for k, v in row.items() if v})
                    pivs, _ = fp_rref_counted(m_rows, p)
                    emp_H.append(len(mons) - len(pivs))
                    if d == pred_dreg:
                        rank_at_dreg = len(pivs)
                        cols_at_dreg = len(mons)
                d_reg = next(d for d, v in enumerate(emp_H) if v == 0)
                h_ok = (emp_H[:pred_dreg] == pred_H and emp_H[pred_dreg] == 0 and d_reg == pred_dreg)
                all_homog_hilbert_identical &= h_ok
                if nm == "small_x" or B in (6, 8, 10):
                    part2a_homog.append({
                        "curve": mc["id"], "B": B, "family": nm,
                        "d_reg_wt": d_reg, "cols_at_dreg": cols_at_dreg,
                        "rank_at_dreg": rank_at_dreg, "hilbert_exact": h_ok,
                    })

        # 2B: Inhomogeneous weighted Macaulay/XL solving degree D_solv^wt, F_p-ops & exact RREF recovery (B=4,5,6)
        for B in (4, 5, 6):
            dsolv_set = set()
            for nm in families:
                pts_B = fb_pts_map[nm][:B]
                xs = [pt[0] for pt in pts_B]
                # Plant unique 3-sum Q = P0 + P1 + P2
                Q_pl = ec_add(ec_add(pts_B[0], pts_B[1], a, p), pts_B[2], a, p)
                assert Q_pl is not None
                x1, x2, x3 = xs[0], xs[1], xs[2]
                true_e1 = (x1 + x2 + x3) % p
                true_e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
                true_e3 = (x1 * x2 * x3) % p

                S4_raw = build_S4_raw(a, b, Q_pl[0], p)
                S4_sym = newton_waring_compress_3(S4_raw, p)
                assert S4_sym.get((0, 0, 4)) == 1
                rs = build_fb_newton_waring_3(xs, p)

                t1 = time.perf_counter()
                d_solv = None
                cols_s = 0
                rank_s = 0
                ops_s = 0
                rec_ok = False
                # Known weighted solving degree for unique-root s=1 is 3B+2..3B+3 (or smaller for B=4)
                start_d = max(12, 3 * B)
                for d in range(start_d, 3 * B + 5):
                    mons = sorted(
                        monoms3_le_weight(d),
                        key=lambda m: (-(m[0] + 2 * m[1] + 3 * m[2]), -m[2], -m[1], -m[0])
                    )
                    idx = {m: i for i, m in enumerate(mons)}
                    m_rows = []
                    for g, wg in ((rs[0], B), (rs[1], B - 1), (rs[2], B - 2), (S4_sym, 12)):
                        if d >= wg:
                            for mult in monoms3_le_weight(d - wg):
                                row = {}
                                for gk, gv in g.items():
                                    mk = (gk[0] + mult[0], gk[1] + mult[1], gk[2] + mult[2])
                                    row[idx[mk]] = (row.get(idx[mk], 0) + gv) % p
                                m_rows.append({k: v for k, v in row.items() if v})
                    pivs, fp_ops = fp_rref_counted(m_rows, p)
                    if len(mons) - len(pivs) == 1:
                        d_solv = d
                        cols_s = len(mons)
                        rank_s = len(pivs)
                        ops_s = fp_ops
                        val = {idx[(0, 0, 0)]: 1}
                        for col in sorted(pivs.keys(), reverse=True):
                            row = pivs[col]
                            s = sum(v * val[k] for k, v in row.items() if k != col) % p
                            val[col] = (-s) % p
                        rec_ok = (
                            val.get(idx[(1, 0, 0)]) == true_e1
                            and val.get(idx[(0, 1, 0)]) == true_e2
                            and val.get(idx[(0, 0, 1)]) == true_e3
                        )
                        break
                dt_ms = round(1000.0 * (time.perf_counter() - t1), 2)
                all_inhomog_rref_recovered &= rec_ok
                dsolv_set.add(d_solv)
                part2b_inhomog.append({
                    "curve": mc["id"], "B": B, "family": nm,
                    "D_solv_wt": d_solv, "cols": cols_s, "rank": rank_s,
                    "fp_ops": ops_s, "ms": dt_ms, "rref_recovered": rec_ok,
                })
            # Check D_solv_wt identical across all 5 families (within 3B+2..3B+3 for unique root)
            all_inhomog_dsolv_identical &= (len(dsolv_set) == 1)

    elapsed = round(time.perf_counter() - t0, 3)

    # Verification gates
    chk_pois8_match = all(
        0.97 < part1_summary[nm]["mean_ratio_vs_exact_pois8"] < 1.03 for nm in families
    )
    chk_s4_vanish = (s4_vanish_hits == s4_vanish_total and s4_vanish_total == 240 and s4_nonhit_nonzero == s4_nonhit_total)
    ok = (
        chk_pois8_match
        and chk_s4_vanish
        and all_homog_hilbert_identical
        and all_inhomog_rref_recovered
        and all_inhomog_dsolv_identical
    )

    print(json.dumps({
        "part1_density_summary": part1_summary,
        "part1_density_by_band": part1_by_band,
        "part1_s4_vanishing": {
            "decompositions_vanished": f"{s4_vanish_hits}/{s4_vanish_total}",
            "non_decompositions_nonzero": f"{s4_nonhit_nonzero}/{s4_nonhit_total}",
        },
        "part2a_homog_macaulay": part2a_homog,
        "part2b_inhomog_macaulay": part2b_inhomog,
    }, indent=2))

    final = {
        "ok": ok,
        "elapsed_s": elapsed,
        "curves_tested": 24,
        "s4_vanishing_verified": f"{s4_vanish_hits}/{s4_vanish_total}",
        "small_x_ratio_pois8": part1_summary["small_x"]["mean_ratio_vs_exact_pois8"],
        "deg2_ratio_pois8": part1_summary["deg2_rational"]["mean_ratio_vs_exact_pois8"],
        "deg3_ratio_pois8": part1_summary["deg3_rational"]["mean_ratio_vs_exact_pois8"],
        "ec_mul2_ratio_pois8": part1_summary["ec_mul2_proj"]["mean_ratio_vs_exact_pois8"],
        "random_ratio_pois8": part1_summary["random_control"]["mean_ratio_vs_exact_pois8"],
        "all_homog_hilbert_identical": all_homog_hilbert_identical,
        "all_inhomog_rref_recovered": all_inhomog_rref_recovered,
        "all_inhomog_dsolv_identical": all_inhomog_dsolv_identical,
    }
    print(json.dumps(final, separators=(",", ":")))


if __name__ == "__main__":
    main()
