#!/usr/bin/env python3
"""
Reproducible experiment for T-0076 (D-01):
Automorphism equivalence classes (mu_4 on j=1728 and mu_6/GLV on j=0) vs general j!=0,1728 (G_2)
in strictly stateless Montgomery-batched vOW distinguished-point Pollard rho across 20-34 bits.

Pure Python 3 standard library. Deterministic seed (20260076).
Final stdout line is compact JSON matching reproduce.expected.
"""

import json
import math
import random
import time
from collections import Counter


# ============================================================================
# 0. Prime-Field, Elliptic-Curve, Cornacchia, and Montgomery Batch Inversion
# ============================================================================

def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def batch_ec_add(Ps: list, Qs: list, a: int, p: int) -> list:
    """
    Exact Montgomery batch-inverted affine EC addition for M pairs (Ps[i], Qs[i]).
    Uses 1 modular inversion per batch of M additions (handling edge cases exactly).
    """
    m = len(Ps)
    out = [None] * m
    dens = []
    idxs = []
    nums = []
    for i in range(m):
        P = Ps[i]
        Q = Qs[i]
        if P is None:
            out[i] = Q
            continue
        if Q is None:
            out[i] = P
            continue
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                out[i] = None
            else:
                idxs.append(i)
                nums.append((3 * x1 * x1 + a) % p)
                dens.append((2 * y1) % p)
        else:
            idxs.append(i)
            nums.append((y2 - y1) % p)
            dens.append((x2 - x1) % p)

    k = len(idxs)
    if k == 0:
        return out
    # Montgomery trick: prefix products
    pref = [1] * k
    acc = 1
    for j in range(k):
        pref[j] = acc
        acc = (acc * dens[j]) % p
    inv_all = pow(acc, p - 2, p)
    for j in range(k - 1, -1, -1):
        inv_d = (inv_all * pref[j]) % p
        inv_all = (inv_all * dens[j]) % p
        i = idxs[j]
        x1, y1 = Ps[i]
        x2, _ = Qs[i]
        lam = (nums[j] * inv_d) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        out[i] = (x3, y3)
    return out


# ============================================================================
# 1. Curve Family Generators (20-34 Bits): j=1728 (mu_4), j=0 (mu_6), general (G_2)
# ============================================================================

def cornacchia_1(p: int):
    """Solve p = A^2 + B^2 for p = 1 mod 4, returning (A_odd, B_even)."""
    r0 = tonelli_shanks(-1, p)
    a, b = p, r0
    lim = math.isqrt(p)
    while b > lim:
        a, b = b, a % b
    c = math.isqrt(p - b * b)
    assert b * b + c * c == p
    return (b, c) if (b % 2 == 1) else (c, b)


def cornacchia_3(p: int):
    """Solve 4p = A^2 + 3*B^2 for p = 1 mod 3."""
    r0 = tonelli_shanks(-3, p)
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    c = math.isqrt((4 * p - b * b) // 3)
    assert b * b + 3 * c * c == 4 * p
    return b, c


def generate_j1728_curve(bits: int) -> dict:
    """
    Generate j=1728 curve y^2 = x^3 + a*x (p = 1 mod 4) with MINIMAL cofactor h = 2
    (#E(F_p) = 2*r with r prime, r = 1 mod 4; cofactor h=1 is impossible because (0,0) in E[2](F_p)).
    On the prime-order-r subgroup G_r = [2]E(F_p), psi(x, y) = (-x, i*y) = [lambda](x, y) has exact order 4.
    """
    start = (1 << (bits - 1)) + 13579
    p = start + ((1 - start % 4) % 4)
    while True:
        if is_probable_prime(p):
            A, B = cornacchia_1(p)
            # Only t = +-2B yields #E = p + 1 - t = 2 mod 4 (cofactor h = 2)
            r_cands = []
            for s in (1, -1):
                order = p + 1 - 2 * s * B
                if order % 4 == 2:
                    r = order // 2
                    if is_probable_prime(r) and r != p and r % 4 == 1:
                        r_cands.append((order, r))
            if r_cands:
                # Find a with -a non-square mod p matching one of the h=2 orders
                for a_val in range(1, 80):
                    if pow((-a_val) % p, (p - 1) // 2, p) != p - 1:
                        continue
                    # Pick a point and double it to land in the prime-order-r subgroup
                    P0 = None
                    for x in range(1, 200):
                        y = tonelli_shanks((x * x * x + a_val * x) % p, p)
                        if y is not None and y != 0:
                            P0 = (x, y)
                            break
                    if P0 is None:
                        continue
                    P = ec_add(P0, P0, a_val, p)
                    if P is None:
                        continue
                    matches = [(ord_e, r) for (ord_e, r) in r_cands if ec_mul(r, P, a_val, p) is None]
                    if len(matches) == 1:
                        ord_e, r = matches[0]
                        i_p = min(tonelli_shanks(-1, p), p - tonelli_shanks(-1, p))
                        i_r = tonelli_shanks(-1, r)
                        psi_P = ((-P[0]) % p, (i_p * P[1]) % p)
                        lam = i_r if ec_mul(i_r, P, a_val, p) == psi_P else (r - i_r)
                        assert ec_mul(lam, P, a_val, p) == psi_P
                        assert (lam * lam + 1) % r == 0
                        return {
                            "family": "j1728_mu4", "bits": bits, "p": p, "a": a_val, "b": 0,
                            "h": 2, "order_E": ord_e, "r": r, "P": P,
                            "aut_ord": 4, "i_p": i_p, "lam": lam,
                        }
        p += 4


def generate_j0_curve(bits: int) -> dict:
    """
    Generate prime-order (h = 1) j=0 secp256k1-type curve y^2 = x^3 + 7 (p = 7 mod 12, r = 1 mod 3).
    Automorphism phi(x, y) = (beta*x, y) = [lambda](x, y) generates mu_6 = <-phi> of exact order 6.
    """
    start = (1 << (bits - 1)) + 24681
    p = start + ((7 - start % 12) % 12)
    while True:
        if is_probable_prime(p):
            A, B = cornacchia_3(p)
            cands = set()
            for s in (1, -1):
                cands.add(p + 1 - s * A)
                if (A + 3 * B) % 2 == 0:
                    cands.add(p + 1 - s * ((A + 3 * B) // 2))
                if (A - 3 * B) % 2 == 0:
                    cands.add(p + 1 - s * ((A - 3 * B) // 2))
            P = None
            for x in range(1, 200):
                y = tonelli_shanks((x * x * x + 7) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is not None:
                matches = [r for r in cands if r > 0 and ec_mul(r, P, 0, p) is None]
                if len(matches) == 1 and is_probable_prime(matches[0]) and matches[0] != p and matches[0] % 3 == 1:
                    r = matches[0]
                    sqp = tonelli_shanks(-3, p)
                    beta = min(((-1 + sqp) * pow(2, p - 2, p)) % p, ((-1 - sqp) * pow(2, p - 2, p)) % p)
                    sqr = tonelli_shanks(-3, r)
                    lams = [((-1 + sqr) * pow(2, r - 2, r)) % r, ((-1 - sqr) * pow(2, r - 2, r)) % r]
                    phi_P = ((beta * P[0]) % p, P[1])
                    lam = next(lv for lv in lams if ec_mul(lv, P, 0, p) == phi_P)
                    assert (lam * lam + lam + 1) % r == 0
                    return {
                        "family": "j0_mu6", "bits": bits, "p": p, "a": 0, "b": 7,
                        "h": 1, "order_E": r, "r": r, "P": P,
                        "aut_ord": 6, "beta": beta, "beta2": (beta * beta) % p,
                        "lam": lam, "lam2": (lam * lam) % r,
                    }
        p += 12


def get_general_curve(bits: int) -> dict:
    """
    Hasse-verified prime-order (h = 1) general curves with j != 0, 1728 (|Aut(E)| = 2).
    Includes public 24-bit I-001; exact prime order proved unconditionally via [r]P == O & Hasse bound.
    """
    specs = {
        20: (558863, 3, 17, 559639, (2, 471714)),
        24: (16417519, 10228913, 11336049, 16411033, (4, 15284266)),  # I-001 (verified prime order)
        28: (134252303, 3, 158, 134241971, (1, 23746049)),
        30: (536871953, 3, 29, 536851439, None),
        32: (2147518223, 3, 17, 2147596097, (2, 342300709)),
        34: (8589969161, 3, 23, 8589933397, (2, 7814249862)),
    }
    if bits == 30:
        # Dynamically find 30-bit general prime-order curve if needed (fast BSGS check below)
        p = (1 << 29) + 12345
        if p % 2 == 0:
            p += 1
        while not is_probable_prime(p):
            p += 2
        for b in range(1, 200):
            a = 3
            if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                continue
            for x in range(1, 100):
                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            # Fast BSGS for order in Hasse interval
            W = 2 * math.isqrt(p) + 2
            m = math.isqrt(W) + 1
            baby = {}
            cur = P
            for j in range(1, m + 1):
                if cur is None:
                    break
                if cur[0] not in baby:
                    baby[cur[0]] = (j, cur[1])
                cur = ec_add(cur, P, a, p)
            Q0 = ec_mul(p + 1, P, a, p)
            step = ec_mul(2 * m, P, a, p)
            neg_step = (step[0], (-step[1]) % p)
            kmax = (W // (2 * m)) + 2
            cp, cm = Q0, Q0
            found_r = None
            for k in range(kmax + 1):
                for sgn, pt in ((1, cp), (-1, cm)):
                    if k == 0 and sgn == -1:
                        continue
                    if pt is None:
                        cand = p + 1 + sgn * 2 * m * k
                    elif pt[0] in baby:
                        j, yj = baby[pt[0]]
                        cand = p + 1 + sgn * 2 * m * k + (-j if pt[1] == yj else j)
                    else:
                        continue
                    if abs(p + 1 - cand) <= W and is_probable_prime(cand) and cand != p and ec_mul(cand, P, a, p) is None:
                        found_r = cand
                        break
                if found_r is not None:
                    break
                cp = ec_add(cp, step, a, p)
                cm = ec_add(cm, neg_step, a, p)
            if found_r is not None:
                p0, a0, b0, r0, P0 = p, a, b, found_r, P
                break
    else:
        p0, a0, b0, r0, P0 = specs[bits]
        if bits == 24:
            # Verify y for x=4 on I-001
            y0 = tonelli_shanks((4 ** 3 + a0 * 4 + b0) % p0, p0)
            P0 = (4, y0)
    assert is_probable_prime(p0) and is_probable_prime(r0) and r0 != p0
    assert abs(p0 + 1 - r0) <= 2 * math.isqrt(p0)
    assert (P0[1] ** 2 - (P0[0] ** 3 + a0 * P0[0] + b0)) % p0 == 0
    assert ec_mul(r0, P0, a0, p0) is None
    assert a0 % p0 != 0 and b0 % p0 != 0  # guarantees j != 0, 1728
    return {
        "family": "general_G2", "bits": bits, "p": p0, "a": a0, "b": b0,
        "h": 1, "order_E": r0, "r": r0, "P": P0, "aut_ord": 2,
    }


# ============================================================================
# 2. Strictly Stateless Canonicalization on E/G_2, G_r/mu_4, and E/mu_6
# ============================================================================

def make_canonicalizer(curve: dict):
    """
    Return strictly stateless canonicalize(pt, a_sc, b_sc) -> (canon_pt, new_a, new_b, endo_muls)
    where endo_muls counts exact F_p endomorphism multiplications executed.
    """
    p, r = curve["p"], curve["r"]
    half_p = (p - 1) // 2
    aut = curve["aut_ord"]

    if aut == 2:
        def canon2(pt, a_sc, b_sc):
            if pt is None:
                return None, a_sc, b_sc, 0
            x, y = pt
            if y > half_p:
                return (x, p - y), (-a_sc) % r, (-b_sc) % r, 0
            return pt, a_sc, b_sc, 0
        return canon2

    if aut == 4:
        i_p = curve["i_p"]
        lam = curve["lam"]
        neg_lam = (r - lam) % r

        def canon4(pt, a_sc, b_sc):
            if pt is None:
                return None, a_sc, b_sc, 0
            x, y = pt
            neg_x = (p - x) % p
            if x <= neg_x:
                if y > half_p:
                    return (x, p - y), (-a_sc) % r, (-b_sc) % r, 0
                return pt, a_sc, b_sc, 0
            # Apply psi(x, y) = (-x, i*y): 1 endomorphism field multiplication!
            iy = (i_p * y) % p
            if iy > half_p:
                return (neg_x, p - iy), (a_sc * neg_lam) % r, (b_sc * neg_lam) % r, 1
            return (neg_x, iy), (a_sc * lam) % r, (b_sc * lam) % r, 1
        return canon4

    # aut == 6
    beta, beta2 = curve["beta"], curve["beta2"]
    lam, lam2 = curve["lam"], curve["lam2"]
    neg_lam, neg_lam2 = (r - lam) % r, (r - lam2) % r

    def canon6(pt, a_sc, b_sc):
        if pt is None:
            return None, a_sc, b_sc, 0
        x, y = pt
        # Compute beta*x and beta^2*x: 2 endomorphism field multiplications!
        x1 = (beta * x) % p
        x2 = (beta2 * x) % p
        if x <= x1 and x <= x2:
            if y > half_p:
                return (x, p - y), (-a_sc) % r, (-b_sc) % r, 2
            return pt, a_sc, b_sc, 2
        if x1 <= x and x1 <= x2:
            if y > half_p:
                return (x1, p - y), (a_sc * neg_lam) % r, (b_sc * neg_lam) % r, 2
            return (x1, y), (a_sc * lam) % r, (b_sc * lam) % r, 2
        if y > half_p:
            return (x2, p - y), (a_sc * neg_lam2) % r, (b_sc * neg_lam2) % r, 2
        return (x2, y), (a_sc * lam2) % r, (b_sc * lam2) % r, 2
    return canon6


# ============================================================================
# 3. Part 1: Direct Short-Cycle Length Census (2-, 3-, 4-, 6-Cycles)
# ============================================================================

def run_cycle_census(curve: dict, L_branches: int, escaped: bool, n_walks: int, max_len: int, rng: random.Random):
    """
    Measure exact fruitless cycle length distribution (2-, 3-, 4-, 6-, other) and per-step hazards
    on naive vs stateless 2-cycle-escaped walks on E/Aut(E).
    """
    p, a, r, P = curve["p"], curve["a"], curve["r"], curve["P"]
    canon = make_canonicalizer(curve)
    # Random full-range target Q = [d]P
    d_sec = rng.randrange(1, r)
    Q = ec_mul(d_sec, P, a, p)
    M_pts, M_u, M_v = [], [], []
    for _ in range(L_branches):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        M_pts.append(ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p))
        M_u.append(u)
        M_v.append(v)

    cyc_hist = Counter()
    total_walk_steps = 0
    total_ec_ops = 0
    total_endo_ops = 0
    lookahead_triggers = 0
    escaped_2cycles = 0

    for _ in range(n_walks):
        a_sc = rng.randrange(1, r)
        b_sc = rng.randrange(1, r)
        pt = ec_add(ec_mul(a_sc, P, a, p), ec_mul(b_sc, Q, a, p), a, p)
        pt, a_sc, b_sc, eo = canon(pt, a_sc, b_sc)
        total_endo_ops += eo
        visited = {pt: (0, a_sc, b_sc)}

        for step in range(1, max_len + 1):
            if pt is None:
                break
            idx = pt[0] % L_branches
            nxt = ec_add(pt, M_pts[idx], a, p)
            na = (a_sc + M_u[idx]) % r
            nb = (b_sc + M_v[idx]) % r
            nxt, na, nb, eo = canon(nxt, na, nb)
            total_walk_steps += 1
            total_ec_ops += 1
            total_endo_ops += eo

            if escaped and nxt is not None:
                alt = idx
                while nxt is not None and (nxt[0] % L_branches) == alt:
                    lookahead_triggers += 1
                    back = ec_add(nxt, M_pts[alt], a, p)
                    back, _, _, eo2 = canon(back, 0, 0)
                    total_ec_ops += 1
                    total_endo_ops += eo2
                    if back == pt:
                        escaped_2cycles += 1
                        alt = (alt + 1) % L_branches
                        nxt = ec_add(pt, M_pts[alt], a, p)
                        na = (a_sc + M_u[alt]) % r
                        nb = (b_sc + M_v[alt]) % r
                        nxt, na, nb, eo3 = canon(nxt, na, nb)
                        total_ec_ops += 1
                        total_endo_ops += eo3
                    else:
                        break

            pt, a_sc, b_sc = nxt, na, nb
            if pt in visited:
                s0, a0, b0 = visited[pt]
                if (b_sc - b0) % r == 0:
                    clen = step - s0
                    cyc_hist[clen] += 1
                break
            visited[pt] = (step, a_sc, b_sc)

    def rate(clen):
        return round(cyc_hist[clen] / max(1, total_walk_steps), 6)

    other_cnt = sum(v for k, v in cyc_hist.items() if k not in (2, 3, 4, 6))
    return {
        "family": curve["family"], "aut_ord": curve["aut_ord"],
        "L": L_branches, "escaped": escaped,
        "walk_steps": total_walk_steps,
        "total_ec_ops": total_ec_ops,
        "ec_ops_per_walk_step": round(total_ec_ops / max(1, total_walk_steps), 4),
        "endo_ops_per_ec_op": round(total_endo_ops / max(1, total_ec_ops), 4),
        "counts": {
            "2_cyc": cyc_hist[2], "3_cyc": cyc_hist[3],
            "4_cyc": cyc_hist[4], "6_cyc": cyc_hist[6], "other_cyc": other_cnt,
        },
        "hazard_per_step": {
            "2_cyc": rate(2), "3_cyc": rate(3), "4_cyc": rate(4), "6_cyc": rate(6),
            "theory_naive_2cyc": round(1.0 / (curve["aut_ord"] * L_branches), 6),
        },
        "escaped_2cycles": escaped_2cycles,
    }


# ============================================================================
# 4. Part 2: Strictly Stateless Montgomery-Batched Parallel vOW DP Pollard Rho
# ============================================================================

def solve_batched_vow_dp(curve: dict, Q: tuple, rng: random.Random,
                         L_branches: int = 64, M_lanes: int = 32, dp_bits: int = 5):
    """
    Strictly stateless parallel vOW distinguished-point Pollard rho on E/Aut(E)
    with Montgomery batch inversion and stateless 2-cycle lookahead.
    Counts EVERY EC addition (walk + lookahead + escape + abandoned trails) and EVERY endo_op.
    """
    p, a, r, P = curve["p"], curve["a"], curve["r"], curve["P"]
    canon = make_canonicalizer(curve)

    # Precompute Teske r-adding table M_j = [u_j]P + [v_j]Q (public inputs only)
    M_pts, M_u, M_v = [], [], []
    for _ in range(L_branches):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        M_pts.append(ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p))
        M_u.append(u)
        M_v.append(v)

    dp_mask = (1 << dp_bits) - 1
    max_trail = 20 * (1 << dp_bits)
    max_ec_ops = int(16 * math.sqrt(r)) + 40000

    ec_ops = 0
    endo_ops = 0
    lookahead_ec_ops = 0
    cycles_avoided = 0
    abandoned_trails = 0
    trivial_collisions = 0

    def spawn_lane():
        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        pt0 = ec_add(ec_mul(a0, P, a, p), ec_mul(b0, Q, a, p), a, p)
        pt0, a0, b0, eo = canon(pt0, a0, b0)
        return [pt0, a0, b0, 0], eo

    table = {}
    lanes = []
    for _ in range(M_lanes):
        ln, eo = spawn_lane()
        lanes.append(ln)
        endo_ops += eo

    while ec_ops < max_ec_ops:
        # 1. Check DP / trail limits and gather batch of M_lanes additions
        Ps_batch = [None] * M_lanes
        Qs_batch = [None] * M_lanes
        idxs = [0] * M_lanes

        for li in range(M_lanes):
            pt, a_sc, b_sc, tlen = lanes[li]
            if pt is None:
                lanes[li], eo = spawn_lane()
                endo_ops += eo
                pt, a_sc, b_sc, tlen = lanes[li]

            if (pt[0] & dp_mask) == 0:
                if pt in table:
                    a_old, b_old = table[pt]
                    db = (b_sc - b_old) % r
                    if db != 0:
                        d_rec = ((a_old - a_sc) * pow(db, r - 2, r)) % r
                        return d_rec, {
                            "ec_ops": ec_ops,
                            "endo_ops": endo_ops,
                            "lookahead_ec_ops": lookahead_ec_ops,
                            "cycles_avoided": cycles_avoided,
                            "abandoned_trails": abandoned_trails,
                            "trivial_collisions": trivial_collisions,
                            "dps_stored": len(table),
                            "failed": False,
                        }
                    else:
                        trivial_collisions += 1
                        lanes[li], eo = spawn_lane()
                        endo_ops += eo
                        pt, a_sc, b_sc, tlen = lanes[li]
                else:
                    table[pt] = (a_sc, b_sc)
                    lanes[li], eo = spawn_lane()
                    endo_ops += eo
                    pt, a_sc, b_sc, tlen = lanes[li]
            elif tlen >= max_trail:
                abandoned_trails += 1
                lanes[li], eo = spawn_lane()
                endo_ops += eo
                pt, a_sc, b_sc, tlen = lanes[li]

            idx = pt[0] % L_branches
            idxs[li] = idx
            Ps_batch[li] = pt
            Qs_batch[li] = M_pts[idx]

        # 2. One Montgomery batch inversion for all M_lanes additions!
        nxts = batch_ec_add(Ps_batch, Qs_batch, a, p)
        ec_ops += M_lanes

        # 3. Stateless canonicalization + sparse 2-cycle lookahead (only when nxt[0] % L == idx)
        for li in range(M_lanes):
            pt_old, a_sc, b_sc, tlen = lanes[li]
            idx = idxs[li]
            na = (a_sc + M_u[idx]) % r
            nb = (b_sc + M_v[idx]) % r
            nxt, na, nb, eo = canon(nxts[li], na, nb)
            endo_ops += eo
            tlen += 1

            alt = idx
            while nxt is not None and (nxt[0] % L_branches) == alt:
                back = ec_add(nxt, M_pts[alt], a, p)
                back, _, _, eo2 = canon(back, 0, 0)
                ec_ops += 1
                lookahead_ec_ops += 1
                endo_ops += eo2
                if back == pt_old:
                    cycles_avoided += 1
                    alt = (alt + 1) % L_branches
                    nxt = ec_add(pt_old, M_pts[alt], a, p)
                    na = (a_sc + M_u[alt]) % r
                    nb = (b_sc + M_v[alt]) % r
                    nxt, na, nb, eo3 = canon(nxt, na, nb)
                    ec_ops += 1
                    lookahead_ec_ops += 1
                    endo_ops += eo3
                else:
                    break

            lanes[li][0], lanes[li][1], lanes[li][2], lanes[li][3] = nxt, na, nb, tlen

    return None, {
        "ec_ops": ec_ops,
        "endo_ops": endo_ops,
        "lookahead_ec_ops": lookahead_ec_ops,
        "cycles_avoided": cycles_avoided,
        "abandoned_trails": abandoned_trails,
        "trivial_collisions": trivial_collisions,
        "dps_stored": len(table),
        "failed": True,
    }


# ============================================================================
# 5. Main Benchmark Runner
# ============================================================================

def main():
    t0 = time.perf_counter()
    rng = random.Random(20260076)

    # Generate all curves across 20, 24, 28, 30, 32, 34 bits
    bit_list = [20, 24, 28, 30, 32, 34]
    curves_by_fam = {
        "general_G2": {b: get_general_curve(b) for b in bit_list},
        "j1728_mu4": {b: generate_j1728_curve(b) for b in bit_list},
        "j0_mu6": {b: generate_j0_curve(b) for b in bit_list},
    }

    # Verify j=1728 cofactor-2 obstruction: (0,0) lies on every j=1728 curve, so h=2 is minimal
    j1728_cofactor2_all_ok = all(
        c["h"] == 2 and c["b"] == 0 and c["r"] % 4 == 1
        and ec_mul(c["r"], c["P"], c["a"], c["p"]) is None
        for c in curves_by_fam["j1728_mu4"].values()
    )
    j0_prime_all_ok = all(
        c["h"] == 1 and c["a"] == 0 and c["r"] % 3 == 1
        and ec_mul(c["r"], c["P"], c["a"], c["p"]) is None
        for c in curves_by_fam["j0_mu6"].values()
    )

    # ------------------------------------------------------------------------
    # Part 1: Direct Fruitless-Cycle Length Census (24-bit curves, L=16 & L=32)
    # ------------------------------------------------------------------------
    census_rows = []
    for L_br in (16, 32):
        for fam in ("general_G2", "j1728_mu4", "j0_mu6"):
            cv = curves_by_fam[fam][24]
            for esc in (False, True):
                census_rows.append(run_cycle_census(cv, L_br, esc, n_walks=800, max_len=300, rng=rng))

    # Check >=100x 2-cycle suppression under stateless escape (and exact 0 for mu_4 & mu_6)
    mu4_mu6_escaped_zero_2cyc = all(
        r["counts"]["2_cyc"] == 0 for r in census_rows if r["escaped"] and r["aut_ord"] >= 4
    )
    g2_escaped_gt_100x = all(
        next(x["hazard_per_step"]["2_cyc"] for x in census_rows if x["L"] == L_br and not x["escaped"] and x["family"] == "general_G2")
        > 100.0 * max(1e-9, next(x["hazard_per_step"]["2_cyc"] for x in census_rows if x["L"] == L_br and x["escaped"] and x["family"] == "general_G2"))
        for L_br in (16, 32)
    )
    mu6_intrinsic_3cyc_present = (
        sum(r["counts"]["3_cyc"] for r in census_rows if r["family"] == "j0_mu6") >= 20
        and sum(r["counts"]["3_cyc"] for r in census_rows if r["family"] != "j0_mu6") == 0
    )
    naive16 = {r["family"]: r["hazard_per_step"]["2_cyc"] for r in census_rows if r["L"] == 16 and not r["escaped"]}
    suppression_order_ok = (naive16["general_G2"] > naive16["j1728_mu4"] > naive16["j0_mu6"] > 0)

    # ------------------------------------------------------------------------
    # Part 2: Full Batched vOW DP Benchmark Across 20, 24, 28, 30, 32, 34 Bits
    # ------------------------------------------------------------------------
    trial_plan = [
        (20, 24, 8, 2),   # (bits, n_trials_per_fam, M_lanes, dp_bits) -> M/theta <= 0.04*sqrt(r)
        (24, 16, 16, 3),
        (28, 10, 16, 4),
        (30, 6, 32, 4),
        (32, 4, 32, 5),
        (34, 2, 64, 5),
    ]
    bench_rows = []
    pooled_c = {"general_G2": [], "j1728_mu4": [], "j0_mu6": []}
    pooled_la_frac = {"general_G2": [], "j1728_mu4": [], "j0_mu6": []}
    pooled_endo_ratio = {"general_G2": [], "j1728_mu4": [], "j0_mu6": []}
    total_solves = 0
    total_failures = 0
    all_dlogs_verified = True

    for bits, n_tr, M_lanes, dp_bits in trial_plan:
        row_b = {"bits": bits, "n_trials": n_tr, "dp_bits": dp_bits, "L": 64, "M_lanes": M_lanes}
        for fam in ("general_G2", "j1728_mu4", "j0_mu6"):
            cv = curves_by_fam[fam][bits]
            r, p, a, P = cv["r"], cv["p"], cv["a"], cv["P"]
            sqrt_r = math.sqrt(r)
            ideal_c = math.sqrt(math.pi / (2.0 * cv["aut_ord"]))
            cs, la_f, er_f, ab_list, cyc_list = [], [], [], [], []
            t1 = time.perf_counter()
            for _ in range(n_tr):
                d_true = rng.randrange(1, r)
                Q = ec_mul(d_true, P, a, p)
                d_rec, st = solve_batched_vow_dp(cv, Q, rng, L_branches=64, M_lanes=M_lanes, dp_bits=dp_bits)
                total_solves += 1
                if st["failed"] or d_rec is None:
                    total_failures += 1
                    all_dlogs_verified = False
                else:
                    chk = (ec_mul(d_rec, P, a, p) == Q and d_rec == d_true)
                    all_dlogs_verified &= chk
                c_val = st["ec_ops"] / sqrt_r
                cs.append(c_val)
                pooled_c[fam].append(c_val)
                lf = st["lookahead_ec_ops"] / max(1, st["ec_ops"])
                er = st["endo_ops"] / max(1, st["ec_ops"])
                la_f.append(lf)
                er_f.append(er)
                pooled_la_frac[fam].append(lf)
                pooled_endo_ratio[fam].append(er)
                ab_list.append(st["abandoned_trails"])
                cyc_list.append(st["cycles_avoided"])
            dt_ms = round(1000.0 * (time.perf_counter() - t1) / n_tr, 2)
            mu_c = sum(cs) / n_tr
            se_c = math.sqrt(sum((x - mu_c) ** 2 for x in cs) / (n_tr * (n_tr - 1))) if n_tr > 1 else 0.0
            row_b[fam] = {
                "p": p, "r": r, "h": cv["h"],
                "mean_c": round(mu_c, 4), "sem_c": round(se_c, 4),
                "theory_c": round(ideal_c, 4),
                "ratio_vs_theory": round(mu_c / ideal_c, 4),
                "lookahead_ec_frac": round(sum(la_f) / n_tr, 4),
                "endo_per_ec_op": round(sum(er_f) / n_tr, 4),
                "mean_2cycles_avoided": round(sum(cyc_list) / n_tr, 2),
                "mean_abandoned_trails": round(sum(ab_list) / n_tr, 3),
                "mean_ms": dt_ms,
            }
        bench_rows.append(row_b)

    # Pooled summary across all 46 solves per family (20-34 bits)
    pooled_summary = {}
    theory_map = {
        "general_G2": math.sqrt(math.pi / 4.0),
        "j1728_mu4": math.sqrt(math.pi / 8.0),
        "j0_mu6": math.sqrt(math.pi / 12.0),
    }
    plain_c = math.sqrt(math.pi / 2.0)
    for fam in ("general_G2", "j1728_mu4", "j0_mu6"):
        vals = pooled_c[fam]
        n = len(vals)
        mu = sum(vals) / n
        se = math.sqrt(sum((x - mu) ** 2 for x in vals) / (n * (n - 1)))
        pooled_summary[fam] = {
            "n_solves": n,
            "pooled_mean_c": round(mu, 4),
            "pooled_sem_c": round(se, 4),
            "theory_c": round(theory_map[fam], 4),
            "overhead_vs_theory": round(mu / theory_map[fam], 4),
            "speedup_vs_plain_sqrt_pi_2": round(plain_c / mu, 3),
            "mean_lookahead_ec_frac": round(sum(pooled_la_frac[fam]) / n, 4),
            "mean_endo_per_ec_op": round(sum(pooled_endo_ratio[fam]) / n, 4),
        }

    sp_mu4_vs_g2 = round(pooled_summary["general_G2"]["pooled_mean_c"] / pooled_summary["j1728_mu4"]["pooled_mean_c"], 3)
    sp_mu6_vs_g2 = round(pooled_summary["general_G2"]["pooled_mean_c"] / pooled_summary["j0_mu6"]["pooled_mean_c"], 3)
    separation_ok = (
        pooled_summary["general_G2"]["pooled_mean_c"]
        > pooled_summary["j1728_mu4"]["pooled_mean_c"]
        > pooled_summary["j0_mu6"]["pooled_mean_c"]
    )
    elapsed = round(time.perf_counter() - t0, 3)

    ok = (
        j1728_cofactor2_all_ok
        and j0_prime_all_ok
        and mu4_mu6_escaped_zero_2cyc
        and g2_escaped_gt_100x
        and mu6_intrinsic_3cyc_present
        and suppression_order_ok
        and all_dlogs_verified
        and total_failures == 0
        and separation_ok
        and sp_mu4_vs_g2 > 1.25
        and sp_mu6_vs_g2 > 1.50
    )

    print(json.dumps({
        "curve_family_verification": {
            "j1728_cofactor2_minimal_verified": j1728_cofactor2_all_ok,
            "j0_prime_order_h1_verified": j0_prime_all_ok,
        },
        "part1_short_cycle_census_24b": census_rows,
        "part2_vow_dp_20_to_34b": {
            "total_solves": total_solves,
            "total_failures": total_failures,
            "all_dlogs_verified": all_dlogs_verified,
            "pooled_summary": pooled_summary,
            "empirical_speedup_mu4_vs_G2": sp_mu4_vs_g2,
            "empirical_speedup_mu6_vs_G2": sp_mu6_vs_g2,
            "rows_by_bits": bench_rows,
        },
    }, indent=2))

    final_line = {
        "ok": ok,
        "elapsed_s": elapsed,
        "j1728_cofactor2_verified": j1728_cofactor2_all_ok,
        "j0_prime_order_verified": j0_prime_all_ok,
        "mu4_mu6_escaped_zero_2cycles": mu4_mu6_escaped_zero_2cyc,
        "g2_escaped_2cyc_reduced_gt_100x": g2_escaped_gt_100x,
        "mu6_intrinsic_3cycles_only": mu6_intrinsic_3cyc_present,
        "naive_2cyc_suppression_G2_gt_mu4_gt_mu6": suppression_order_ok,
        "vow_total_solves": total_solves,
        "vow_total_failures": total_failures,
        "vow_all_dlogs_verified": all_dlogs_verified,
        "constant_separation_G2_gt_mu4_gt_mu6": separation_ok,
        "speedup_mu4_vs_G2_gt_1p25": sp_mu4_vs_g2 > 1.25,
        "speedup_mu6_vs_G2_gt_1p50": sp_mu6_vs_g2 > 1.50,
    }
    print(json.dumps(final_line, separators=(",", ":")))


if __name__ == "__main__":
    main()
