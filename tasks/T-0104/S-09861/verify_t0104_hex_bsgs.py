#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier & benchmark for T-0104:
2D Eisenstein Hexagonal-Wedge CM-6 BSGS vs 1D CM-6 BSGS vs Standard BSGS
vs G_6-Folded Pollard Rho on certified pseudo-Mersenne j = 0 CM curves.

Certifies every curve from scratch (exact Cornacchia + unreduced [r]P = O,
never reducing k %= r inside ec_mul), verifies [n]P == Q on 100% of real-EC
solves, verifies the exact integer Cauchy-Schwarz lower bound
(r*(6M+1) + 3*sum(g_i^2))^2 >= 12*r^3, and emits flat timing-free JSON.
"""

import json
import math
import random
import sys
import time

SEED = 104960


# ============================================================
# 1. Number theory & certified pseudo-Mersenne j=0 curves
# ============================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def legendre(a: int, p: int) -> int:
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cube_root_unity(m: int) -> int:
    """Return smallest primitive cube root of unity modulo prime m == 1 (mod 3)."""
    assert m % 3 == 1 and is_prime(m)
    roots = []
    for g in range(2, m):
        w = pow(g, (m - 1) // 3, m)
        if w != 1:
            w2 = (w * w) % m
            assert (w * w + w + 1) % m == 0
            return min(w, w2)
    raise RuntimeError("No cube root of unity found")


def cornacchia_4p_3(p: int):
    """Solve 4p = t^2 + 3*y^2 with t > 0, y > 0 via Cornacchia."""
    assert p % 3 == 1
    r0 = sqrt_mod(p - 3, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    a = 2 * p
    b = r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    y2 = rem // 3
    y = math.isqrt(y2)
    assert y * y == y2 and b * b + 3 * y * y == 4 * p
    return b, y


def six_twist_traces(p: int):
    """Return all 6 distinct Frobenius traces for j = 0 twists over F_p (p == 1 mod 3)."""
    t0, y0 = cornacchia_4p_3(p)
    cand = [
        t0, -t0,
        (t0 + 3 * y0) // 2, -(t0 + 3 * y0) // 2,
        (t0 - 3 * y0) // 2, -(t0 - 3 * y0) // 2,
    ]
    assert len(set(cand)) == 6
    return cand


# ============================================================
# 2. Affine elliptic curve arithmetic on E: y^2 = x^3 + b (a = 0)
#    CRITICAL: ec_mul NEVER reduces k %= r!
# ============================================================

def ec_on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    """Exact double-and-add scalar multiplication; NEVER reduces k modulo r."""
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def ec_phi(P, beta: int, p: int):
    if P is None:
        return None
    return ((beta * P[0]) % p, P[1])


def canonical_g6_key(P, beta: int, beta2: int, p: int) -> int:
    """Canonical G_6 = <-1, phi> orbit key: min(x, beta*x, beta^2*x); -1 for O."""
    if P is None:
        return -1
    x = P[0]
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    m = x
    if x1 < m:
        m = x1
    if x2 < m:
        m = x2
    return m


def certify_j0_curve(p: int, b: int):
    """Certify prime-order j=0 curve E/F_p: y^2 = x^3 + b (a=0, h=1) from scratch."""
    assert is_prime(p) and p % 3 == 1
    traces = six_twist_traces(p)
    # Find generator point P with minimal x >= 1
    P = None
    for x in range(1, p):
        rhs = (pow(x, 3, p) + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            break
    assert P is not None and ec_on_curve(P, b, p)
    # Identify unique matching prime order among the 6 Hasse-Cornacchia twist orders
    matching = []
    for t in traces:
        ord_cand = p + 1 - t
        if is_prime(ord_cand) and ec_mul(ord_cand, P, p) is None:
            matching.append(ord_cand)
    if len(matching) != 1:
        return None
    r = matching[0]
    # Unreduced [r]P = O and [r-1]P = -P checks
    assert ec_mul(r, P, p) is None
    assert ec_mul(r - 1, P, p) == ec_neg(P, p)
    # Certify beta and matching lambda such that phi(P) = [lambda]P
    beta = cube_root_unity(p)
    beta2 = (beta * beta) % p
    lam_cand = cube_root_unity(r)
    phiP = ec_phi(P, beta, p)
    assert ec_on_curve(phiP, b, p)
    if ec_mul(lam_cand, P, p) == phiP:
        lam = lam_cand
    else:
        lam = (lam_cand * lam_cand) % r
        assert ec_mul(lam, P, p) == phiP
    lam2 = (lam * lam) % r
    assert (lam * lam + lam + 1) % r == 0
    return {
        "p": p, "b": b, "r": r, "P": P,
        "beta": beta, "beta2": beta2,
        "lam": lam, "lam2": lam2,
    }


def find_pseudo_mersenne_j0_curve(k: int):
    """Deterministic generator: smallest c >= 1 with p = 2^k - c prime, p = 1 mod 3,
    and smallest b >= 2 giving prime-order E/F_p: y^2 = x^3 + b."""
    base = 1 << k
    for c in range(1, 5000):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        traces = six_twist_traces(p)
        prime_orders = [p + 1 - t for t in traces if is_prime(p + 1 - t)]
        if not prime_orders:
            continue
        for b in range(2, 40):
            # Prime order requires b to be neither square nor cube in F_p*
            if pow(b, (p - 1) // 2, p) == 1:
                continue
            if pow(b, (p - 1) // 3, p) == 1:
                continue
            info = certify_j0_curve(p, b)
            if info is not None:
                info["k"] = k
                info["c"] = c
                return info
    raise RuntimeError(f"Failed to generate pseudo-Mersenne j=0 curve for k={k}")


# ============================================================
# 3. Four Real-EC ECDLP Solvers (all returning (n, ops))
# ============================================================

def solve_standard_bsgs(curve, Q):
    """Optimal standard BSGS with M = floor(sqrt(r/2)), exact (x, y) key."""
    p, r, P = curve["p"], curve["r"], curve["P"]
    M = math.isqrt(r // 2)
    # Build baby steps j = 0..M (M-1 additions beyond P, counted as M ops)
    table = {None: 0, P: 1}
    cur = P
    ops = 0
    for j in range(2, M + 1):
        cur = ec_add(cur, P, p)
        ops += 1
        table[cur] = j
    step = ec_neg(ec_add(cur, P, p), p)  # -(M+1)P
    ops += 1
    stride = M + 1
    gamma = Q
    for t in range(r // stride + 3):
        if gamma in table:
            n = (t * stride + table[gamma]) % r
            assert ec_mul(n, P, p) == Q
            return n, ops
        gamma = ec_add(gamma, step, p)
        ops += 1
    raise RuntimeError("Standard BSGS failed")


def solve_1d_cm6_bsgs(curve, Q):
    """1D CM-6 BSGS: baby steps [0..M]P under G_6 key, stride D = 2M + 1."""
    p, r, P = curve["p"], curve["r"], curve["P"]
    beta, beta2 = curve["beta"], curve["beta2"]
    lam, lam2 = curve["lam"], curve["lam2"]
    M = math.isqrt(r // 8)
    D = 2 * M + 1

    table = {canonical_g6_key(None, beta, beta2, p): 0}
    table[canonical_g6_key(P, beta, beta2, p)] = 1
    cur = P
    baby_ops = 0
    collisions = 0
    for j in range(2, M + 1):
        cur = ec_add(cur, P, p)
        baby_ops += 1
        key = canonical_g6_key(cur, beta, beta2, p)
        if key in table:
            collisions += 1
        else:
            table[key] = j
    assert collisions == 0

    # Giant step = -D*P = -(2M+1)*P computed from cur = M*P in 2 ops
    step = ec_neg(ec_add(ec_add(cur, cur, p), P, p), p)
    gamma = Q
    giant_ops = 0
    g6_mults = (1, r - 1, lam, r - lam, lam2, r - lam2)
    for t in range(r // D + 5):
        key = canonical_g6_key(gamma, beta, beta2, p)
        if key in table:
            j = table[key]
            # Recover exact scalar among the 6 G_6 associates
            base_t = (t * D) % r
            for mult in g6_mults:
                n = (base_t + mult * j) % r
                if ec_mul(n, P, p) == Q:
                    return n, baby_ops + giant_ops, baby_ops, giant_ops
        gamma = ec_add(gamma, step, p)
        giant_ops += 1
    raise RuntimeError("1D CM-6 BSGS failed")


def solve_2d_hex_cm6_bsgs(curve, Q):
    """2D Eisenstein Hexagonal-Wedge CM-6 BSGS:
    Baby wedge H_R^+ = {a*P + b*(P + phi(P)) : a >= 1, b >= 0, a + b <= R}
    built in M = R(R+1)/2 additions, stored under G_6 key min(x, beta*x, beta^2*x).
    Giant walk: 1-addition-per-step 2D hexagonal spiral over (c1 + c2*w)*gamma_R*P
    where gamma_R = (2R + 1) + R*w has exact norm N(gamma_R) = 3R^2 + 3R + 1 = 6M + 1.
    """
    p, r, P = curve["p"], curve["r"], curve["P"]
    beta, beta2 = curve["beta"], curve["beta2"]
    lam, lam2 = curve["lam"], curve["lam2"]

    M_target = math.sqrt(r / 12.0)
    R = max(1, round((math.sqrt(1.0 + 8.0 * M_target) - 1.0) / 2.0))
    M_expected = R * (R + 1) // 2

    # Basis vectors for 60-degree wedge: v1 = P (scalar 1), v2 = P + phi(P) (scalar 1 + lam)
    phiP = ec_phi(P, beta, p)
    V2 = ec_add(P, phiP, p)
    s_v2 = (1 + lam) % r
    baby_ops = 1  # V2 = P + phi(P)

    table = {canonical_g6_key(None, beta, beta2, p): 0}
    collisions = 0

    # Walk b = 0..R-1, a = 1..R-b (exactly M = R(R+1)/2 wedge points)
    row_start = P
    row_scalar = 1
    for b_idx in range(0, R):
        if b_idx > 0:
            row_start = ec_add(row_start, V2, p)
            baby_ops += 1
            row_scalar = (row_scalar + s_v2) % r
        cur = row_start
        cur_s = row_scalar
        for a_idx in range(1, R - b_idx + 1):
            if a_idx > 1:
                cur = ec_add(cur, P, p)
                baby_ops += 1
                cur_s = (cur_s + 1) % r
            key = canonical_g6_key(cur, beta, beta2, p)
            if key in table:
                collisions += 1
            else:
                table[key] = cur_s
    assert collisions == 0
    assert len(table) == M_expected + 1
    assert baby_ops == M_expected  # exact M additions total!

    # Giant-step tile generator: gamma_R = (2R + 1) + R*lam (mod r)
    gamma_s = (2 * R + 1 + R * lam) % r
    G0 = ec_mul(gamma_s, P, p)
    # 6 unit step vectors for Q - (c1 + c2*lam)*gamma_R*P:
    # We subtract e_i * G0 as (c1, c2) advances by +e_i!
    # e0 = 1, e1 = 1 + w = -w^2, e2 = w, e3 = -1, e4 = -1 - w = w^2, e5 = -w
    G_w = ec_phi(G0, beta, p)
    G_w2 = ec_phi(G_w, beta, p)
    # Negative steps to add to Q_cur so Q_cur = Q - shift*P:
    step_pts = [
        ec_neg(G0, p),    # -e0 = -1
        G_w2,             # -e1 = +w^2
        ec_neg(G_w, p),   # -e2 = -w
        G0,               # -e3 = +1
        ec_neg(G_w2, p),  # -e4 = -w^2
        G_w,              # -e5 = +w
    ]
    step_scalars = [
        gamma_s,                    # +e0
        (-lam2 * gamma_s) % r,      # +e1 = 1 + lam = -lam^2
        (lam * gamma_s) % r,        # +e2 = lam
        (-gamma_s) % r,             # +e3 = -1
        (lam2 * gamma_s) % r,       # +e4 = lam^2
        (-lam * gamma_s) % r,       # +e5 = -lam
    ]
    g6_mults = (1, r - 1, lam, r - lam, lam2, r - lam2)

    def check_hit(pt, shift_s):
        key = canonical_g6_key(pt, beta, beta2, p)
        if key in table:
            s_baby = table[key]
            for mult in g6_mults:
                n = (shift_s + mult * s_baby) % r
                if ec_mul(n, P, p) == Q:
                    return n
        return None

    # Ring 0: (0, 0)
    cur_pt = Q
    cur_shift = 0
    giant_ops = 0
    ans = check_hit(cur_pt, cur_shift)
    if ans is not None:
        return ans, baby_ops + giant_ops, baby_ops, giant_ops

    # Hexagonal spiral rings s = 1, 2, ... (1 EC addition per tile!)
    s_ring = 1
    while True:
        # 1 step of e0, (s-1) of e1, s of e2, s of e3, s of e4, s of e5, s of e0
        leg_plan = (
            (0, 1),
            (1, s_ring - 1),
            (2, s_ring),
            (3, s_ring),
            (4, s_ring),
            (5, s_ring),
            (0, s_ring),
        )
        for d_idx, count in leg_plan:
            d_pt = step_pts[d_idx]
            d_sc = step_scalars[d_idx]
            for _ in range(count):
                cur_pt = ec_add(cur_pt, d_pt, p)
                cur_shift = (cur_shift + d_sc) % r
                giant_ops += 1
                ans = check_hit(cur_pt, cur_shift)
                if ans is not None:
                    return ans, baby_ops + giant_ops, baby_ops, giant_ops
        s_ring += 1


def solve_g6_pollard_rho(curve, Q, rng: random.Random):
    """Calibrated G_6-folded Pollard rho baseline (R=16 Teske walk over canonical
    G_6 equivalence classes, DP/table with fruitless-cycle detection & restart)."""
    p, r, P = curve["p"], curve["r"], curve["P"]
    beta, beta2 = curve["beta"], curve["beta2"]
    lam, lam2 = curve["lam"], curve["lam2"]
    R_PART = 16
    total_ops = 0
    restarts = 0

    while True:
        # Build R_PART deterministic random steps a_i*P + b_i*Q
        steps = []
        for _ in range(R_PART):
            ai = rng.randrange(1, r)
            bi = rng.randrange(1, r)
            Si = ec_add(ec_mul(ai, P, p), ec_mul(bi, Q, p), p)
            steps.append((Si, ai, bi))

        def canonicalize(pt, a, b):
            if pt is None:
                return None, a % r, b % r
            x, y = pt
            x1 = (beta * x) % p
            x2 = (beta2 * x) % p
            if x <= x1 and x <= x2:
                cx, cy, mult = x, y, 1
            elif x1 <= x and x1 <= x2:
                cx, cy, mult = x1, y, lam
            else:
                cx, cy, mult = x2, y, lam2
            if cy > p - cy:
                cy = p - cy
                mult = (r - mult) % r
            return (cx, cy), (a * mult) % r, (b * mult) % r

        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        X = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
        X, a, b = canonicalize(X, a, b)

        # Store visited canonical states for exact collision & fruitless-cycle detection.
        # 1-step lookahead avoids immediate 2-cycles induced by G_6 canonicalization [BLS 2011].
        seen = {}
        prev_X = None
        max_walk = int(4 * math.sqrt(r)) + 50
        for _ in range(max_walk):
            if X is None:
                break
            if X in seen:
                a0, b0 = seen[X]
                db = (b - b0) % r
                if db != 0:
                    n = ((a0 - a) * pow(db, -1, r)) % r
                    if ec_mul(n, P, p) == Q:
                        return n, total_ops, restarts
                # Fruitless cycle (or trivial collision): restart with fresh walk
                break
            seen[X] = (a, b)
            idx = X[0] & (R_PART - 1)
            Si, ai, bi = steps[idx]
            X_next, a_next, b_next = canonicalize(ec_add(X, Si, p), (a + ai) % r, (b + bi) % r)
            total_ops += 1
            if X_next == prev_X:
                idx2 = (idx + 1) & (R_PART - 1)
                Si2, ai2, bi2 = steps[idx2]
                X_next, a_next, b_next = canonicalize(ec_add(X, Si2, p), (a + ai2) % r, (b + bi2) % r)
                total_ops += 1
            prev_X = X
            X, a, b = X_next, a_next, b_next
        restarts += 1


# ============================================================
# 4. Exact Full-Group Population Evaluators & Cauchy-Schwarz Check
# ============================================================

def exact_1d_cm6_population(r: int, lam: int):
    """Exact full-group (all r scalars) mean & max ops of 1D CM-6 BSGS + Lean CS check."""
    M = math.isqrt(r // 8)
    D = 2 * M + 1
    lam2 = (lam * lam) % r
    Dinv = pow(D, -1, r)
    pos = sorted({
        (j * mult * Dinv) % r
        for j in range(M + 1)
        for mult in (1, r - 1, lam, r - lam, lam2, r - lam2)
    })
    K = len(pos)
    assert K == 6 * M + 1  # zero baby-step collisions since 3*M^2 < r
    sum_g = 0
    sum_g2 = 0
    sum_t = 0
    max_t = 0
    for i in range(K):
        g = (pos[(i + 1) % K] - pos[i]) % r
        if g == 0:
            g = r
        sum_g += g
        sum_g2 += g * g
        sum_t += g * (g - 1) // 2
        if g - 1 > max_t:
            max_t = g - 1
    assert sum_g == r
    # Verify exact Lean integer Cauchy-Schwarz + AM-GM lower bound:
    # (r*(6*M + 1) + 3*sum_g2)^2 >= 12 * r^3
    cs_lhs = (r * (6 * M + 1) + 3 * sum_g2) ** 2
    cs_rhs = 12 * (r ** 3)
    assert cs_lhs >= cs_rhs
    mean_t = sum_t / r
    return {
        "M": M, "D": D, "K": K,
        "mean_ops_over_sr": (M + mean_t) / math.sqrt(r),
        "max_ops_over_sr": (M + max_t) / math.sqrt(r),
        "cs_bound_ok": cs_lhs >= cs_rhs,
    }


def exact_2d_hex_cm6_population(r: int, lam: int):
    """Exact full-group (all r scalars) mean & max ops of 2D Hex-Wedge CM-6 BSGS."""
    M_target = math.sqrt(r / 12.0)
    R = max(1, round((math.sqrt(1.0 + 8.0 * M_target) - 1.0) / 2.0))
    M = R * (R + 1) // 2
    N_H = 3 * R * R + 3 * R + 1
    assert N_H == 6 * M + 1
    # Verify Lean exact tiling mod gamma_R = (2R+1) + R*w
    w_tile = (-(2 * R + 1) * pow(R, -1, N_H)) % N_H
    assert (w_tile * w_tile + w_tile + 1) % N_H == 0

    lam2 = (lam * lam) % r
    g6_mults = (1, r - 1, lam, r - lam, lam2, r - lam2)
    S_B = [0]
    seen_b = {0}
    for a in range(1, R + 1):
        for b in range(0, R - a + 1):
            base_s = (a + b * (1 + lam)) % r
            for mult in g6_mults:
                v = (base_s * mult) % r
                if v not in seen_b:
                    seen_b.add(v)
                    S_B.append(v)
    assert len(S_B) == N_H

    gamma_s = (2 * R + 1 + R * lam) % r
    step_scalars = [
        gamma_s,
        (-lam2 * gamma_s) % r,
        (lam * gamma_s) % r,
        (-gamma_s) % r,
        (lam2 * gamma_s) % r,
        (-lam * gamma_s) % r,
    ]

    hit = bytearray(r)
    rem = r
    total_t = 0
    max_t = 0
    t_step = 0

    def apply_tile(shift_s: int, t_val: int):
        nonlocal rem, total_t, max_t
        for s in S_B:
            v = (s + shift_s) % r
            if not hit[v]:
                hit[v] = 1
                rem -= 1
                total_t += t_val
                if t_val > max_t:
                    max_t = t_val

    cur_shift = 0
    apply_tile(cur_shift, 0)
    s_ring = 1
    while rem > 0:
        leg_plan = (
            (0, 1), (1, s_ring - 1), (2, s_ring),
            (3, s_ring), (4, s_ring), (5, s_ring), (0, s_ring),
        )
        for d_idx, count in leg_plan:
            d_sc = step_scalars[d_idx]
            for _ in range(count):
                cur_shift = (cur_shift + d_sc) % r
                t_step += 1
                apply_tile(cur_shift, t_step)
                if rem == 0:
                    break
            if rem == 0:
                break
        s_ring += 1

    mean_t = total_t / r
    return {
        "R": R, "M": M, "N_H": N_H,
        "mean_ops_over_sr": (M + mean_t) / math.sqrt(r),
        "max_ops_over_sr": (M + max_t) / math.sqrt(r),
        "total_tiles": t_step + 1,
    }


# ============================================================
# 5. Main Benchmark & Verification Suite
# ============================================================

def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # Part A: Verify exact hexagonal tiling mod gamma_R for all R = 1..20
    tile_checks = 0
    for R in range(1, 21):
        N_H = 3 * R * R + 3 * R + 1
        assert N_H == (2 * R + 1) ** 2 - (2 * R + 1) * R + R * R
        assert N_H - (3 * R + 3) * R == 1
        w_mod = (-(2 * R + 1) * pow(R, -1, N_H)) % N_H
        assert (w_mod * w_mod + w_mod + 1) % N_H == 0
        res = {0}
        for a in range(1, R + 1):
            for b in range(0, R - a + 1):
                u, v = a + b, b
                for uu, vv in ((u, v), (-u, -v), (-v, u - v), (v, v - u), (v - u, -u), (u - v, u)):
                    res.add((uu + vv * w_mod) % N_H)
        if len(res) != N_H:
            violations += 1
        else:
            tile_checks += 1

    # Part B: Growing bit sizes k in {14, 16, 18, 20, 22} + resonant curve p=700237
    bit_sizes = (14, 16, 18, 20, 22)
    curves = [find_pseudo_mersenne_j0_curve(k) for k in bit_sizes]
    # Add explicit Steinhaus-resonant prime-order curve p=700237, b=2, r=700933
    res_curve = certify_j0_curve(700237, 2)
    assert res_curve is not None and res_curve["r"] == 700933
    res_curve["k"] = 20
    res_curve["c"] = -1  # non-pseudo-Mersenne resonant benchmark curve

    out = {
        "task_id": "T-0104",
        "seed": SEED,
        "hex_tiling_exact_r1_20_passed": tile_checks,
        "cauchy_schwarz_lb_const": round(math.sqrt(1.0 / 3.0), 6),
        "g6_rho_theory_const": round(math.sqrt(math.pi / 12.0), 6),
    }

    total_ec_solves = 0
    total_ec_verified = 0
    all_2d_beat_1d = True

    for curve in curves:
        k = curve["k"]
        p, b, r, P = curve["p"], curve["b"], curve["r"], curve["P"]
        lam = curve["lam"]
        sr = math.sqrt(r)

        pop1 = exact_1d_cm6_population(r, lam)
        pop2 = exact_2d_hex_cm6_population(r, lam)
        if not pop1["cs_bound_ok"]:
            violations += 1
        if pop2["mean_ops_over_sr"] >= pop1["mean_ops_over_sr"]:
            all_2d_beat_1d = False

        # Real-EC solves: 40 targets for k<=18, 20 for k=20, 12 for k=22
        n_trials = 40 if k <= 18 else (20 if k == 20 else 12)
        targets = [rng.randrange(1, r) for _ in range(n_trials)]
        Q_list = [ec_mul(n, P, p) for n in targets]

        std_ops_list = []
        cm1_ops_list = []
        hex2_ops_list = []
        rho_ops_list = []

        for n_true, Q in zip(targets, Q_list):
            if k <= 18:
                n_s, op_s = solve_standard_bsgs(curve, Q)
                total_ec_solves += 1
                if n_s == n_true and ec_mul(n_s, P, p) == Q:
                    total_ec_verified += 1
                else:
                    violations += 1
                std_ops_list.append(op_s)

            n_1, op_1, _, _ = solve_1d_cm6_bsgs(curve, Q)
            total_ec_solves += 1
            if n_1 == n_true and ec_mul(n_1, P, p) == Q:
                total_ec_verified += 1
            else:
                violations += 1
            cm1_ops_list.append(op_1)

            n_2, op_2, _, _ = solve_2d_hex_cm6_bsgs(curve, Q)
            total_ec_solves += 1
            if n_2 == n_true and ec_mul(n_2, P, p) == Q:
                total_ec_verified += 1
            else:
                violations += 1
            hex2_ops_list.append(op_2)

            if k <= 18:
                n_r, op_r, _ = solve_g6_pollard_rho(curve, Q, rng)
                total_ec_solves += 1
                if n_r == n_true and ec_mul(n_r, P, p) == Q:
                    total_ec_verified += 1
                else:
                    violations += 1
                rho_ops_list.append(op_r)

        prefix = f"k{k}"
        out[f"{prefix}_p"] = p
        out[f"{prefix}_c"] = curve["c"]
        out[f"{prefix}_b"] = b
        out[f"{prefix}_r"] = r
        out[f"{prefix}_1d_pop_over_sr"] = round(pop1["mean_ops_over_sr"], 6)
        out[f"{prefix}_1d_max_over_sr"] = round(pop1["max_ops_over_sr"], 6)
        out[f"{prefix}_2d_pop_over_sr"] = round(pop2["mean_ops_over_sr"], 6)
        out[f"{prefix}_2d_max_over_sr"] = round(pop2["max_ops_over_sr"], 6)
        out[f"{prefix}_2d_emp_over_sr"] = round((sum(hex2_ops_list) / n_trials) / sr, 6)
        out[f"{prefix}_1d_emp_over_sr"] = round((sum(cm1_ops_list) / n_trials) / sr, 6)
        if k <= 18:
            out[f"{prefix}_std_emp_over_sr"] = round((sum(std_ops_list) / n_trials) / sr, 6)
            out[f"{prefix}_rho_emp_over_sr"] = round((sum(rho_ops_list) / n_trials) / sr, 6)

    # Part C: Resonant curve p=700237, b=3, r=700933 (10 real-EC targets)
    pop1_res = exact_1d_cm6_population(res_curve["r"], res_curve["lam"])
    pop2_res = exact_2d_hex_cm6_population(res_curve["r"], res_curve["lam"])
    res_1d_ops = []
    res_2d_ops = []
    for _ in range(10):
        n_true = rng.randrange(1, res_curve["r"])
        Q = ec_mul(n_true, res_curve["P"], res_curve["p"])
        n1, op1, _, _ = solve_1d_cm6_bsgs(res_curve, Q)
        n2, op2, _, _ = solve_2d_hex_cm6_bsgs(res_curve, Q)
        total_ec_solves += 2
        if n1 == n_true and ec_mul(n1, res_curve["P"], res_curve["p"]) == Q:
            total_ec_verified += 1
        else:
            violations += 1
        if n2 == n_true and ec_mul(n2, res_curve["P"], res_curve["p"]) == Q:
            total_ec_verified += 1
        else:
            violations += 1
        res_1d_ops.append(op1)
        res_2d_ops.append(op2)
    sr_res = math.sqrt(res_curve["r"])
    out["res700237_r"] = res_curve["r"]
    out["res700237_1d_pop_over_sr"] = round(pop1_res["mean_ops_over_sr"], 6)
    out["res700237_2d_pop_over_sr"] = round(pop2_res["mean_ops_over_sr"], 6)
    out["res700237_1d_emp_over_sr"] = round((sum(res_1d_ops) / len(res_1d_ops)) / sr_res, 6)
    out["res700237_2d_emp_over_sr"] = round((sum(res_2d_ops) / len(res_2d_ops)) / sr_res, 6)
    out["res700237_speedup_2d_vs_1d"] = round(
        pop1_res["mean_ops_over_sr"] / pop2_res["mean_ops_over_sr"], 6
    )

    # Part D: 100-prime Steinhaus resonance scan above 2^18 (exact 1D vs 2D on worst prime)
    scan_1d = []
    worst_r = None
    worst_lam = None
    worst_val = -1.0
    r_cand = 262144
    while len(scan_1d) < 100:
        r_cand += 1
        if r_cand % 3 == 1 and is_prime(r_cand):
            lam_c = cube_root_unity(r_cand)
            st1 = exact_1d_cm6_population(r_cand, lam_c)
            if not st1["cs_bound_ok"]:
                violations += 1
            v = st1["mean_ops_over_sr"]
            scan_1d.append(v)
            if v > worst_val:
                worst_val = v
                worst_r = r_cand
                worst_lam = lam_c
    scan_1d.sort()
    worst_2d = exact_2d_hex_cm6_population(worst_r, worst_lam)
    out["scan100_1d_min"] = round(scan_1d[0], 6)
    out["scan100_1d_median"] = round(scan_1d[50], 6)
    out["scan100_1d_mean"] = round(sum(scan_1d) / len(scan_1d), 6)
    out["scan100_1d_p90"] = round(scan_1d[90], 6)
    out["scan100_1d_max"] = round(scan_1d[-1], 6)
    out["scan100_worst_r"] = worst_r
    out["scan100_worst_2d_pop"] = round(worst_2d["mean_ops_over_sr"], 6)
    out["scan100_worst_speedup_2d_vs_1d"] = round(worst_val / worst_2d["mean_ops_over_sr"], 6)

    out["total_ec_solves"] = total_ec_solves
    out["total_ec_verified"] = total_ec_verified
    out["all_2d_beat_1d"] = all_2d_beat_1d
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and tile_checks == 20
        and total_ec_solves == total_ec_verified
        and all_2d_beat_1d
        and worst_2d["mean_ops_over_sr"] < 0.60
        and pop2_res["mean_ops_over_sr"] < 0.60
    )

    elapsed_s = time.perf_counter() - t0
    sys.stderr.write(f"verify_t0104_hex_bsgs elapsed: {elapsed_s:.3f}s\n")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
