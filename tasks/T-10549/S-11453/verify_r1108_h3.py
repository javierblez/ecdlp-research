#!/usr/bin/env python3
"""
Deterministic pure-Python benchmark for T-10549 / ECDLP.R1108.H3.

The Lean theorem ECDLP.R1108.H3 proves (inside the stated index-calculus
accounting model) that for m = k + 3 >= 3, F >= 1, Wrel * F^2 * F^k >= r * Tsolve,
Tsolve >= F^k, and WLA >= F^2, one has

    (Wrel + WLA)^2 >= 4 r.

This script does three things on five explicitly listed synthetic prime-order
short-Weierstrass curves over F_p with 13..20-bit primes:

1. Certifies each curve (prime p and r, nonzero discriminant, point on curve,
   exact point count r, and [r]P = O).
2. Measures empirical factor-base relation-collection work per relation Wrel
   for m = 2 and m = 3, compares it with the F^2 linear-algebra lower bound
   and the H3/H1 envelopes, and independently solves toy index-calculus DLPs
   over Z/rZ by Gaussian elimination (every solution is verified as [n]P = Q).
3. Runs standard BSGS in affine coordinates and in mixed Jacobian coordinates
   (with batch normalization) and reports field-multiplication, inversion, and
   bit-operation counts versus sqrt(r).

All arithmetic is pure Python (stdlib only), deterministic, and all submitted
solutions are checked directly on the curve.
"""

import json
import math
import random
import sys
import time

# ---------------------------------------------------------------------------
# Explicit deterministic prime-order curves.
# Each tuple is (p, a, b, P=(x,y), r=#E(F_p)) with a = 1, small deterministic b,
# and P the first valid affine point found by scanning x >= 0 and taking the
# smaller square root y.  The full order r is certified below by exact counting.
# ---------------------------------------------------------------------------
CURVES = [
    (4099, 1, 34, (1, 6), 4049),
    (16411, 1, 36, (0, 6), 16657),
    (65537, 1, 154, (0, 19978), 65167),
    (262147, 1, 6, (0, 54149), 262111),
    (1048573, 1, 14, (1, 4), 1048193),
]

SEED = 1108
PROBE_RELATIONS = 60


# ---------------------------------------------------------------------------
# Basic integer and elliptic-curve arithmetic (raw, uncounted).
# ---------------------------------------------------------------------------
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


def legendre_symbol(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre_symbol(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre_symbol(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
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


def curve_order(p, a, b):
    """Exact #E(F_p) by summing 1 + Legendre(x^3 + ax + b) over x in F_p."""
    count = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        ls = legendre_symbol(rhs, p)
        if ls == 0:
            count += 1
        elif ls == 1:
            count += 2
    return count


def pt_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def pt_add(P, Q, p, a):
    """Raw affine short-Weierstrass addition; None denotes infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def pt_mul(P, k, p, a):
    """Raw affine scalar multiplication."""
    if k < 0:
        k = -k
        P = pt_neg(P, p)
    R = None
    B = P
    while k:
        if k & 1:
            R = pt_add(R, B, p, a)
        B = pt_add(B, B, p, a)
        k >>= 1
    return R


def point_on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def certify_curves():
    certified = []
    for (p, a, b, P, r) in CURVES:
        ok = True
        ok = ok and is_prime(p)
        ok = ok and is_prime(r)
        ok = ok and ((4 * a * a * a + 27 * b * b) % p != 0)
        ok = ok and point_on_curve(P, p, a, b)
        ok = ok and (pt_mul(P, r, p, a) is None)
        order = curve_order(p, a, b)
        ok = ok and (order == r)
        certified.append({
            "p": p, "a": a, "b": b, "P": P, "r": r,
            "bit_length": p.bit_length(),
            "exact_order": order,
            "certified": bool(ok),
        })
    return certified


# ---------------------------------------------------------------------------
# Deterministic factor base and empirical relation-collection probes.
# ---------------------------------------------------------------------------
def make_factor_base(P, r, F, p, a, seed):
    rng = random.Random(seed)
    used = set()
    scalars = []
    points = []
    while len(scalars) < F:
        s = rng.randrange(1, r)
        if s in used:
            continue
        used.add(s)
        scalars.append(s)
        points.append(pt_mul(P, s, p, a))
    return scalars, points


def relation_probe_m2(P, r, p, a, F, fpts, seed, want):
    """Measure on-the-fly m=2 relation work: for each candidate k scan F points.

    The group operation count counts updating [k]P and testing [k]P - R_i
    against the factor-base hash (one affine addition per probe).
    """
    fb_map = {fpts[i]: i for i in range(F)}
    neg_pts = [pt_neg(R, p) for R in fpts]
    rng = random.Random(seed)
    ops_list = []
    total_ops = 0
    found = 0
    k = 0
    cur = None
    # Randomize the starting scalar deterministically to avoid tiny-k bias.
    k = rng.randrange(1, r)
    cur = pt_mul(P, k, p, a)
    while found < want:
        # Advance to next non-zero scalar deterministically.
        k += 1
        if k >= r:
            k = 1
            cur = P
        else:
            cur = pt_add(cur, P, p, a)
        local_ops = 1
        hit = None
        for i in range(F):
            diff = pt_add(cur, neg_pts[i], p, a)
            local_ops += 1
            j = fb_map.get(diff)
            if j is not None:
                hit = (i, j, k)
                break
        total_ops += local_ops
        if hit is not None:
            ops_list.append(local_ops)
            found += 1
    return {
        "probe_relations": found,
        "probe_ops_per_relation": ops_list,
        "probe_mean_ops": total_ops / found,
        "probe_total_ops": total_ops,
    }


def relation_probe_m3(P, r, p, a, F, fpts, seed, want):
    """Measure on-the-fly m=3 relation work against a pair-sum table.

    Pair sums R_i + R_j (i <= j) are precomputed once.  For each candidate k
    the scanner probes [k]P - R_i against the pair table.
    """
    pair_table = {}
    setup_ops = 0
    for i in range(F):
        for j in range(i, F):
            s = pt_add(fpts[i], fpts[j], p, a)
            setup_ops += 1
            if s not in pair_table:
                pair_table[s] = []
            pair_table[s].append((i, j))
    neg_pts = [pt_neg(R, p) for R in fpts]
    rng = random.Random(seed)
    ops_list = []
    total_ops = 0
    found = 0
    k = rng.randrange(1, r)
    cur = pt_mul(P, k, p, a)
    while found < want:
        k += 1
        if k >= r:
            k = 1
            cur = P
        else:
            cur = pt_add(cur, P, p, a)
        local_ops = 1
        hit = None
        for i in range(F):
            diff = pt_add(cur, neg_pts[i], p, a)
            local_ops += 1
            if diff in pair_table:
                a_idx, b_idx = pair_table[diff][0]
                hit = (i, a_idx, b_idx, k)
                break
        total_ops += local_ops
        if hit is not None:
            ops_list.append(local_ops)
            found += 1
    return {
        "probe_relations": found,
        "setup_ops": setup_ops,
        "probe_ops_per_relation": ops_list,
        "probe_mean_ops": total_ops / found,
        "probe_total_ops": total_ops,
    }


# ---------------------------------------------------------------------------
# Linear algebra over Z/rZ (r prime).
# ---------------------------------------------------------------------------
def insert_row(basis, row, F, r):
    """Insert dense row of length F+1 into echelon basis; return (added, mul_ops)."""
    row = [v % r for v in row]
    la_muls = 0
    for col in range(F):
        v = row[col]
        if v:
            br = basis[col]
            if br is not None:
                factor = v
                for j in range(col, F + 1):
                    row[j] = (row[j] - factor * br[j]) % r
                    la_muls += 1
            else:
                inv = pow(v, -1, r)
                for j in range(col, F + 1):
                    row[j] = (row[j] * inv) % r
                    la_muls += 1
                basis[col] = row
                return True, la_muls
    return False, la_muls


def back_substitute(basis, F, r):
    x = [0] * F
    for col in range(F - 1, -1, -1):
        row = basis[col]
        val = row[F]
        for j in range(col + 1, F):
            val = (val - row[j] * x[j]) % r
        x[col] = val % r
    return x


def solve_dlp_index_calculus(curve, m, F, seed):
    """Collect rank-F relations with an optimized pair-sum table and solve DLP."""
    p, a, r = curve["p"], curve["a"], curve["r"]
    P = curve["P"]
    scalars, fpts = make_factor_base(P, r, F, p, a, seed)
    basis = [None] * F
    rank = 0
    la_muls = 0
    rel_collect_ops = 0

    # Precompute all m=2 pair sums: needed directly for m=2 hits and as the
    # meet-in-the-middle table for m=3.
    pair_table = {}
    for i in range(F):
        for j in range(i, F):
            s = pt_add(fpts[i], fpts[j], p, a)
            rel_collect_ops += 1
            if s not in pair_table:
                pair_table[s] = []
            pair_table[s].append((i, j))

    neg_pts = [pt_neg(R, p) for R in fpts]
    k = 0
    cur = None
    # Deterministic start scalar; search sequentially over k values.
    k = 0
    cur = None
    while rank < F and k < r - 1:
        k += 1
        if cur is None:
            cur = P
        else:
            cur = pt_add(cur, P, p, a)
        rel_collect_ops += 1
        if m == 2:
            hits = pair_table.get(cur)
            if hits:
                for (i, j) in hits:
                    row = [0] * (F + 1)
                    row[i] = (row[i] + 1) % r
                    row[j] = (row[j] + 1) % r
                    row[F] = k % r
                    added, ops = insert_row(basis, row, F, r)
                    la_muls += ops
                    if added:
                        rank += 1
                    if rank == F:
                        break
        elif m == 3:
            for i in range(F):
                diff = pt_add(cur, neg_pts[i], p, a)
                rel_collect_ops += 1
                hits = pair_table.get(diff)
                if hits:
                    for (ii, jj) in hits:
                        row = [0] * (F + 1)
                        row[i] = (row[i] + 1) % r
                        row[ii] = (row[ii] + 1) % r
                        row[jj] = (row[jj] + 1) % r
                        row[F] = k % r
                        added, ops = insert_row(basis, row, F, r)
                        la_muls += ops
                        if added:
                            rank += 1
                        if rank == F:
                            break
                    if rank == F:
                        break
        else:
            raise ValueError("m must be 2 or 3")

    if rank < F:
        return {"solved": False, "rank": rank}

    xs = back_substitute(basis, F, r)
    # The factor-base logs were chosen by construction; check the solver found them.
    logs_match = all(xs[i] == scalars[i] % r for i in range(F))
    if m == 2:
        Q = pt_add(fpts[0], fpts[1], p, a)
        n = (xs[0] + xs[1]) % r
        known_n = (scalars[0] + scalars[1]) % r
    else:
        Q = pt_add(pt_add(fpts[0], fpts[1], p, a), fpts[2], p, a)
        n = (xs[0] + xs[1] + xs[2]) % r
        known_n = (scalars[0] + scalars[1] + scalars[2]) % r
    verified = (pt_mul(P, n, p, a) == Q) and (n == known_n)
    return {
        "solved": bool(verified and logs_match),
        "rank": rank,
        "logs_match": logs_match,
        "scalar_n": n,
        "known_n": known_n,
        "relation_collection_ops": rel_collect_ops,
        "dense_la_mul_ops": la_muls,
        "verified": bool(verified),
    }


# ---------------------------------------------------------------------------
# Counted field arithmetic and BSGS in affine / Jacobian coordinates.
# ---------------------------------------------------------------------------
class FieldCounter:
    def __init__(self):
        self.muls = 0
        self.invs = 0
        self.adds = 0

    def mul(self, x, y, p):
        self.muls += 1
        return (x * y) % p

    def inv(self, x, p):
        self.invs += 1
        return pow(x, -1, p)


def affine_add_count(P, Q, p, a, fc):
    fc.adds += 1
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        num = (3 * x1 * x1 + a) % p
        invden = fc.inv((2 * y1) % p, p)
        lam = fc.mul(num, invden, p)
    else:
        num = (y2 - y1) % p
        invden = fc.inv((x2 - x1) % p, p)
        lam = fc.mul(num, invden, p)
    x3 = (fc.mul(lam, lam, p) - x1 - x2) % p
    y3 = (fc.mul(lam, (x1 - x3) % p, p) - y1) % p
    return (x3, y3)


def affine_mul_count(P, k, p, a, fc):
    if k < 0:
        k = -k
        P = pt_neg(P, p)
    R = None
    B = P
    while k:
        if k & 1:
            R = affine_add_count(R, B, p, a, fc)
        B = affine_add_count(B, B, p, a, fc)
        k >>= 1
    return R


def jac_double_count(P, p, a, fc):
    if P is None:
        return None
    X1, Y1, Z1 = P
    if Y1 == 0:
        return None
    XX = fc.mul(X1, X1, p)
    YY = fc.mul(Y1, Y1, p)
    YYYY = fc.mul(YY, YY, p)
    ZZ = fc.mul(Z1, Z1, p)
    ZZZZ = fc.mul(ZZ, ZZ, p)
    aZZZZ = fc.mul(a, ZZZZ, p)
    S = fc.mul(4, fc.mul(X1, YY, p), p)
    M = (3 * XX + aZZZZ) % p
    T = (fc.mul(M, M, p) - 2 * S) % p
    X3 = T
    Y3 = (fc.mul(M, (S - T) % p, p) - 8 * YYYY) % p
    Z3 = fc.mul(2, fc.mul(Y1, Z1, p), p)
    if Z3 == 0:
        return None
    return (X3, Y3, Z3)


def jac_add_count(P, Q, p, a, fc):
    """General Jacobian + Jacobian addition, counted."""
    if P is None:
        return Q
    if Q is None:
        return P
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    Z1sq = fc.mul(Z1, Z1, p)
    Z2sq = fc.mul(Z2, Z2, p)
    U1 = fc.mul(X1, Z2sq, p)
    U2 = fc.mul(X2, Z1sq, p)
    Z1cube = fc.mul(Z1sq, Z1, p)
    Z2cube = fc.mul(Z2sq, Z2, p)
    S1 = fc.mul(Y1, Z2cube, p)
    S2 = fc.mul(Y2, Z1cube, p)
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    if H == 0:
        if R == 0:
            return jac_double_count(P, p, a, fc)
        return None
    HH = fc.mul(H, H, p)
    HHH = fc.mul(HH, H, p)
    V = fc.mul(U1, HH, p)
    X3 = (fc.mul(R, R, p) - HHH - 2 * V) % p
    Y3 = (fc.mul(R, (V - X3) % p, p) - fc.mul(S1, HHH, p)) % p
    Z3 = fc.mul(fc.mul(H, Z1, p), Z2, p)
    if Z3 == 0:
        return None
    return (X3, Y3, Z3)


def jac_mul_count(P, k, p, a, fc):
    if k < 0:
        k = -k
        P = pt_neg(P, p)
    R = None
    base = (P[0], P[1], 1)
    while k:
        if k & 1:
            R = jac_add_count(R, base, p, a, fc)
        base = jac_double_count(base, p, a, fc)
        k >>= 1
    return R


def jac_add_mixed_count(P, Qaff, p, a, fc):
    """Jacobian P plus affine Q=(x2,y2), counted."""
    if Qaff is None:
        return P
    if P is None:
        return (Qaff[0], Qaff[1], 1)
    x2, y2 = Qaff
    X1, Y1, Z1 = P
    Z1sq = fc.mul(Z1, Z1, p)
    U2 = fc.mul(x2, Z1sq, p)
    Z1cube = fc.mul(Z1sq, Z1, p)
    S2 = fc.mul(y2, Z1cube, p)
    H = (U2 - X1) % p
    R = (S2 - Y1) % p
    if H == 0:
        if R == 0:
            return jac_double_count(P, p, a, fc)
        return None
    HH = fc.mul(H, H, p)
    HHH = fc.mul(HH, H, p)
    V = fc.mul(X1, HH, p)
    X3 = (fc.mul(R, R, p) - HHH - 2 * V) % p
    Y3 = (fc.mul(R, (V - X3) % p, p) - fc.mul(Y1, HHH, p)) % p
    Z3 = fc.mul(H, Z1, p)
    if Z3 == 0:
        return None
    return (X3, Y3, Z3)


def batch_jac_to_affine(points, p, fc):
    """Normalize a list of Jacobian points using one inversion (all non-infinity)."""
    idx = [i for i, P in enumerate(points) if P is not None]
    result = [None] * len(points)
    if not idx:
        return result
    zs = [points[i][2] % p for i in idx]
    n = len(zs)
    prefix = [1] * (n + 1)
    for i in range(n):
        prefix[i + 1] = fc.mul(prefix[i], zs[i], p)
    inv_total = fc.inv(prefix[n], p)
    invs = [0] * n
    for i in range(n - 1, -1, -1):
        invs[i] = fc.mul(inv_total, prefix[i], p)
        inv_total = fc.mul(inv_total, zs[i], p)
    for pos, i in enumerate(idx):
        X, Y, Z = points[i]
        iz = invs[pos]
        iz2 = fc.mul(iz, iz, p)
        iz3 = fc.mul(iz2, iz, p)
        x = fc.mul(X, iz2, p)
        y = fc.mul(Y, iz3, p)
        result[i] = (x, y)
    return result


def affine_bsgs_count(P, Q, r, p, a):
    fc = FieldCounter()
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    # Baby table: jP for j = 0..m-1.
    table = {None: 0}
    cur = None
    for j in range(1, m):
        cur = affine_add_count(cur, P, p, a, fc)
        table[cur] = j
    step = affine_mul_count(P, m, p, a, fc)
    stride = pt_neg(step, p)
    cur = Q
    n = None
    for i in range(m):
        if cur in table:
            n = (i * m + table[cur]) % r
            break
        if i + 1 < m:
            cur = affine_add_count(cur, stride, p, a, fc)
    if n is None:
        raise ValueError("affine BSGS failed")
    if affine_mul_count(P, n, p, a, fc) != Q:
        raise ValueError("affine BSGS verification failed")
    return {"n": n, "m": m, "field_muls": fc.muls, "inversions": fc.invs,
            "group_ops": fc.adds}


def jacobian_bsgs_count(P, Q, r, p, a):
    fc = FieldCounter()
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    # Baby points in Jacobian: first P at infinity? Compute jP for j=0..m-1.
    babies = [None]
    cur = None
    for j in range(1, m):
        cur = jac_add_mixed_count(cur, P, p, a, fc)
        babies.append(cur)
    # Stride [m]P computed in Jacobian and normalized once (one inversion).
    R = jac_mul_count(P, m, p, a, fc)
    affine_pts = batch_jac_to_affine([R], p, fc)
    stride_aff = pt_neg(affine_pts[0], p)
    # Giant points in Jacobian starting from Q (affine).
    giants = []
    cur = (Q[0], Q[1], 1)
    for i in range(m):
        giants.append(cur)
        if i + 1 < m:
            cur = jac_add_mixed_count(cur, stride_aff, p, a, fc)
    # Batch normalize babies and giants together with one inversion.
    all_pts = babies + giants
    aff_all = batch_jac_to_affine(all_pts, p, fc)
    aff_babies = aff_all[:m]
    aff_giants = aff_all[m:]
    table = {}
    for j, pt in enumerate(aff_babies):
        if pt not in table:
            table[pt] = j
    n = None
    for i, pt in enumerate(aff_giants):
        if pt in table:
            n = (i * m + table[pt]) % r
            break
    if n is None:
        raise ValueError("Jacobian BSGS failed")
    # Verify with an affine scalar multiplication (same verification cost model).
    verify = affine_mul_count(P, n, p, a, fc)
    if verify != Q:
        raise ValueError("Jacobian BSGS verification failed")
    return {"n": n, "m": m, "field_muls": fc.muls, "inversions": fc.invs,
            "group_ops": fc.adds}


# ---------------------------------------------------------------------------
# Main benchmark.
# ---------------------------------------------------------------------------
def log_log_slope(xs, ys):
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((x - mx) * (y - my) for x, y in zip(lx, ly))
    den = sum((x - mx) ** 2 for x in lx)
    return num / den


def main():
    t0 = time.time()
    rng_seed = SEED
    curves = certify_curves()
    all_certified = all(c["certified"] for c in curves)

    factor_rows = []
    bsgs_rows = []
    solved_count = 0
    bsgs_verified_count = 0
    barrier_violations = 0

    for ci, c in enumerate(curves):
        p, a, b, P, r = c["p"], c["a"], c["b"], c["P"], c["r"]
        bits = p.bit_length()
        sqrt_r = math.sqrt(r)
        m2_envelope = (27.0 / 4.0) ** (1.0 / 3.0) * (r ** (2.0 / 3.0))
        m3_envelope = 2.0 * sqrt_r

        for m in (2, 3):
            if m == 2:
                F = max(4, int(round(r ** (1.0 / 3.0))))
                if F ** 3 < r:
                    F += 1
            else:
                F = max(4, int(round(r ** (1.0 / 4.0))))
                if F ** 4 < r:
                    F += 1

            probe_seed = rng_seed * 100003 + ci * 1009 + m * 17 + F
            _, fpts = make_factor_base(P, r, F, p, a, probe_seed)
            if m == 2:
                probe = relation_probe_m2(P, r, p, a, F, fpts,
                                          probe_seed + 1, PROBE_RELATIONS)
            else:
                probe = relation_probe_m3(P, r, p, a, F, fpts,
                                          probe_seed + 1, PROBE_RELATIONS)

            w_rel_emp = probe["probe_mean_ops"]
            w_la_model = F * F
            total_model = w_rel_emp + w_la_model
            envelope = m2_envelope if m == 2 else m3_envelope
            ratio = total_model / envelope

            # Hypothesis checks corresponding to the two Lean assumptions.
            if m == 2:
                hypo_ok = (F * w_rel_emp >= r)
                barrier_ok = (4.0 * (total_model ** 3) >= 27.0 * (r ** 2))
            else:
                hypo_ok = ((F * F) * w_rel_emp >= r)
                barrier_ok = (total_model ** 2 >= 4.0 * r)
            if not barrier_ok:
                barrier_violations += 1

            # Independent index-calculus solve using an optimized relation table.
            solve_seed = probe_seed + 2
            solved = solve_dlp_index_calculus(c, m, F, solve_seed)
            if solved.get("solved"):
                solved_count += 1

            factor_rows.append({
                "p": p, "a": a, "b": b, "P": list(P), "r": r,
                "bit_length": bits, "m": m, "F": F,
                "F_over_r_cuberoot": F / (r ** (1.0 / 3.0)),
                "probe_relations": probe["probe_relations"],
                "W_rel_empirical": w_rel_emp,
                "W_LA_model_F2": w_la_model,
                "W_LA_dense_measured": solved.get("dense_la_mul_ops"),
                "total_model_work": total_model,
                "envelope_m2_27over4_r2over3": m2_envelope,
                "envelope_m3_2sqrt_r": m3_envelope,
                "ratio_to_envelope": ratio,
                "hypothesis_ok": bool(hypo_ok),
                "barrier_inequality_ok": bool(barrier_ok),
                "solve": solved,
                "proved_vs_experimental": (
                    "Lean-proved conditional barrier; empirical W_rel and DLP "
                    "certificates are experimental"
                ),
            })

        # BSGS coordinate-system counts.
        bsgs_seed = rng_seed * 300007 + ci * 101 + 7
        brng = random.Random(bsgs_seed)
        n_target = brng.randrange(1, r)
        Q = pt_mul(P, n_target, p, a)
        aff = affine_bsgs_count(P, Q, r, p, a)
        jac = jacobian_bsgs_count(P, Q, r, p, a)
        aff_ok = (aff["n"] == n_target) and (pt_mul(P, aff["n"], p, a) == Q)
        jac_ok = (jac["n"] == n_target) and (pt_mul(P, jac["n"], p, a) == Q)
        if aff_ok:
            bsgs_verified_count += 1
        if jac_ok:
            bsgs_verified_count += 1

        # Bit-operation model: field multiplication costs b^2 bit operations,
        # and one extended-Euclidean inversion is modeled as 3 field mults.
        # Also report the naive Fermat-exponentiation inversion cost ~1.5*b*M_b.
        b2 = bits * bits
        aff_bit_ops_euclid = (aff["field_muls"] + 3 * aff["inversions"]) * b2
        jac_bit_ops_euclid = (jac["field_muls"] + 3 * jac["inversions"]) * b2
        aff_bit_ops_fermat = (aff["field_muls"] + 3 * bits * aff["inversions"]) * b2
        jac_bit_ops_fermat = (jac["field_muls"] + 3 * bits * jac["inversions"]) * b2
        bsgs_rows.append({
            "p": p, "r": r, "bit_length": bits, "target_n": n_target,
            "sqrt_r": sqrt_r,
            "affine": aff,
            "jacobian": jac,
            "affine_verified": bool(aff_ok),
            "jacobian_verified": bool(jac_ok),
            "bit_model": {
                "field_mul_bit_ops": b2,
                "euclid_inversion_equivalent_muls": 3,
                "fermat_inversion_equivalent_muls": 3 * bits,
            },
            "affine_bit_ops_euclid": aff_bit_ops_euclid,
            "jacobian_bit_ops_euclid": jac_bit_ops_euclid,
            "affine_bit_ops_fermat": aff_bit_ops_fermat,
            "jacobian_bit_ops_fermat": jac_bit_ops_fermat,
            "affine_bit_ops_euclid_over_sqrt_r": aff_bit_ops_euclid / sqrt_r,
            "jacobian_bit_ops_euclid_over_sqrt_r": jac_bit_ops_euclid / sqrt_r,
            "affine_bit_ops_fermat_over_sqrt_r": aff_bit_ops_fermat / sqrt_r,
            "jacobian_bit_ops_fermat_over_sqrt_r": jac_bit_ops_fermat / sqrt_r,
        })

    # Empirical log-log slopes of model work versus r by m.
    rs2 = [row["r"] for row in factor_rows if row["m"] == 2]
    ws2 = [row["total_model_work"] for row in factor_rows if row["m"] == 2]
    rs3 = [row["r"] for row in factor_rows if row["m"] == 3]
    ws3 = [row["total_model_work"] for row in factor_rows if row["m"] == 3]
    slope_m2 = log_log_slope(rs2, ws2)
    slope_m3 = log_log_slope(rs3, ws3)

    all_barrier_ok = (barrier_violations == 0)
    all_ratios_ge_one = all(row["ratio_to_envelope"] >= 1.0 for row in factor_rows)
    all_solves_ok = (solved_count == 2 * len(curves))
    all_bsgs_ok = (bsgs_verified_count == 2 * len(curves))
    # The empirical ratios can fluctuate around the envelope constants; record
    # barrier inequality as the pass criterion and report empirical ratios.
    ok = (all_certified and all_solves_ok and all_bsgs_ok and
          all_barrier_ok and all_ratios_ge_one)

    summary = {
        "ok": bool(ok),
        "task": "T-10549",
        "theorem": "ECDLP.R1108.H3",
        "seed": SEED,
        "probe_relations_per_case": PROBE_RELATIONS,
        "all_curves_certified": bool(all_certified),
        "all_factor_barrier_inequalities_ok": bool(all_barrier_ok),
        "all_ratios_to_envelope_ge_one": bool(all_ratios_ge_one),
        "all_index_calculus_solves_verified": bool(all_solves_ok),
        "all_bsgs_recoveries_verified": bool(all_bsgs_ok),
        "solved_dlp_certificates": solved_count,
        "bsgs_dlp_certificates": bsgs_verified_count,
        "barrier_violations": barrier_violations,
        "empirical_scaling_slope_m2": slope_m2,
        "empirical_scaling_slope_m3": slope_m3,
        "proved_envelope_exponents": {"m2": 2.0 / 3.0, "m3": 0.5},
        "runtime_seconds": round(time.time() - t0, 3),
        "curves": curves,
        "factor_base_benchmark": factor_rows,
        "bsgs_coordinate_benchmark": bsgs_rows,
    }

    print("=== T-10549 R1108.H3 FACTOR-BASE / BIT-COMPLEXITY BENCHMARK ===")
    for row in factor_rows:
        print(
            "p=%d bits=%d m=%d F=%d | Wrel_emp=%.2f F^2=%d "
            "denseLA=%s total=%.2f ratio_env=%.3f hypo=%s barrier=%s solve=%s" % (
                row["p"], row["bit_length"], row["m"], row["F"],
                row["W_rel_empirical"], row["W_LA_model_F2"],
                row["W_LA_dense_measured"], row["total_model_work"],
                row["ratio_to_envelope"], row["hypothesis_ok"],
                row["barrier_inequality_ok"], row["solve"].get("solved")))
    for row in bsgs_rows:
        print(
            "BSGS p=%d bits=%d | affine M=%d I=%d bitE=%d | "
            "jac M=%d I=%d bitE=%d | bitE/sqrt(r): aff=%.1f jac=%.1f" % (
                row["p"], row["bit_length"],
                row["affine"]["field_muls"], row["affine"]["inversions"],
                row["affine_bit_ops_euclid"],
                row["jacobian"]["field_muls"], row["jacobian"]["inversions"],
                row["jacobian_bit_ops_euclid"],
                row["affine_bit_ops_euclid_over_sqrt_r"],
                row["jacobian_bit_ops_euclid_over_sqrt_r"]))
    print("Scaling slopes: m=2 %.4f (expected 2/3), m=3 %.4f (expected 1/2)" % (
        slope_m2, slope_m3))
    print("Certified=%s solves=%d/%d bsgs=%d/%d barrier_violations=%d runtime=%.2fs" % (
        all_certified, solved_count, 2 * len(curves),
        bsgs_verified_count, 2 * len(curves), barrier_violations,
        summary["runtime_seconds"]))
    print("ECDLP_RESULT_JSON:" + json.dumps({
        "ok": bool(ok),
        "all_curves_certified": bool(all_certified),
        "solved_dlp_certificates": solved_count,
        "bsgs_dlp_certificates": bsgs_verified_count,
        "barrier_violations": barrier_violations,
        "all_ratios_to_envelope_ge_one": bool(all_ratios_ge_one),
        "empirical_scaling_slope_m2": round(slope_m2, 6),
        "empirical_scaling_slope_m3": round(slope_m3, 6),
        "runtime_seconds": summary["runtime_seconds"],
    }, separators=(",", ":")))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
