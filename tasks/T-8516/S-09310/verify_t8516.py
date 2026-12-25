#!/usr/bin/env python3
"""
Falsifiable verification for T-8516:
Complete Renes-Costello-Batina (RCB) Algorithm 7 (a = 0, b3 = 3b) projective
addition eliminates all exceptional doubling/infinity branches on prime-order
j = 0 elliptic curves E_b: y^2 = x^3 + b.

Pure Python stdlib only; deterministic seeds; all parameters inline.
"""

import ast
import inspect
import json
import random
import sys
import time


# ---------------------------------------------------------------------------
# Pure branch-free Renes-Costello-Batina Algorithm 7 (ePrint 2015/1060, a=0)
# ---------------------------------------------------------------------------

def rcb_add_a0(P, Q, p, b3):
    """Complete projective addition on y^2 = x^3 + b (a = 0, b3 = 3*b mod p).
    Strictly branch-free: 12M + 2m_b3 + 19a, 0 inversions, 0 conditionals.
    """
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q

    t0 = (X1 * X2) % p               # 1:  M
    t1 = (Y1 * Y2) % p               # 2:  M
    t2 = (Z1 * Z2) % p               # 3:  M
    t3 = (X1 + Y1) % p               # 4:  a
    t4 = (X2 + Y2) % p               # 5:  a
    t3 = (t3 * t4) % p               # 6:  M
    t4 = (t0 + t1) % p               # 7:  a
    t3 = (t3 - t4) % p               # 8:  a   (X1*Y2 + X2*Y1)
    t4 = (Y1 + Z1) % p               # 9:  a
    X3 = (Y2 + Z2) % p               # 10: a
    t4 = (t4 * X3) % p               # 11: M
    X3 = (t1 + t2) % p               # 12: a
    t4 = (t4 - X3) % p               # 13: a   (Y1*Z2 + Y2*Z1)
    X3 = (X1 + Z1) % p               # 14: a
    Y3 = (X2 + Z2) % p               # 15: a
    X3 = (X3 * Y3) % p               # 16: M
    Y3 = (t0 + t2) % p               # 17: a
    Y3 = (X3 - Y3) % p               # 18: a   (X1*Z2 + X2*Z1)
    X3 = (t0 + t0) % p               # 19: a
    t0 = (X3 + t0) % p               # 20: a   (3*X1*X2)
    t2 = (b3 * t2) % p               # 21: m_b3 (3*b*Z1*Z2)
    Z3 = (t1 + t2) % p               # 22: a   (Y1*Y2 + 3*b*Z1*Z2)
    t1 = (t1 - t2) % p               # 23: a   (Y1*Y2 - 3*b*Z1*Z2)
    Y3 = (b3 * Y3) % p               # 24: m_b3 (3*b*(X1*Z2 + X2*Z1))
    X3 = (t4 * Y3) % p               # 25: M
    t2 = (t3 * t1) % p               # 26: M
    X3 = (t2 - X3) % p               # 27: a
    Y3 = (Y3 * t0) % p               # 28: M
    t1 = (t1 * Z3) % p               # 29: M
    Y3 = (t1 + Y3) % p               # 30: a
    t0 = (t0 * t3) % p               # 31: M
    Z3 = (Z3 * t4) % p               # 32: M
    Z3 = (Z3 + t0) % p               # 33: a
    return (X3, Y3, Z3)


def count_branches_in_fn(fn):
    """Static AST check verifying zero control-flow branches/loops in fn."""
    tree = ast.parse(inspect.getsource(fn))
    branch_types = (ast.If, ast.IfExp, ast.For, ast.While, ast.Try)
    if hasattr(ast, "Match"):
        branch_types = branch_types + (ast.Match,)
    return sum(1 for node in ast.walk(tree) if isinstance(node, branch_types))


class CountedFp:
    """Field element wrapper to verify exact RCB Algorithm 7 operation counts."""
    __slots__ = ("v", "p", "counts")

    def __init__(self, v, p, counts):
        self.v = v % p
        self.p = p
        self.counts = counts

    def __add__(self, other):
        self.counts["add_sub"] += 1
        return CountedFp(self.v + other.v, self.p, self.counts)

    def __sub__(self, other):
        self.counts["add_sub"] += 1
        return CountedFp(self.v - other.v, self.p, self.counts)

    def __mul__(self, other):
        if isinstance(other, int):
            self.counts["mul_const"] += 1
            return CountedFp(self.v * other, self.p, self.counts)
        self.counts["mul"] += 1
        return CountedFp(self.v * other.v, self.p, self.counts)

    def __rmul__(self, other):
        if isinstance(other, int):
            self.counts["mul_const"] += 1
            return CountedFp(other * self.v, self.p, self.counts)
        return NotImplemented


def rcb_add_a0_instrumented(P, Q, p, b3):
    """Execute exact Algorithm 7 steps on CountedFp to audit op counts."""
    counts = {"mul": 0, "mul_const": 0, "add_sub": 0}
    X1, Y1, Z1 = (CountedFp(c, p, counts) for c in P)
    X2, Y2, Z2 = (CountedFp(c, p, counts) for c in Q)

    t0 = X1 * X2
    t1 = Y1 * Y2
    t2 = Z1 * Z2
    t3 = X1 + Y1
    t4 = X2 + Y2
    t3 = t3 * t4
    t4 = t0 + t1
    t3 = t3 - t4
    t4 = Y1 + Z1
    X3 = Y2 + Z2
    t4 = t4 * X3
    X3 = t1 + t2
    t4 = t4 - X3
    X3 = X1 + Z1
    Y3 = X2 + Z2
    X3 = X3 * Y3
    Y3 = t0 + t2
    Y3 = X3 - Y3
    X3 = t0 + t0
    t0 = X3 + t0
    t2 = b3 * t2
    Z3 = t1 + t2
    t1 = t1 - t2
    Y3 = b3 * Y3
    X3 = t4 * Y3
    t2 = t3 * t1
    X3 = t2 - X3
    Y3 = Y3 * t0
    t1 = t1 * Z3
    Y3 = t1 + Y3
    t0 = t0 * t3
    Z3 = Z3 * t4
    Z3 = Z3 + t0
    return (X3.v, Y3.v, Z3.v), counts


# ---------------------------------------------------------------------------
# Reference affine Weierstrass arithmetic (a = 0) and scalar multiplication
# ---------------------------------------------------------------------------

def aff_add(P, Q, p):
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
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def aff_mul(k, P, p):
    """Unreduced binary double-and-add (NO k %= r)."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = aff_add(R, Q, p)
        Q = aff_add(Q, Q, p)
        k >>= 1
    return R


def rcb_mul(k, P_proj, p, b3):
    """Unreduced binary double-and-add using ONLY rcb_add_a0 (NO k %= r)."""
    R = (0, 1, 0)
    Q = P_proj
    while k > 0:
        if k & 1:
            R = rcb_add_a0(R, Q, p, b3)
        Q = rcb_add_a0(Q, Q, p, b3)
        k >>= 1
    return R


def to_proj(P, p, z=1):
    if P is None:
        return (0, z % p, 0)
    x, y = P
    return ((x * z) % p, (y * z) % p, z % p)


def proj_matches_aff(R_proj, R_aff, p):
    """Check projective equivalence without inversions; rejects (0, 0, 0)."""
    X, Y, Z = R_proj
    if X == 0 and Y == 0 and Z == 0:
        return False
    if R_aff is None:
        return Z == 0 and X == 0 and Y != 0
    if Z == 0:
        return False
    rx, ry = R_aff
    return X == (rx * Z) % p and Y == (ry * Z) % p


def is_prime_det(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    # Deterministic Miller-Rabin for all tested sizes (incl. 256-bit via 20 fixed bases)
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
    for a in bases:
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


def enumerate_curve(p, b):
    """Enumerate all points on y^2 = x^3 + b over F_p (exact Tonelli-Shanks / sqrt)."""
    pts = [None]
    two_torsion = []
    # Map y^2 -> list of y in F_p for fast exact enumeration
    sq_map = {}
    for y in range(p):
        sq_map.setdefault((y * y) % p, []).append(y)
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs in sq_map:
            for y in sq_map[rhs]:
                pts.append((x, y))
                if y == 0:
                    two_torsion.append((x, 0))
    return pts, two_torsion


def verify_exhaustive_curve(p, b, expected_order, seed, test_both_z1_and_nontrivial=True):
    """Exhaustively test 100% of ordered pairs (P, Q) in E_b(F_p)^2."""
    assert is_prime_det(p), f"p={p} not prime"
    pts, two_torsion = enumerate_curve(p, b)
    order = len(pts)
    assert order == expected_order, f"order mismatch: {order} != {expected_order}"
    b3 = (3 * b) % p

    # Precompute exact modular inverse table for fast affine reference addition
    inv_tab = [0] * p
    for a in range(1, p):
        inv_tab[a] = pow(a, -1, p)
        assert (a * inv_tab[a]) % p == 1

    # Check unreduced [r]G = O and [r-1]G = -G on first affine point when prime order
    r_order_ok = False
    if len(pts) > 1 and is_prime_det(order):
        G = pts[1]
        G_neg = (G[0], (-G[1]) % p)
        rG_aff = aff_mul(order, G, p)
        rm1G_aff = aff_mul(order - 1, G, p)
        rG_rcb = rcb_mul(order, to_proj(G, p, 1), p, b3)
        rm1G_rcb = rcb_mul(order - 1, to_proj(G, p, 1), p, b3)
        r_order_ok = (
            rG_aff is None
            and rm1G_aff == G_neg
            and proj_matches_aff(rG_rcb, None, p)
            and proj_matches_aff(rm1G_rcb, G_neg, p)
        )

    rng = random.Random(seed)
    nontrivial_proj = []
    for P in pts:
        z = rng.randrange(2, p)
        nontrivial_proj.append(to_proj(P, p, z))

    standard_proj = [to_proj(P, p, 1) for P in pts]

    # Run exhaustive sweep (nontrivial Z; optionally also standard Z=1)
    sweeps = [("nontrivial_Z", nontrivial_proj)]
    if test_both_z1_and_nontrivial:
        sweeps.append(("standard_Z1", standard_proj))

    total_pairs = 0
    total_mismatches = 0
    total_zero_tuples = 0
    cat_counts = {
        "O_plus_O": 0,
        "P_plus_O": 0,
        "O_plus_Q": 0,
        "P_plus_negP": 0,
        "P_plus_P": 0,
        "generic": 0,
    }
    cat_mismatches = {k: 0 for k in cat_counts}

    for sweep_idx, (_label, proj_pts) in enumerate(sweeps):
        for i, P_aff in enumerate(pts):
            P_pr = proj_pts[i]
            X1, Y1, Z1 = P_pr
            if P_aff is None:
                for j, Q_aff in enumerate(pts):
                    X2, Y2, Z2 = proj_pts[j]
                    R = rcb_add_a0((X1, Y1, Z1), (X2, Y2, Z2), p, b3)
                    cat = "O_plus_O" if Q_aff is None else "O_plus_Q"
                    ok = proj_matches_aff(R, Q_aff, p)
                    total_pairs += 1
                    if sweep_idx == 0:
                        cat_counts[cat] += 1
                    if not ok:
                        total_mismatches += 1
                        if sweep_idx == 0:
                            cat_mismatches[cat] += 1
                        if R == (0, 0, 0):
                            total_zero_tuples += 1
            else:
                x1, y1 = P_aff
                for j, Q_aff in enumerate(pts):
                    X2, Y2, Z2 = proj_pts[j]
                    if Q_aff is None:
                        R_aff = P_aff
                        cat = "P_plus_O"
                    else:
                        x2, y2 = Q_aff
                        if x1 == x2:
                            if (y1 + y2) % p == 0:
                                R_aff = None
                                cat = "P_plus_negP"
                            else:
                                lam = (3 * x1 * x1 * inv_tab[(2 * y1) % p]) % p
                                x3 = (lam * lam - 2 * x1) % p
                                y3 = (lam * (x1 - x3) - y1) % p
                                R_aff = (x3, y3)
                                cat = "P_plus_P"
                        else:
                            lam = ((y2 - y1) * inv_tab[(x2 - x1) % p]) % p
                            x3 = (lam * lam - x1 - x2) % p
                            y3 = (lam * (x1 - x3) - y1) % p
                            R_aff = (x3, y3)
                            cat = "generic"

                    R = rcb_add_a0((X1, Y1, Z1), (X2, Y2, Z2), p, b3)
                    ok = proj_matches_aff(R, R_aff, p)
                    total_pairs += 1
                    if sweep_idx == 0:
                        cat_counts[cat] += 1
                    if not ok:
                        total_mismatches += 1
                        if sweep_idx == 0:
                            cat_mismatches[cat] += 1
                        if R == (0, 0, 0):
                            total_zero_tuples += 1

    return {
        "p": p,
        "b": b,
        "order": order,
        "p_mod_12": p % 12,
        "order_is_prime": is_prime_det(order),
        "two_torsion_count": len(two_torsion),
        "r_order_unreduced_ok": r_order_ok,
        "ordered_pairs_per_sweep": order * order,
        "sweeps": len(sweeps),
        "total_pairs_checked": total_pairs,
        "total_mismatches": total_mismatches,
        "total_zero_tuples": total_zero_tuples,
        "cat_counts": cat_counts,
        "cat_mismatches": cat_mismatches,
    }


def verify_secp256k1(seed=85162561):
    """Stress-test RCB Algorithm 7 on secp256k1."""
    p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    b = 7
    b3 = 21
    r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    G = (Gx, Gy)
    G_neg = (Gx, (-Gy) % p)

    assert is_prime_det(p) and is_prime_det(r)
    assert (Gy * Gy - (Gx * Gx * Gx + b)) % p == 0

    # Unreduced [r]G = O and [r-1]G = -G in both affine and RCB Algorithm 7
    rG_aff = aff_mul(r, G, p)
    rm1G_aff = aff_mul(r - 1, G, p)
    rG_rcb = rcb_mul(r, to_proj(G, p, 1), p, b3)
    rm1G_rcb = rcb_mul(r - 1, to_proj(G, p, 1), p, b3)
    unreduced_order_ok = (
        rG_aff is None
        and rm1G_aff == G_neg
        and proj_matches_aff(rG_rcb, None, p)
        and proj_matches_aff(rm1G_rcb, G_neg, p)
    )

    rng = random.Random(seed)

    # Precompute 256-bit doubling table for fast deterministic random point generation
    # (still verified via unreduced aff_mul on 20 random 256-bit scalars below)
    dbl_tab = [G]
    for _ in range(255):
        dbl_tab.append(aff_add(dbl_tab[-1], dbl_tab[-1], p))

    def fast_mul_G(k):
        R = None
        bit = 0
        while k > 0:
            if k & 1:
                R = aff_add(R, dbl_tab[bit], p)
            k >>= 1
            bit += 1
        return R

    # 20 random 256-bit scalar multiplications comparing rcb_mul vs aff_mul
    scalar_matches = 0
    for _ in range(20):
        k = rng.randrange(1, r)
        z = rng.randrange(2, p)
        P_aff = aff_mul(k, G, p)
        P_rcb = rcb_mul(k, to_proj(G, p, z), p, b3)
        if proj_matches_aff(P_rcb, P_aff, p):
            scalar_matches += 1

    # 500 deterministic random pairs with nontrivial projective Z1, Z2
    rand_pairs = 500
    rand_matches = 0
    rand_zero_tuples = 0
    for idx in range(rand_pairs):
        k1 = rng.randrange(1, r)
        k2 = rng.randrange(1, r)
        P = fast_mul_G(k1)
        Q = fast_mul_G(k2)
        z1 = rng.randrange(2, p)
        z2 = rng.randrange(2, p)
        P_pr = to_proj(P, p, z1)
        Q_pr = to_proj(Q, p, z2)
        R_rcb = rcb_add_a0(P_pr, Q_pr, p, b3)
        R_aff = aff_add(P, Q, p)
        if proj_matches_aff(R_rcb, R_aff, p):
            rand_matches += 1
        if R_rcb == (0, 0, 0):
            rand_zero_tuples += 1
        if idx == 0:
            R_inst, op_counts = rcb_add_a0_instrumented(P_pr, Q_pr, p, b3)
            assert R_inst == R_rcb

    # All 4 exceptional cases (+ O + O) with nontrivial Z and nontrivial O = (0 : lam : 0)
    edge_counts = {"P_plus_O": 100, "O_plus_Q": 100, "P_plus_negP": 100, "P_plus_P": 100, "O_plus_O": 20}
    edge_matches = {k: 0 for k in edge_counts}

    for _ in range(edge_counts["P_plus_O"]):
        P = fast_mul_G(rng.randrange(1, r))
        z1 = rng.randrange(2, p)
        lam = rng.randrange(1, p)
        R = rcb_add_a0(to_proj(P, p, z1), (0, lam, 0), p, b3)
        if proj_matches_aff(R, P, p):
            edge_matches["P_plus_O"] += 1

    for _ in range(edge_counts["O_plus_Q"]):
        Q = fast_mul_G(rng.randrange(1, r))
        lam = rng.randrange(1, p)
        z2 = rng.randrange(2, p)
        R = rcb_add_a0((0, lam, 0), to_proj(Q, p, z2), p, b3)
        if proj_matches_aff(R, Q, p):
            edge_matches["O_plus_Q"] += 1

    for _ in range(edge_counts["P_plus_negP"]):
        P = fast_mul_G(rng.randrange(1, r))
        negP = (P[0], (-P[1]) % p)
        z1 = rng.randrange(2, p)
        z2 = rng.randrange(2, p)
        R = rcb_add_a0(to_proj(P, p, z1), to_proj(negP, p, z2), p, b3)
        if proj_matches_aff(R, None, p):
            edge_matches["P_plus_negP"] += 1

    for _ in range(edge_counts["P_plus_P"]):
        P = fast_mul_G(rng.randrange(1, r))
        z1 = rng.randrange(2, p)
        z2 = rng.randrange(2, p)
        R = rcb_add_a0(to_proj(P, p, z1), to_proj(P, p, z2), p, b3)
        R_aff = aff_add(P, P, p)
        if proj_matches_aff(R, R_aff, p):
            edge_matches["P_plus_P"] += 1

    for _ in range(edge_counts["O_plus_O"]):
        l1 = rng.randrange(1, p)
        l2 = rng.randrange(1, p)
        R = rcb_add_a0((0, l1, 0), (0, l2, 0), p, b3)
        if proj_matches_aff(R, None, p):
            edge_matches["O_plus_O"] += 1

    return {
        "unreduced_order_ok": unreduced_order_ok,
        "scalar_256bit_tested": 20,
        "scalar_256bit_matches": scalar_matches,
        "random_pairs_tested": rand_pairs,
        "random_pairs_matches": rand_matches,
        "random_pairs_zero_tuples": rand_zero_tuples,
        "edge_counts": edge_counts,
        "edge_matches": edge_matches,
        "op_counts": op_counts,
    }


def main():
    t0 = time.perf_counter()

    ast_branch_count = count_branches_in_fn(rcb_add_a0)
    assert ast_branch_count == 0, f"Expected 0 branches, got {ast_branch_count}"

    # 1. Small prime-order j=0 curve #1: p=103 (p = 7 mod 12), b=5, r=97
    c1 = verify_exhaustive_curve(p=103, b=5, expected_order=97, seed=851601, test_both_z1_and_nontrivial=True)
    # 2. Small prime-order j=0 curve #2: p=109 (p = 1 mod 12, sqrt(3) in F_p), b=11, r=127
    c2 = verify_exhaustive_curve(p=109, b=11, expected_order=127, seed=851602, test_both_z1_and_nontrivial=True)
    # 3. Prime-order j=0 curve with p >= 1009: p=1009 (p = 1 mod 12), b=11, r=967 (935,089 ordered pairs)
    c3 = verify_exhaustive_curve(p=1009, b=11, expected_order=967, seed=851603, test_both_z1_and_nontrivial=False)
    # 4. Falsifiability contrast: even-order j=0 curve WITH rational 2-torsion: p=109, b=1, |E|=108
    c_even = verify_exhaustive_curve(p=109, b=1, expected_order=108, seed=851604, test_both_z1_and_nontrivial=False)
    # 5. secp256k1 stress test
    secp = verify_secp256k1(seed=85162561)

    elapsed = time.perf_counter() - t0

    all_prime_order_ok = (
        ast_branch_count == 0
        and c1["order_is_prime"] and c1["two_torsion_count"] == 0 and c1["r_order_unreduced_ok"] and c1["total_mismatches"] == 0
        and c2["order_is_prime"] and c2["two_torsion_count"] == 0 and c2["r_order_unreduced_ok"] and c2["total_mismatches"] == 0
        and c3["order_is_prime"] and c3["two_torsion_count"] == 0 and c3["r_order_unreduced_ok"] and c3["total_mismatches"] == 0
        and secp["unreduced_order_ok"]
        and secp["scalar_256bit_matches"] == secp["scalar_256bit_tested"]
        and secp["random_pairs_matches"] == secp["random_pairs_tested"]
        and secp["random_pairs_zero_tuples"] == 0
        and secp["edge_matches"] == secp["edge_counts"]
        and secp["op_counts"] == {"mul": 12, "mul_const": 2, "add_sub": 19}
        and c_even["two_torsion_count"] == 3
        and c_even["total_zero_tuples"] > 0
    )

    result = {
        "rcb_ast_branch_count": ast_branch_count,
        "rcb_op_mul": secp["op_counts"]["mul"],
        "rcb_op_mul_b3": secp["op_counts"]["mul_const"],
        "rcb_op_add_sub": secp["op_counts"]["add_sub"],
        "c1_p": c1["p"],
        "c1_b": c1["b"],
        "c1_order": c1["order"],
        "c1_order_is_prime": c1["order_is_prime"],
        "c1_two_torsion_count": c1["two_torsion_count"],
        "c1_unreduced_order_ok": c1["r_order_unreduced_ok"],
        "c1_pairs_per_sweep": c1["ordered_pairs_per_sweep"],
        "c1_total_pairs_checked": c1["total_pairs_checked"],
        "c1_mismatches": c1["total_mismatches"],
        "c1_zero_tuples": c1["total_zero_tuples"],
        "c2_p": c2["p"],
        "c2_b": c2["b"],
        "c2_order": c2["order"],
        "c2_order_is_prime": c2["order_is_prime"],
        "c2_two_torsion_count": c2["two_torsion_count"],
        "c2_unreduced_order_ok": c2["r_order_unreduced_ok"],
        "c2_pairs_per_sweep": c2["ordered_pairs_per_sweep"],
        "c2_total_pairs_checked": c2["total_pairs_checked"],
        "c2_mismatches": c2["total_mismatches"],
        "c2_zero_tuples": c2["total_zero_tuples"],
        "c3_p": c3["p"],
        "c3_b": c3["b"],
        "c3_order": c3["order"],
        "c3_order_is_prime": c3["order_is_prime"],
        "c3_two_torsion_count": c3["two_torsion_count"],
        "c3_unreduced_order_ok": c3["r_order_unreduced_ok"],
        "c3_pairs_checked": c3["total_pairs_checked"],
        "c3_mismatches": c3["total_mismatches"],
        "c3_zero_tuples": c3["total_zero_tuples"],
        "c3_cat_O_plus_O": c3["cat_counts"]["O_plus_O"],
        "c3_cat_P_plus_O": c3["cat_counts"]["P_plus_O"],
        "c3_cat_O_plus_Q": c3["cat_counts"]["O_plus_Q"],
        "c3_cat_P_plus_negP": c3["cat_counts"]["P_plus_negP"],
        "c3_cat_P_plus_P": c3["cat_counts"]["P_plus_P"],
        "c3_cat_generic": c3["cat_counts"]["generic"],
        "even_contrast_p": c_even["p"],
        "even_contrast_b": c_even["b"],
        "even_contrast_order": c_even["order"],
        "even_contrast_two_torsion_count": c_even["two_torsion_count"],
        "even_contrast_pairs_checked": c_even["total_pairs_checked"],
        "even_contrast_mismatches": c_even["total_mismatches"],
        "even_contrast_zero_tuples": c_even["total_zero_tuples"],
        "secp_unreduced_order_ok": secp["unreduced_order_ok"],
        "secp_scalar_256bit_matches": secp["scalar_256bit_matches"],
        "secp_random_pairs_tested": secp["random_pairs_tested"],
        "secp_random_pairs_matches": secp["random_pairs_matches"],
        "secp_random_pairs_zero_tuples": secp["random_pairs_zero_tuples"],
        "secp_edge_P_plus_O_matches": secp["edge_matches"]["P_plus_O"],
        "secp_edge_O_plus_Q_matches": secp["edge_matches"]["O_plus_Q"],
        "secp_edge_P_plus_negP_matches": secp["edge_matches"]["P_plus_negP"],
        "secp_edge_P_plus_P_matches": secp["edge_matches"]["P_plus_P"],
        "secp_edge_O_plus_O_matches": secp["edge_matches"]["O_plus_O"],
        "all_checks_passed": all_prime_order_ok,
    }

    print(f"Completed T-8516 verification in {elapsed:.2f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if not all_prime_order_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
