#!/usr/bin/env python3
r"""
T-0024 Reproducible Experiment:
Multi-Isogeny Factor-Base Yield for Semaev S_3 across Explicit F_p-Rational
Velu 2- and 3-Isogenies vs. Single-Curve Index Calculus at Equal Work.

Pure Python 3 standard library only, deterministic for fixed --seed.

Covers three algebraic regimes over prime-order subgroup <P> of order r:
  - Regime A (Prime-order 3-volcano crater curves, h=1, #E=r prime, p=1, t=1 mod 3):
      psi_3(x) splits completely over F_p into 4 roots, yielding 3-4 distinct
      F_p-rational Velu 3-isogenies (quadratic-twist kernels, y_0 in F_{p^2}\F_p)
      preserving prime order r with zero cofactor!
  - Regime B (Cofactor-3 Elkies curves, h=3, #E=3r, p=2, t=0 mod 3):
      2 distinct F_p-rational Velu 3-isogenies (rational-y 3-torsion kernels)
      transferring <P> isomorphically to E_1, E_2.
  - Regime C (Cofactor-4 full 2-torsion curves, h=4, #E=4r):
      3 distinct F_p-rational Velu 2-isogenies from E[2](F_p) transferring <P>
      isomorphically to E_1, E_2, E_3.

Measures:
  Part 0: Exact algebraic verification of every Velu isogeny (homomorphism, dual
          phi_hat(phi(P)) = [l]P, subgroup order r preservation, j-invariant change)
          and exact Semaev S_3(x_1, x_2, x_R) = 0 (mod p) checks.
  Part 1: Equal-work split factor-base yield (fixed K_tot = 120 across m in {1,2,3,4}
          curves): single-curve vs m-curve disjoint split (verifying exact 1/m
          quadratic split penalty) vs unified dual-pulled-back base F_union on E_0
          (verifying parity ~1.00x, overlap rate, and loss of small-x boundedness).
  Part 2: Fixed per-curve small-x size K = 60 across m = 3 curves vs single curve
          at K=60, K=round(sqrt(3)*60) (equal yield, sqrt(3)x less work), and K=180
          (equal work, 3x higher yield), plus exact cross-curve Pearson correlation
          Corr(A_i, A_j) testing statistical independence of splitting across isogenies.
  Part 3: End-to-end 0LP S_3 ECDLP solve benchmark (verified [k]P = Q) comparing
          single-curve (K=36), 3-curve disjoint race (3x12), 3-curve unified dual
          pullback (<=36), and negation-map vOW Pollard rho on identical targets.

Final stdout line is a single-line compact JSON object matching reproduce.expected.
"""

import argparse
import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Exact Modular, Polynomial & Elliptic-Curve Arithmetic over F_p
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
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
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
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) >> 1, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(n, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) >> 1, p)
    while t != 1:
        i, t2 = 1, (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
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
    if k < 0:
        k = -k
        P = None if P is None else (P[0], (-P[1]) % p)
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
    return (y * y - (x * x * x + a * x + b)) % p == 0


def j_invariant(a: int, b: int, p: int) -> int:
    num = (1728 * 4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    return (num * pow(den, -1, p)) % p


def semaev_S3(x1: int, x2: int, x3: int, a: int, b: int, p: int) -> int:
    e1 = (x1 + x2) % p
    e2 = (x1 * x2) % p
    dx2 = (x1 - x2) * (x1 - x2) % p
    term2 = (dx2 * x3 * x3) % p
    term1 = (-2 * ((e1 * (e2 + a) + 2 * b) % p) * x3) % p
    term0 = ((e2 - a) * (e2 - a) - 4 * b * e1) % p
    return (term2 + term1 + term0) % p


# Polynomial root-finding over F_p (Cantor-Zassenhaus)
def poly_trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_mod(f, g, p: int):
    f = f[:]
    poly_trim(f)
    dg = len(g) - 1
    inv_lc = pow(g[-1], -1, p)
    while len(f) - 1 >= dg:
        shift = len(f) - 1 - dg
        c = (f[-1] * inv_lc) % p
        for i in range(dg + 1):
            f[shift + i] = (f[shift + i] - c * g[i]) % p
        poly_trim(f)
    return f


def poly_mul_mod(a, b, mod, p: int):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            res[i + j] = (res[i + j] + ca * cb) % p
    return poly_mod(res, mod, p)


def poly_pow_mod(base, exp: int, mod, p: int):
    res = [1]
    b = poly_mod(base, mod, p)
    while exp > 0:
        if exp & 1:
            res = poly_mul_mod(res, b, mod, p)
        b = poly_mul_mod(b, b, mod, p)
        exp >>= 1
    return res


def poly_gcd(a, b, p: int):
    a, b = poly_trim(a[:]), poly_trim(b[:])
    while b:
        a, b = b, poly_mod(a, b, p)
    if a:
        inv_lc = pow(a[-1], -1, p)
        a = [(c * inv_lc) % p for c in a]
    return a


def poly_roots_fp(f, p: int, rng: random.Random):
    f = poly_trim([c % p for c in f])
    if len(f) <= 1:
        return []
    xp = poly_pow_mod([0, 1], p, f, p)
    while len(xp) < 2:
        xp.append(0)
    xp[1] = (xp[1] - 1) % p
    g = poly_gcd(f, poly_trim(xp), p)
    roots = []

    def split(h):
        d = len(h) - 1
        if d <= 0:
            return
        if d == 1:
            roots.append((-h[0] * pow(h[1], -1, p)) % p)
            return
        while True:
            c = rng.randrange(p)
            t = poly_pow_mod([c, 1], (p - 1) >> 1, h, p)
            if t:
                t[0] = (t[0] - 1) % p
            else:
                t = [p - 1]
            g1 = poly_gcd(h, poly_trim(t), p)
            if 0 < len(g1) - 1 < d:
                q = [0] * (d - (len(g1) - 1) + 1)
                rem = h[:]
                inv_lc = pow(g1[-1], -1, p)
                while len(rem) >= len(g1):
                    sh = len(rem) - len(g1)
                    co = (rem[-1] * inv_lc) % p
                    q[sh] = co
                    for i in range(len(g1)):
                        rem[sh + i] = (rem[sh + i] - co * g1[i]) % p
                    poly_trim(rem)
                split(g1)
                split(poly_trim(q))
                return

    split(g)
    return sorted(set(roots))


# ---------------------------------------------------------------------------
# Explicit F_p-Rational Velu 2- and 3-Isogenies & Exact Duals
# ---------------------------------------------------------------------------

def velu_2_isogeny(a: int, b: int, p: int, x0: int):
    v = (3 * x0 * x0 + a) % p
    w = (x0 * v) % p
    a2 = (a - 5 * v) % p
    b2 = (b - 7 * w) % p
    x0_d = (-2 * x0) % p
    vd = (3 * x0_d * x0_d + a2) % p
    inv4 = pow(4, -1, p)
    inv8 = pow(8, -1, p)

    def phi(P):
        if P is None:
            return None
        x, y = P
        if x == x0:
            return None
        inv = pow((x - x0) % p, -1, p)
        inv2 = (inv * inv) % p
        return ((x + v * inv) % p, (y * (1 - v * inv2)) % p)

    def phi_hat(Q):
        if Q is None:
            return None
        x, y = Q
        if x == x0_d:
            return None
        inv = pow((x - x0_d) % p, -1, p)
        inv2 = (inv * inv) % p
        return (((x + vd * inv) * inv4) % p, (y * (1 - vd * inv2) * inv8) % p)

    return {"deg": 2, "x0": x0, "a": a2, "b": b2, "phi": phi, "phi_hat": phi_hat}


def velu_3_isogeny(a: int, b: int, p: int, x0: int):
    gx = (3 * x0 * x0 + a) % p
    v = (2 * gx) % p
    u = (4 * (x0 * x0 * x0 + a * x0 + b)) % p
    w = (u + x0 * v) % p
    a2 = (a - 5 * v) % p
    b2 = (b - 7 * w) % p
    x0_d = (-3 * x0) % p
    gxd = (3 * x0_d * x0_d + a2) % p
    vd = (2 * gxd) % p
    ud = (4 * (x0_d * x0_d * x0_d + a2 * x0_d + b2)) % p
    inv9 = pow(9, -1, p)
    inv27 = pow(27, -1, p)

    def phi(P):
        if P is None:
            return None
        x, y = P
        if x == x0:
            return None
        inv = pow((x - x0) % p, -1, p)
        inv2 = (inv * inv) % p
        inv3 = (inv2 * inv) % p
        return ((x + v * inv + u * inv2) % p, (y * (1 - v * inv2 - 2 * u * inv3)) % p)

    def phi_hat(Q):
        if Q is None:
            return None
        x, y = Q
        if x == x0_d:
            return None
        inv = pow((x - x0_d) % p, -1, p)
        inv2 = (inv * inv) % p
        inv3 = (inv2 * inv) % p
        return (((x + vd * inv + ud * inv2) * inv9) % p,
                (y * (1 - vd * inv2 - 2 * ud * inv3) * inv27) % p)

    return {"deg": 3, "x0": x0, "a": a2, "b": b2, "phi": phi, "phi_hat": phi_hat}


# ---------------------------------------------------------------------------
# Curve Generators for All 3 Regimes (Exact Order via BSGS)
# ---------------------------------------------------------------------------

def hasse_bsgs_order(P, a: int, p: int, h_target: int):
    """Verify if #E(F_p) = h_target * r with prime r > 1000 and P has order dividing N."""
    s = math.isqrt(p) + 1
    M = math.isqrt(2 * s) + 2
    baby = {}
    cur = None
    for j in range(M):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)
    C = ec_mul(p + 1, P, a, p)
    step = ec_mul(M, P, a, p)
    neg_step = None if step is None else (step[0], (-step[1]) % p)
    max_k = (2 * s) // M + 2
    gp, gn = C, C
    found = set()
    for k in range(max_k + 1):
        if gp in baby:
            n1 = (p + 1) + k * M - baby[gp]
            if n1 > 0 and abs(n1 - (p + 1)) <= 2 * s:
                found.add(n1)
        if k > 0 and gn in baby:
            n2 = (p + 1) - k * M - baby[gn]
            if n2 > 0 and abs(n2 - (p + 1)) <= 2 * s:
                found.add(n2)
        gp = ec_add(gp, step, a, p)
        gn = ec_add(gn, neg_step, a, p)
    cands = [n for n in found if n != p and n % h_target == 0 and is_prime(n // h_target)]
    if len(cands) != 1:
        return None
    N = cands[0]
    r = N // h_target
    if r < 1000 or ec_mul(N, P, a, p) is not None:
        return None
    # Confirm subgroup point P0 = [h_target]P has exact order r
    P0 = ec_mul(h_target, P, a, p)
    if P0 is None or ec_mul(r, P0, a, p) is not None:
        return None
    return N, r, P0


def find_prime_order_3volcano_curve(bits: int, rng: random.Random):
    """Find prime-order E/F_p (h=1, #E=r prime) with >=3 distinct F_p-rational 3-isogenies."""
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    while True:
        p = rng.randrange(lo | 1, hi, 2)
        if p % 3 != 1 or not is_prime(p):
            continue
        for _ in range(40):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            psi3 = [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3]
            roots = poly_roots_fp(psi3, p, rng)
            if len(roots) < 3:
                continue
            P = None
            for x in range(1, 30):
                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            res = hasse_bsgs_order(P, a, p, 1)
            if res is None:
                continue
            N, r, P0 = res
            j0 = j_invariant(a, b, p)
            isos = []
            seen_j = {j0}
            for x0 in roots:
                iso = velu_3_isogeny(a, b, p, x0)
                ji = j_invariant(iso["a"], iso["b"], p)
                if ji not in seen_j:
                    seen_j.add(ji)
                    isos.append(iso)
            if len(isos) >= 3:
                return {
                    "regime": "prime_3volcano", "h": 1, "deg": 3,
                    "p": p, "a": a, "b": b, "N": N, "r": r, "P": P0,
                    "j0": j0, "isos": isos[:3],
                }


def find_cofactor3_elkies_curve(bits: int, rng: random.Random):
    """Find cofactor-3 curve (#E=3r, prime r) with 2 distinct F_p-rational 3-isogenies."""
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    while True:
        p = rng.randrange(lo | 1, hi, 2)
        if p % 3 != 2 or not is_prime(p):
            continue
        for _ in range(40):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            psi3 = [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3]
            roots = poly_roots_fp(psi3, p, rng)
            if len(roots) < 2:
                continue
            P = None
            for x in range(1, 30):
                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            res = hasse_bsgs_order(P, a, p, 3)
            if res is None:
                continue
            N, r, P0 = res
            j0 = j_invariant(a, b, p)
            isos = []
            seen_j = {j0}
            for x0 in roots:
                iso = velu_3_isogeny(a, b, p, x0)
                ji = j_invariant(iso["a"], iso["b"], p)
                if ji not in seen_j:
                    seen_j.add(ji)
                    isos.append(iso)
            if len(isos) >= 2:
                return {
                    "regime": "cofactor3_elkies", "h": 3, "deg": 3,
                    "p": p, "a": a, "b": b, "N": N, "r": r, "P": P0,
                    "j0": j0, "isos": isos[:2],
                }


def find_cofactor4_2iso_curve(bits: int, rng: random.Random):
    """Find cofactor-4 curve (#E=4r, prime r) with 3 distinct F_p-rational 2-isogenies."""
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    while True:
        p = rng.randrange(lo | 1, hi, 2)
        if not is_prime(p):
            continue
        for _ in range(40):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            roots2 = poly_roots_fp([b, a, 0, 1], p, rng)
            if len(roots2) < 3:
                continue
            P = None
            for x in range(1, 30):
                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            res = hasse_bsgs_order(P, a, p, 4)
            if res is None:
                continue
            N, r, P0 = res
            j0 = j_invariant(a, b, p)
            isos = []
            seen_j = {j0}
            for x0 in roots2:
                iso = velu_2_isogeny(a, b, p, x0)
                ji = j_invariant(iso["a"], iso["b"], p)
                if ji not in seen_j:
                    seen_j.add(ji)
                    isos.append(iso)
            if len(isos) >= 3:
                return {
                    "regime": "cofactor4_2iso", "h": 4, "deg": 2,
                    "p": p, "a": a, "b": b, "N": N, "r": r, "P": P0,
                    "j0": j0, "isos": isos[:3],
                }


# ---------------------------------------------------------------------------
# Factor-Base Construction, S_3 Relation Counting & Signed Union-Find Solver
# ---------------------------------------------------------------------------

def build_subgroup_small_x_fb(a: int, b: int, p: int, r: int, h: int, K: int):
    """
    Build K canonical points (x, min(y, p-y)) with smallest x in the prime-order-r
    subgroup of E(F_p) (checked via [r]P == O when h > 1).
    """
    half_p = (p - 1) >> 1
    pts = []
    x_to_idx = {}
    x = 0
    while len(pts) < K and x < p:
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            yc = y if y <= half_p else p - y
            pt = (x, yc)
            if h == 1 or ec_mul(r, pt, a, p) is None:
                x_to_idx[x] = len(pts)
                pts.append(pt)
        x += 1
    return pts, x_to_idx, x


def count_s3_relations_for_target(R, a: int, b: int, p: int, F_pts, F_neg, x_to_idx, verify_s3: bool = False):
    """
    Count exact distinct S_3 relations R = s_i*P_i + s_j*P_j (i <= j) in F_pts.
    Returns (num_rels, ec_ops, s3_checked, s3_passed).
    """
    K = len(F_pts)
    rels = 0
    ec_ops = 0
    s3_chk = 0
    s3_ok = 0
    for i in range(K):
        for neg_sP in (F_neg[i], F_pts[i]):
            Y = ec_add(R, neg_sP, a, p)
            ec_ops += 1
            if Y is None:
                continue
            j = x_to_idx.get(Y[0])
            if j is not None and i <= j:
                rels += 1
                if verify_s3 and s3_chk < 2:
                    s3_chk += 1
                    if semaev_S3(F_pts[i][0], Y[0], R[0], a, b, p) == 0:
                        s3_ok += 1
    return rels, ec_ops, s3_chk, s3_ok


def pearson_corr(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


class SignedUnionFindSolver:
    def __init__(self, K: int, r: int):
        self.r = r
        self.inv2 = (r + 1) // 2
        self.parent = list(range(K))
        self.sig = [1] * K
        self.A = [0] * K
        self.B = [0] * K
        self.pinned = [None] * K

    def find(self, u: int):
        r = self.r
        path = []
        cur = u
        while self.parent[cur] != cur:
            path.append(cur)
            cur = self.parent[cur]
        root = cur
        s_acc, a_acc, b_acc = 1, 0, 0
        for node in reversed(path):
            sn = self.sig[node]
            a_new = (sn * a_acc + self.A[node]) % r
            b_new = (sn * b_acc + self.B[node]) % r
            s_new = sn * s_acc
            self.parent[node] = root
            self.sig[node] = s_new
            self.A[node] = a_new
            self.B[node] = b_new
            s_acc, a_acc, b_acc = s_new, a_new, b_new
        return root, s_acc, a_acc, b_acc

    def add_relation(self, u: int, s_u: int, v: int, s_v: int, alpha: int, beta: int):
        r = self.r
        ru, su, au, bu = self.find(u)
        rv, sv, av, bv = self.find(v)
        cu = s_u * su
        cv = s_v * sv
        rhs_a = (alpha - s_u * au - s_v * av) % r
        rhs_b = (beta - s_u * bu - s_v * bv) % r
        if ru == rv:
            coeff = cu + cv
            if coeff == 0:
                if rhs_b != 0:
                    return ((-rhs_a) * pow(rhs_b, -1, r)) % r
                return None
            scale = self.inv2 if coeff == 2 else (-self.inv2) % r
            aR = (rhs_a * scale) % r
            bR = (rhs_b * scale) % r
            if self.pinned[ru] is None:
                self.pinned[ru] = (aR, bR)
                return None
            a0, b0 = self.pinned[ru]
            da = (aR - a0) % r
            db = (b0 - bR) % r
            if db != 0:
                return (da * pow(db, -1, r)) % r
            return None
        s_link = -cu * cv
        a_link = (cv * rhs_a) % r
        b_link = (cv * rhs_b) % r
        if self.pinned[ru] is not None and self.pinned[rv] is not None:
            a_ru, b_ru = self.pinned[ru]
            a_rv, b_rv = self.pinned[rv]
            da = (a_rv - s_link * a_ru - a_link) % r
            db = (s_link * b_ru + b_link - b_rv) % r
            if db != 0:
                return (da * pow(db, -1, r)) % r
        self.parent[rv] = ru
        self.sig[rv] = s_link
        self.A[rv] = a_link
        self.B[rv] = b_link
        if self.pinned[ru] is None and self.pinned[rv] is not None:
            a_rv, b_rv = self.pinned[rv]
            self.pinned[ru] = ((s_link * (a_rv - a_link)) % r, (s_link * (b_rv - b_link)) % r)
        return None


def make_step_table(P, Q, a: int, p: int, r: int, rng: random.Random):
    A_al = [rng.randrange(1, r) for _ in range(16)]
    A_be = [rng.randrange(1, r) for _ in range(16)]
    A_pt = [ec_add(ec_mul(A_al[m], P, a, p), ec_mul(A_be[m], Q, a, p), a, p) for m in range(16)]
    B_al = [rng.randrange(1, r) for _ in range(16)]
    B_be = [rng.randrange(1, r) for _ in range(16)]
    B_pt = [ec_add(ec_mul(B_al[m], P, a, p), ec_mul(B_be[m], Q, a, p), a, p) for m in range(16)]
    sal, sbe, spt = [], [], []
    for i in range(16):
        for j in range(16):
            pt = ec_add(A_pt[i], B_pt[j], a, p)
            if pt is not None:
                sal.append((A_al[i] + B_al[j]) % r)
                sbe.append((A_be[i] + B_be[j]) % r)
                spt.append(pt)
    return sal, sbe, spt


def solve_0lp_single_fb(P, Q, a: int, p: int, r: int, F_pts, x_to_idx, rng: random.Random):
    """Solve Q = [k]P via 0LP S_3 full relations on factor base F_pts."""
    half_p = (p - 1) >> 1
    K = len(F_pts)
    F_neg = [(pt[0], p - pt[1]) for pt in F_pts]
    sal, sbe, spt = make_step_table(P, Q, a, p, r, rng)
    n_steps = len(spt)
    al = rng.randrange(1, r)
    be = rng.randrange(1, r)
    R = ec_add(ec_mul(al, P, a, p), ec_mul(be, Q, a, p), a, p)
    solver = SignedUnionFindSolver(K, r)
    seen = set()
    ec_ops = 0
    rels = 0
    while True:
        m = rng.randrange(n_steps)
        R = ec_add(R, spt[m], a, p)
        al = (al + sal[m]) % r
        be = (be + sbe[m]) % r
        ec_ops += 1
        if R is None:
            continue
        for i in range(K):
            for s_i, neg_sP in ((1, F_neg[i]), (-1, F_pts[i])):
                Y = ec_add(R, neg_sP, a, p)
                ec_ops += 1
                if Y is None:
                    continue
                j = x_to_idx.get(Y[0])
                if j is not None and i <= j:
                    s_Y = 1 if Y[1] <= half_p else -1
                    key = (i, j, s_i * s_Y, al if s_i == 1 else (-al) % r, be if s_i == 1 else (-be) % r)
                    if key in seen:
                        continue
                    seen.add(key)
                    rels += 1
                    k_cand = solver.add_relation(i, s_i, j, s_Y, al, be)
                    if k_cand is not None and ec_mul(k_cand, P, a, p) == Q:
                        return {"k": k_cand, "ec_ops": ec_ops, "rels": rels}


def solve_0lp_multi_disjoint(curves_data, p: int, r: int, rng: random.Random):
    """
    Run m disjoint 0LP S_3 solvers on E_0, ..., E_{m-1} in lockstep (1 trial per curve
    per round; total ops/round = sum(2*K_j + 1)) until the FIRST curve solves Q_j = [k]P_j.
    """
    half_p = (p - 1) >> 1
    m_curves = len(curves_data)
    states = []
    for cd in curves_data:
        P, Q, a, F_pts, x_to_idx = cd["P"], cd["Q"], cd["a"], cd["F_pts"], cd["x_to_idx"]
        F_neg = [(pt[0], p - pt[1]) for pt in F_pts]
        sal, sbe, spt = make_step_table(P, Q, a, p, r, rng)
        al = rng.randrange(1, r)
        be = rng.randrange(1, r)
        R = ec_add(ec_mul(al, P, a, p), ec_mul(be, Q, a, p), a, p)
        states.append({
            "P": P, "Q": Q, "a": a, "F_pts": F_pts, "F_neg": F_neg, "x_to_idx": x_to_idx,
            "K": len(F_pts), "sal": sal, "sbe": sbe, "spt": spt, "n_steps": len(spt),
            "al": al, "be": be, "R": R, "solver": SignedUnionFindSolver(len(F_pts), r),
            "seen": set(),
        })
    ec_ops = 0
    rels = 0
    while True:
        for st in states:
            idx_step = rng.randrange(st["n_steps"])
            st["R"] = ec_add(st["R"], st["spt"][idx_step], st["a"], p)
            st["al"] = (st["al"] + st["sal"][idx_step]) % r
            st["be"] = (st["be"] + st["sbe"][idx_step]) % r
            ec_ops += 1
            R = st["R"]
            if R is None:
                continue
            F_pts, F_neg, x_to_idx = st["F_pts"], st["F_neg"], st["x_to_idx"]
            al, be, a = st["al"], st["be"], st["a"]
            for i in range(st["K"]):
                for s_i, neg_sP in ((1, F_neg[i]), (-1, F_pts[i])):
                    Y = ec_add(R, neg_sP, a, p)
                    ec_ops += 1
                    if Y is None:
                        continue
                    j = x_to_idx.get(Y[0])
                    if j is not None and i <= j:
                        s_Y = 1 if Y[1] <= half_p else -1
                        key = (i, j, s_i * s_Y, al if s_i == 1 else (-al) % r, be if s_i == 1 else (-be) % r)
                        if key in st["seen"]:
                            continue
                        st["seen"].add(key)
                        rels += 1
                        k_cand = st["solver"].add_relation(i, s_i, j, s_Y, al, be)
                        if k_cand is not None and ec_mul(k_cand, st["P"], a, p) == st["Q"]:
                            return {"k": k_cand, "ec_ops": ec_ops, "rels": rels}


def run_vow_pollard_rho_neg(P, Q, a: int, p: int, r: int, rng: random.Random, L: int = 64):
    half_p = (p - 1) >> 1
    target_D = max(8, math.isqrt(r) // 64)
    D = 8
    while (D << 1) <= target_D:
        D <<= 1
    dp_mask = D - 1
    max_trail = 20 * D
    branch_mask = L - 1
    u_tab = [rng.randrange(1, r) for _ in range(L)]
    v_tab = [rng.randrange(1, r) for _ in range(L)]
    M_tab = [ec_add(ec_mul(u_tab[i], P, a, p), ec_mul(v_tab[i], Q, a, p), a, p) for i in range(L)]

    def bidx(X):
        return ((X[0] * 2654435761) >> 7) & branch_mask

    dp_table = {}
    ec_ops = 0
    while True:
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        X = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        if X is None:
            continue
        if X[1] > half_p:
            X = (X[0], p - X[1])
            u, v = (-u) % r, (-v) % r
        recent = [X[0]]
        steps = 0
        while steps < max_trail:
            idx = bidx(X)
            X1 = ec_add(X, M_tab[idx], a, p)
            ec_ops += 1
            steps += 1
            if X1 is None:
                break
            u1 = (u + u_tab[idx]) % r
            v1 = (v + v_tab[idx]) % r
            negated = False
            if X1[1] > half_p:
                X1 = (X1[0], p - X1[1])
                u1, v1 = (-u1) % r, (-v1) % r
                negated = True
            if negated:
                tries = 0
                while bidx(X1) == idx and tries < 3:
                    tries += 1
                    idx = (idx + 1) & branch_mask
                    X1 = ec_add(X, M_tab[idx], a, p)
                    ec_ops += 1
                    if X1 is None:
                        break
                    u1 = (u + u_tab[idx]) % r
                    v1 = (v + v_tab[idx]) % r
                    negated = False
                    if X1[1] > half_p:
                        X1 = (X1[0], p - X1[1])
                        u1, v1 = (-u1) % r, (-v1) % r
                        negated = True
                    if not negated:
                        break
                if X1 is None:
                    break
            X, u, v = X1, u1, v1
            if X[0] in recent:
                break
            recent.append(X[0])
            if len(recent) > 12:
                recent.pop(0)
            if (X[0] & dp_mask) == 0:
                key = X[0]
                if key in dp_table:
                    u0, v0 = dp_table[key]
                    du = (u - u0) % r
                    dv = (v0 - v) % r
                    if dv != 0:
                        k = (du * pow(dv, -1, r)) % r
                        if ec_mul(k, P, a, p) == Q:
                            return {"k": k, "ec_ops": ec_ops}
                    break
                else:
                    dp_table[key] = (u, v)
                    break


# ---------------------------------------------------------------------------
# Main Benchmark
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20260024)
    args = ap.parse_args()
    t0 = time.time()
    rng = random.Random(args.seed)

    # Generate curve suite across all 3 algebraic regimes (16-bit prime subgroup r)
    prime_curves = [find_prime_order_3volcano_curve(16, rng) for _ in range(3)]
    cof3_curves = [find_cofactor3_elkies_curve(17, rng) for _ in range(2)]
    cof4_curves = [find_cofactor4_2iso_curve(17, rng) for _ in range(2)]
    all_curves = prime_curves + cof3_curves + cof4_curves

    # -----------------------------------------------------------------------
    # Part 0: Exact Algebraic Verification of All Velu 2- and 3-Isogenies
    # -----------------------------------------------------------------------
    iso_total = 0
    hom_checked = 0
    hom_passed = 0
    dual_checked = 0
    dual_passed = 0
    order_preserved = 0
    j_changed = 0

    for cv in all_curves:
        p, a, b, r, P0 = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        for iso in cv["isos"]:
            iso_total += 1
            a2, b2, phi, phi_hat, deg = iso["a"], iso["b"], iso["phi"], iso["phi_hat"], iso["deg"]
            if j_invariant(a2, b2, p) != cv["j0"]:
                j_changed += 1
            P2 = phi(P0)
            if P2 is not None and ec_on_curve(P2, a2, b2, p) and ec_mul(r, P2, a2, p) is None:
                order_preserved += 1
            for _ in range(10):
                u = rng.randrange(2, r - 1)
                v = rng.randrange(2, r - 1)
                A = ec_mul(u, P0, a, p)
                B = ec_mul(v, P0, a, p)
                hom_checked += 1
                if ec_add(phi(A), phi(B), a2, p) == phi(ec_add(A, B, a, p)):
                    hom_passed += 1
                dual_checked += 1
                if phi_hat(phi(A)) == ec_mul(deg, A, a, p):
                    dual_passed += 1

    # -----------------------------------------------------------------------
    # Part 1: Equal-Work Split Factor-Base Yield (Fixed K_tot = 120)
    # -----------------------------------------------------------------------
    K_tot = 120
    N_tgts = 350
    s3_checked = 0
    s3_passed = 0

    regime_split_results = {}
    for regime_name, clist, m_list in (
        ("prime_3volcano_deg3", prime_curves, [1, 2, 3, 4]),
        ("cofactor3_elkies_deg3", cof3_curves, [1, 2, 3]),
        ("cofactor4_velu_deg2", cof4_curves, [1, 2, 3, 4]),
    ):
        acc = {m: {"hits": 0, "rels": 0, "tgts": 0, "ops": 0, "theo_rels": 0.0} for m in m_list}
        union_acc = {"hits": 0, "rels": 0, "tgts": 0, "ops": 0, "unique_frac": [], "mean_x_over_p_pulled": [], "mean_x_over_p_single": []}

        for cv in clist:
            p, a, b, r, h, P0 = cv["p"], cv["a"], cv["b"], cv["r"], cv["h"], cv["P"]
            half_p = (p - 1) >> 1
            # Build curves list [E_0, E_1, ..., E_{m_max-1}]
            m_max = max(m_list)
            chain = [{"a": a, "b": b, "phi": lambda X: X, "phi_hat": lambda X: X, "deg": 1}]
            for iso in cv["isos"][: m_max - 1]:
                chain.append(iso)

            # Prebuild small-x factor bases of size K_tot on each curve (prefix gives K_tot // m)
            fbs = []
            for ch in chain:
                pts, xmap, Bx = build_subgroup_small_x_fb(ch["a"], ch["b"], p, r, h, K_tot)
                fbs.append((pts, [(pt[0], p - pt[1]) for pt in pts], xmap, Bx))

            # Generate random targets R_t in <P0>
            targets = [ec_mul(rng.randrange(2, r - 1), P0, a, p) for _ in range(N_tgts)]

            for m in m_list:
                Kj = K_tot // m
                sub_fbs = []
                for idx_c in range(m):
                    pts_full, neg_full, _, _ = fbs[idx_c]
                    pts_m = pts_full[:Kj]
                    neg_m = neg_full[:Kj]
                    xmap_m = {pt[0]: ii for ii, pt in enumerate(pts_m)}
                    sub_fbs.append((chain[idx_c], pts_m, neg_m, xmap_m))
                for R in targets:
                    tot_r_t = 0
                    for idx_c, (ch, pts_m, neg_m, xmap_m) in enumerate(sub_fbs):
                        R_img = ch["phi"](R)
                        nr, nops, c_s3, p_s3 = count_s3_relations_for_target(
                            R_img, ch["a"], ch["b"], p, pts_m, neg_m, xmap_m,
                            verify_s3=(s3_checked < 600),
                        )
                        s3_checked += c_s3
                        s3_passed += p_s3
                        tot_r_t += nr
                        acc[m]["ops"] += nops
                    acc[m]["tgts"] += 1
                    acc[m]["rels"] += tot_r_t
                    if tot_r_t > 0:
                        acc[m]["hits"] += 1
                    acc[m]["theo_rels"] += m * (2.0 * Kj * Kj) / (r - 1)

            # Unified dual-pulled-back factor base on E_0 for m = m_max (K_j = K_tot // m_max each)
            Kj_u = K_tot // m_max
            union_pts = []
            union_xmap = {}
            pulled_xs = []
            for idx_c in range(m_max):
                pts_m = fbs[idx_c][0][:Kj_u]
                ph_hat = chain[idx_c]["phi_hat"]
                for pt in pts_m:
                    q0 = ph_hat(pt)
                    if q0 is None:
                        continue
                    qc = (q0[0], q0[1] if q0[1] <= half_p else p - q0[1])
                    if idx_c > 0:
                        pulled_xs.append(qc[0] / p)
                    if qc[0] not in union_xmap:
                        union_xmap[qc[0]] = len(union_pts)
                        union_pts.append(qc)
            union_neg = [(pt[0], p - pt[1]) for pt in union_pts]
            union_acc["unique_frac"].append(len(union_pts) / float(K_tot))
            union_acc["mean_x_over_p_pulled"].append(sum(pulled_xs) / len(pulled_xs))
            union_acc["mean_x_over_p_single"].append(sum(pt[0] / p for pt in fbs[0][0]) / K_tot)
            for R in targets:
                nr, nops, _, _ = count_s3_relations_for_target(R, a, b, p, union_pts, union_neg, union_xmap)
                union_acc["tgts"] += 1
                union_acc["rels"] += nr
                union_acc["ops"] += nops
                if nr > 0:
                    union_acc["hits"] += 1

        rows = []
        base_rels_per_tgt = acc[1]["rels"] / acc[1]["tgts"]
        for m in m_list:
            d = acc[m]
            rpt = d["rels"] / d["tgts"]
            trpt = d["theo_rels"] / d["tgts"]
            rows.append({
                "m_curves": m,
                "K_per_curve": K_tot // m,
                "K_tot": K_tot,
                "ec_ops_per_target": round(d["ops"] / d["tgts"], 1),
                "hit_rate": round(d["hits"] / d["tgts"], 4),
                "mean_rels_per_target": round(rpt, 4),
                "theo_rels_per_target": round(trpt, 4),
                "yield_ratio_vs_single": round(rpt / base_rels_per_tgt, 4),
                "theo_ratio_1_over_m": round(1.0 / m, 4),
            })
        u_rpt = union_acc["rels"] / union_acc["tgts"]
        regime_split_results[regime_name] = {
            "curves": len(clist),
            "targets_per_curve": N_tgts,
            "split_rows": rows,
            "unified_dual_pullback": {
                "m_curves_merged": max(m_list),
                "mean_unique_frac": round(sum(union_acc["unique_frac"]) / len(union_acc["unique_frac"]), 4),
                "ec_ops_per_target": round(union_acc["ops"] / union_acc["tgts"], 1),
                "hit_rate": round(union_acc["hits"] / union_acc["tgts"], 4),
                "mean_rels_per_target": round(u_rpt, 4),
                "yield_ratio_vs_single": round(u_rpt / base_rels_per_tgt, 4),
                "mean_x_over_p_single_small_x": round(sum(union_acc["mean_x_over_p_single"]) / len(union_acc["mean_x_over_p_single"]), 5),
                "mean_x_over_p_pulled_back": round(sum(union_acc["mean_x_over_p_pulled"]) / len(union_acc["mean_x_over_p_pulled"]), 4),
            },
        }

    # -----------------------------------------------------------------------
    # Part 2: Fixed Per-Curve K=60 (3 Curves) vs Single-Curve (K=60, 104, 180)
    #         + Cross-Curve Statistical Independence Corr(A_i, A_j)
    # -----------------------------------------------------------------------
    K_fix = 60
    K_eq_yield = int(round(math.sqrt(3.0) * K_fix))  # 104
    K_eq_work = 3 * K_fix  # 180
    N_indep = 600
    cv_indep = prime_curves[0]
    p, a, b, r, h, P0 = cv_indep["p"], cv_indep["a"], cv_indep["b"], cv_indep["r"], cv_indep["h"], cv_indep["P"]
    ch3 = [{"a": a, "b": b, "phi": lambda X: X}] + cv_indep["isos"][:2]
    fbs_60 = []
    for ch in ch3:
        pts, xmap, _ = build_subgroup_small_x_fb(ch["a"], ch["b"], p, r, h, K_fix)
        fbs_60.append((pts, [(pt[0], p - pt[1]) for pt in pts], xmap))
    pts_104, xmap_104, _ = build_subgroup_small_x_fb(a, b, p, r, h, K_eq_yield)
    neg_104 = [(pt[0], p - pt[1]) for pt in pts_104]
    pts_180, xmap_180, _ = build_subgroup_small_x_fb(a, b, p, r, h, K_eq_work)
    neg_180 = [(pt[0], p - pt[1]) for pt in pts_180]

    ind_A = [[], [], []]
    rels_3x60 = 0
    hits_3x60 = 0
    rels_1x60 = 0
    hits_1x60 = 0
    rels_1x104 = 0
    hits_1x104 = 0
    rels_1x180 = 0
    hits_1x180 = 0

    for _ in range(N_indep):
        R = ec_mul(rng.randrange(2, r - 1), P0, a, p)
        tot3 = 0
        for idx_c in range(3):
            R_img = ch3[idx_c]["phi"](R)
            pts_c, neg_c, xmap_c = fbs_60[idx_c]
            nr, _, _, _ = count_s3_relations_for_target(R_img, ch3[idx_c]["a"], ch3[idx_c]["b"], p, pts_c, neg_c, xmap_c)
            ind_A[idx_c].append(1 if nr > 0 else 0)
            tot3 += nr
            if idx_c == 0:
                rels_1x60 += nr
                if nr > 0:
                    hits_1x60 += 1
        rels_3x60 += tot3
        if tot3 > 0:
            hits_3x60 += 1

        nr104, _, _, _ = count_s3_relations_for_target(R, a, b, p, pts_104, neg_104, xmap_104)
        rels_1x104 += nr104
        if nr104 > 0:
            hits_1x104 += 1

        nr180, _, _, _ = count_s3_relations_for_target(R, a, b, p, pts_180, neg_180, xmap_180)
        rels_1x180 += nr180
        if nr180 > 0:
            hits_1x180 += 1

    pair_corrs = {
        "corr_E0_E1": round(pearson_corr(ind_A[0], ind_A[1]), 4),
        "corr_E0_E2": round(pearson_corr(ind_A[0], ind_A[2]), 4),
        "corr_E1_E2": round(pearson_corr(ind_A[1], ind_A[2]), 4),
    }
    max_abs_corr = round(max(abs(v) for v in pair_corrs.values()), 4)

    fixed_k_comparison = {
        "curve_p": p, "curve_r": r, "targets": N_indep,
        "configs": [
            {"mode": "Single curve (K=60)", "ops_per_target": 120, "hit_rate": round(hits_1x60 / N_indep, 4), "mean_rels": round(rels_1x60 / N_indep, 4), "rels_per_100_ops": round(100.0 * rels_1x60 / (N_indep * 120), 4)},
            {"mode": "3 isogenous curves (3 x K=60)", "ops_per_target": 360, "hit_rate": round(hits_3x60 / N_indep, 4), "mean_rels": round(rels_3x60 / N_indep, 4), "rels_per_100_ops": round(100.0 * rels_3x60 / (N_indep * 360), 4)},
            {"mode": "Single curve equal-yield (K=104)", "ops_per_target": 208, "hit_rate": round(hits_1x104 / N_indep, 4), "mean_rels": round(rels_1x104 / N_indep, 4), "rels_per_100_ops": round(100.0 * rels_1x104 / (N_indep * 208), 4)},
            {"mode": "Single curve equal-work (K=180)", "ops_per_target": 360, "hit_rate": round(hits_1x180 / N_indep, 4), "mean_rels": round(rels_1x180 / N_indep, 4), "rels_per_100_ops": round(100.0 * rels_1x180 / (N_indep * 360), 4)},
        ],
        "cross_curve_correlations": pair_corrs,
        "max_abs_correlation": max_abs_corr,
    }

    # -----------------------------------------------------------------------
    # Part 3: End-to-End ECDLP Solve Benchmark (0LP S_3 + Neg-Map Pollard Rho)
    # -----------------------------------------------------------------------
    K_solve = 36
    n_solve_trials = 14
    all_dlogs_verified = True
    total_dlog_solves = 0
    solve_summary = {}

    for label, cv in (
        ("prime_3volcano_deg3", prime_curves[0]),
        ("cofactor4_velu_deg2", cof4_curves[0]),
    ):
        p, a, b, r, h, P0 = cv["p"], cv["a"], cv["b"], cv["r"], cv["h"], cv["P"]
        half_p = (p - 1) >> 1
        ch_s = [{"a": a, "b": b, "phi": lambda X: X, "phi_hat": lambda X: X}] + cv["isos"][:2]
        pts_single, xmap_single, _ = build_subgroup_small_x_fb(a, b, p, r, h, K_solve)
        # 3 disjoint curves of K = 12 each
        disj_fbs = []
        union_pts, union_xmap = [], {}
        for idx_c, ch in enumerate(ch_s):
            pts_c, xmap_c, _ = build_subgroup_small_x_fb(ch["a"], ch["b"], p, r, h, K_solve // 3)
            disj_fbs.append((ch, pts_c, xmap_c))
            for pt in pts_c:
                q0 = ch["phi_hat"](pt)
                if q0 is None:
                    continue
                qc = (q0[0], q0[1] if q0[1] <= half_p else p - q0[1])
                if qc[0] not in union_xmap:
                    union_xmap[qc[0]] = len(union_pts)
                    union_pts.append(qc)

        ops_single, ops_disj, ops_union, ops_rho = [], [], [], []
        for _ in range(n_solve_trials):
            sec = rng.randrange(2, r - 1)
            Q0 = ec_mul(sec, P0, a, p)
            r_s = solve_0lp_single_fb(P0, Q0, a, p, r, pts_single, xmap_single, rng)
            curves_data = []
            for ch, pts_c, xmap_c in disj_fbs:
                curves_data.append({
                    "P": ch["phi"](P0), "Q": ch["phi"](Q0),
                    "a": ch["a"], "F_pts": pts_c, "x_to_idx": xmap_c,
                })
            r_d = solve_0lp_multi_disjoint(curves_data, p, r, rng)
            r_u = solve_0lp_single_fb(P0, Q0, a, p, r, union_pts, union_xmap, rng)
            r_p = run_vow_pollard_rho_neg(P0, Q0, a, p, r, rng)
            for res in (r_s, r_d, r_u, r_p):
                if res["k"] != sec or ec_mul(res["k"], P0, a, p) != Q0:
                    all_dlogs_verified = False
                else:
                    total_dlog_solves += 1
            ops_single.append(r_s["ec_ops"])
            ops_disj.append(r_d["ec_ops"])
            ops_union.append(r_u["ec_ops"])
            ops_rho.append(r_p["ec_ops"])

        ms = sum(ops_single) / n_solve_trials
        md = sum(ops_disj) / n_solve_trials
        mu = sum(ops_union) / n_solve_trials
        mp = sum(ops_rho) / n_solve_trials
        solve_summary[label] = {
            "p": p, "r": r, "K_tot": K_solve, "trials": n_solve_trials,
            "single_0lp_mean_ops": round(ms, 1),
            "disjoint_3curve_mean_ops": round(md, 1),
            "unified_pullback_mean_ops": round(mu, 1),
            "neg_rho_mean_ops": round(mp, 1),
            "disjoint_over_single_ratio": round(md / ms, 3),
            "unified_over_single_ratio": round(mu / ms, 3),
            "single_over_neg_rho_ratio": round(ms / mp, 1),
        }

    # Global verification checks
    p3_rows = {row["m_curves"]: row for row in regime_split_results["prime_3volcano_deg3"]["split_rows"]}
    c3_rows = {row["m_curves"]: row for row in regime_split_results["cofactor3_elkies_deg3"]["split_rows"]}
    c4_rows = {row["m_curves"]: row for row in regime_split_results["cofactor4_velu_deg2"]["split_rows"]}

    split_penalty_verified = (
        abs(p3_rows[3]["yield_ratio_vs_single"] - 1.0 / 3.0) < 0.08
        and abs(p3_rows[4]["yield_ratio_vs_single"] - 0.25) < 0.08
        and abs(c3_rows[3]["yield_ratio_vs_single"] - 1.0 / 3.0) < 0.08
        and abs(c4_rows[3]["yield_ratio_vs_single"] - 1.0 / 3.0) < 0.08
    )
    unified_no_speedup_verified = (
        0.85 <= regime_split_results["prime_3volcano_deg3"]["unified_dual_pullback"]["yield_ratio_vs_single"] <= 1.15
        and 0.85 <= regime_split_results["cofactor4_velu_deg2"]["unified_dual_pullback"]["yield_ratio_vs_single"] <= 1.15
    )
    solve_penalty_verified = (
        solve_summary["prime_3volcano_deg3"]["disjoint_over_single_ratio"] > 1.5
        and solve_summary["cofactor4_velu_deg2"]["disjoint_over_single_ratio"] > 1.5
    )
    indep_verified = max_abs_corr < 0.12

    elapsed_s = round(time.time() - t0, 2)
    summary = {
        "ok": (
            hom_passed == hom_checked
            and dual_passed == dual_checked
            and order_preserved == iso_total
            and j_changed == iso_total
            and s3_checked > 0
            and s3_passed == s3_checked
            and all_dlogs_verified
            and split_penalty_verified
            and unified_no_speedup_verified
            and solve_penalty_verified
            and indep_verified
        ),
        "isogenies_verified": iso_total,
        "hom_checks_passed": hom_passed,
        "hom_checks_total": hom_checked,
        "dual_checks_passed": dual_passed,
        "dual_checks_total": dual_checked,
        "s3_poly_checks_passed": s3_passed,
        "s3_poly_checks_total": s3_checked,
        "all_dlogs_verified": all_dlogs_verified,
        "total_dlog_solves": total_dlog_solves,
        "prime_3volcano_m3_yield_ratio": p3_rows[3]["yield_ratio_vs_single"],
        "prime_3volcano_m4_yield_ratio": p3_rows[4]["yield_ratio_vs_single"],
        "cofactor3_m3_yield_ratio": c3_rows[3]["yield_ratio_vs_single"],
        "cofactor4_deg2_m3_yield_ratio": c4_rows[3]["yield_ratio_vs_single"],
        "prime_3volcano_unified_ratio": regime_split_results["prime_3volcano_deg3"]["unified_dual_pullback"]["yield_ratio_vs_single"],
        "cofactor4_unified_ratio": regime_split_results["cofactor4_velu_deg2"]["unified_dual_pullback"]["yield_ratio_vs_single"],
        "max_abs_cross_curve_corr": max_abs_corr,
        "prime_3curve_solve_penalty": solve_summary["prime_3volcano_deg3"]["disjoint_over_single_ratio"],
        "cofactor4_3curve_solve_penalty": solve_summary["cofactor4_velu_deg2"]["disjoint_over_single_ratio"],
        "elapsed_s": elapsed_s,
    }

    print("=== DETAILED BENCHMARK ===")
    print(json.dumps({
        "algebraic_verification": {
            "isogenies_tested": iso_total,
            "hom_passed": hom_passed, "hom_total": hom_checked,
            "dual_passed": dual_passed, "dual_total": dual_checked,
            "order_preserved": order_preserved, "j_changed": j_changed,
        },
        "equal_work_split_yield": regime_split_results,
        "fixed_K_and_independence": fixed_k_comparison,
        "end_to_end_ecdlp_solves": solve_summary,
    }, indent=2))
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
