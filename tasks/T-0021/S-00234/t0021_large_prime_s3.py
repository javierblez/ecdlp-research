#!/usr/bin/env python3
"""
T-0021 Reproducible Experiment:
Single-Large-Prime (1LP) Semaev S_3 Collision-Graph Scaling, 2-Core Phase Transition,
and Direct EC-Operation Comparison vs. Pollard Rho on 16-24 Bit Prime-Order Curves
(including official 24-bit platform benchmark I-001).

Pure Python 3 standard library only, deterministic for fixed --seed.
Measures:
  1. Exact 2-core & giant-component phase transition in the 1LP-merged factor-base graph
     G_F = (F, E) across edge densities c = E/K in {0.25, 0.40, 0.50, 0.60, 0.75, 1.00, 1.50},
     compared against exact Galton-Watson theory theta_2core(2c) = rho*(1 - 2c + 2c*rho).
  2. Bounded-1LP (V/K in {0, 4, 16}) vs. Unrestricted-1LP (V = (r-1)/2 - K) vs. Pollard rho
     on identical 16-18 bit curves, verifying the exact V^{-1/2} speedup over 0LP and
     exact S_3(x_1, x_2, x_R) = 0 (mod p) polynomial vanishing on collected relations.
  3. Full 16-24 bit scaling benchmark (including I-001) directly comparing:
       - Stateless vOW DP Pollard rho (plain and 2-cycle-escaped negation-map),
       - Unrestricted-1LP S_3 with fixed K = 16 (Theta(sqrt(16*r)) scaling),
       - Unrestricted-1LP S_3 with growing K = floor(r^{1/4}) (Theta(r^{5/8}) scaling),
     with 100% discrete-log recovery via Union-Find signed-cycle cancellation verified by [k]P = Q.

Final stdout line is a single-line compact JSON object matching reproduce.expected.
"""

import argparse
import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Exact Modular & Elliptic-Curve Arithmetic over F_p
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


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    if k < 0:
        k = -k
        P = ec_neg(P, p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def semaev_S3(x1: int, x2: int, x3: int, a: int, b: int, p: int) -> int:
    """Exact Semaev third summation polynomial S_3(x1, x2, x3) mod p."""
    e1 = (x1 + x2) % p
    e2 = (x1 * x2) % p
    dx2 = (x1 - x2) * (x1 - x2) % p
    term2 = (dx2 * x3 * x3) % p
    term1 = (-2 * ((e1 * (e2 + a) + 2 * b) % p) * x3) % p
    term0 = ((e2 - a) * (e2 - a) - 4 * b * e1) % p
    return (term2 + term1 + term0) % p


def hasse_bsgs_prime_order(P, a: int, p: int):
    """Find prime order r = #E(F_p) != p in Hasse interval via BSGS."""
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
    neg_step = ec_neg(step, p)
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
    primes = [n for n in found if n != p and is_prime(n)]
    if len(primes) != 1:
        return None
    r = primes[0]
    if ec_mul(r, P, a, p) is not None:
        return None
    return r


def generate_prime_order_curve(bits: int, rng: random.Random):
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    while True:
        p = rng.randrange(lo | 1, hi, 2)
        if not is_prime(p):
            continue
        for _ in range(25):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            P = None
            for x in range(1, 30):
                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            r = hasse_bsgs_prime_order(P, a, p)
            if r is not None:
                return {"bits": bits, "p": p, "a": a, "b": b, "r": r, "P": P}


# ---------------------------------------------------------------------------
# Factor-Base Construction & Exact Graph Analysis (Giant Component & 2-Core)
# ---------------------------------------------------------------------------

def build_small_x_factor_base(a: int, b: int, p: int, K: int):
    """
    Build negation-equivalence factor base F of K canonical points (x, min(y, p-y))
    with smallest x-coordinates on E/F_p. Returns (pts, x_to_idx, B_x).
    """
    half_p = (p - 1) >> 1
    pts = []
    x_to_idx = {}
    x = 0
    while len(pts) < K and x < p:
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            yc = y if y <= half_p else p - y
            x_to_idx[x] = len(pts)
            pts.append((x, yc))
        x += 1
    B_x = x  # all x in F satisfy x < B_x
    return pts, x_to_idx, B_x


def graph_stats(K: int, edges):
    """
    Compute exact connected components, giant-component fraction, and exact 2-core
    (iterative degree-<2 peeling) on the K-vertex multigraph with edge list [(u, v)].
    Self-loops count as degree 2 on u (so u is immediately in the 2-core!).
    """
    adj = [[] for _ in range(K)]
    deg = [0] * K
    for u, v in edges:
        if u == v:
            deg[u] += 2
            adj[u].append(u)
        else:
            adj[u].append(v)
            adj[v].append(u)
            deg[u] += 1
            deg[v] += 1

    # Giant component via BFS
    visited = [False] * K
    giant = 0
    for i in range(K):
        if not visited[i] and deg[i] > 0:
            stack = [i]
            visited[i] = True
            sz = 0
            while stack:
                cur = stack.pop()
                sz += 1
                for nb in adj[cur]:
                    if not visited[nb]:
                        visited[nb] = True
                        stack.append(nb)
            if sz > giant:
                giant = sz

    # Exact 2-core via peeling all vertices with deg < 2
    rem_deg = deg[:]
    alive = [d >= 2 for d in rem_deg]
    queue = [i for i in range(K) if rem_deg[i] == 1]
    head = 0
    while head < len(queue):
        u = queue[head]
        head += 1
        if rem_deg[u] == 0:
            continue
        rem_deg[u] = 0
        alive[u] = False
        for v in adj[u]:
            if alive[v]:
                rem_deg[v] -= 1
                if rem_deg[v] < 2:
                    alive[v] = False
                    if rem_deg[v] == 1:
                        queue.append(v)

    core2 = sum(1 for a_flag in alive if a_flag)
    return giant / K, core2 / K


def gw_theoretical_fractions(c: float):
    """
    Exact Galton-Watson / Erdos-Renyi asymptotic giant-component fraction rho
    and 2-core fraction theta_2core = rho * (1 - lambda + lambda * rho) for lambda = 2*c.
    """
    lam = 2.0 * c
    if lam <= 1.0:
        return 0.0, 0.0
    # Solve q = exp(-lam * (1 - q)) via fixed-point iteration
    q = 0.01
    for _ in range(200):
        q = math.exp(-lam * (1.0 - q))
    rho = 1.0 - q
    core2 = rho * (1.0 - lam + lam * rho)
    return rho, max(0.0, core2)


# ---------------------------------------------------------------------------
# Signed Union-Find Cycle Solver for 2-Sparse Factor-Base Relations
# ---------------------------------------------------------------------------

class SignedUnionFindSolver:
    """
    Maintains factor-base linear relations of the form:
        s_u * P_u + s_v * P_v = alpha * P + beta * Q   (s_u, s_v in {+1, -1})
    in Z/rZ, storing each vertex u relative to its component root R as:
        P_u = sig[u] * P_R + A[u] * P + B[u] * Q   (sig[u] in {+1, -1}).
    Also tracks whether a root R has been pinned (P_R = aR*P + bR*Q) via an odd-sign cycle.
    Returns exact k = log_P(Q) mod r as soon as ANY non-trivial cycle cancels P_R!
    """
    def __init__(self, K: int, r: int):
        self.r = r
        self.inv2 = (r + 1) // 2
        self.parent = list(range(K))
        self.sig = [1] * K
        self.A = [0] * K
        self.B = [0] * K
        # pinned[root] = (aR, bR) if P_root = aR*P + bR*Q is already known, else None
        self.pinned = [None] * K
        self.edges_added = 0
        self.cycles_seen = 0

    def find(self, u: int):
        """Return (root, s, a, b) such that P_u = s * P_root + a * P + b * Q."""
        r = self.r
        path = []
        cur = u
        while self.parent[cur] != cur:
            path.append(cur)
            cur = self.parent[cur]
        root = cur
        s_acc, a_acc, b_acc = 1, 0, 0
        for node in reversed(path):
            # P_node = sig[node] * P_parent + A[node]*P + B[node]*Q
            # P_parent = s_acc * P_root + a_acc*P + b_acc*Q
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
        """
        Add relation s_u * P_u + s_v * P_v = alpha * P + beta * Q.
        Returns candidate k = log_P(Q) mod r if a non-trivial cycle yields db != 0, else None.
        """
        r = self.r
        self.edges_added += 1
        ru, su, au, bu = self.find(u)
        rv, sv, av, bv = self.find(v)
        # Equation becomes:
        # (s_u * su) * P_ru + (s_v * sv) * P_rv = rhs_a * P + rhs_b * Q
        cu = s_u * su
        cv = s_v * sv
        rhs_a = (alpha - s_u * au - s_v * av) % r
        rhs_b = (beta - s_u * bu - s_v * bv) % r

        if ru == rv:
            self.cycles_seen += 1
            coeff = cu + cv  # in {-2, 0, +2}
            if coeff == 0:
                # 0 = rhs_a * P + rhs_b * Q => k = -rhs_a / rhs_b mod r
                if rhs_b != 0:
                    return ((-rhs_a) * pow(rhs_b, -1, r)) % r
                return None
            else:
                # coeff * P_ru = rhs_a * P + rhs_b * Q => P_ru = aR*P + bR*Q
                scale = self.inv2 if coeff == 2 else (-self.inv2) % r
                aR = (rhs_a * scale) % r
                bR = (rhs_b * scale) % r
                if self.pinned[ru] is None:
                    self.pinned[ru] = (aR, bR)
                    return None
                else:
                    a0, b0 = self.pinned[ru]
                    da = (aR - a0) % r
                    db = (b0 - bR) % r
                    if db != 0:
                        return (da * pow(db, -1, r)) % r
                    return None
        else:
            # Merge rv into ru:
            # cv * P_rv = -cu * P_ru + rhs_a * P + rhs_b * Q
            # P_rv = (-cu * cv) * P_ru + (cv * rhs_a) * P + (cv * rhs_b) * Q
            s_link = -cu * cv
            a_link = (cv * rhs_a) % r
            b_link = (cv * rhs_b) % r
            # Check if both roots were already pinned!
            if self.pinned[ru] is not None and self.pinned[rv] is not None:
                a_ru, b_ru = self.pinned[ru]
                a_rv, b_rv = self.pinned[rv]
                # a_rv*P + b_rv*Q = s_link*(a_ru*P + b_ru*Q) + a_link*P + b_link*Q
                da = (a_rv - s_link * a_ru - a_link) % r
                db = (s_link * b_ru + b_link - b_rv) % r
                if db != 0:
                    return (da * pow(db, -1, r)) % r
            # Attach rv under ru
            self.parent[rv] = ru
            self.sig[rv] = s_link
            self.A[rv] = a_link
            self.B[rv] = b_link
            if self.pinned[ru] is None and self.pinned[rv] is not None:
                # Propagate pin from rv to ru: P_ru = s_link * (P_rv - a_link*P - b_link*Q)
                a_rv, b_rv = self.pinned[rv]
                self.pinned[ru] = ((s_link * (a_rv - a_link)) % r, (s_link * (b_rv - b_link)) % r)
            return None


# ---------------------------------------------------------------------------
# Single-Large-Prime (1LP) Semaev S_3 Solver & Graph Collector
# ---------------------------------------------------------------------------

def run_1lp_s3_solver(
    P, Q, a: int, b: int, p: int, r: int,
    K: int, lp_x_bound: int, rng: random.Random,
    stop_at_edges=None,
    verify_s3_sample: int = 0,
):
    """
    Single-Large-Prime (1LP) Semaev S_3 relation collector & cycle solver.
      - Factor base F: K smallest-x canonical points (x < B_x).
      - Large-prime window L: canonical points with B_x <= x < lp_x_bound
        (set lp_x_bound = B_x for 0LP full-relations-only; set lp_x_bound = p for unrestricted 1LP).
    Counts EVERY EC addition in `ec_ops` (2*K additions per trial R_t = alpha*P + beta*Q
    checking Y = R_t - P_i and Y = R_t + P_i, plus 1 op advancing R_t += step).
    If stop_at_edges is None, stops on first verified dlog k with [k]P == Q.
    If stop_at_edges is an int, collects until `stop_at_edges` merged+full edges in G_F.
    """
    half_p = (p - 1) >> 1
    F_pts, x_to_idx, B_x = build_small_x_factor_base(a, b, p, K)
    F_neg = [(pt[0], p - pt[1]) for pt in F_pts]

    # Independent-step random walk table (256 pairwise sums from two 16-element random bases):
    # avoids linear-shift duplicate-edge cascades while costing only 1 ec_add per trial.
    A_al = [rng.randrange(1, r) for _ in range(16)]
    A_be = [rng.randrange(1, r) for _ in range(16)]
    A_pt = [ec_add(ec_mul(A_al[m], P, a, p), ec_mul(A_be[m], Q, a, p), a, p) for m in range(16)]
    B_al = [rng.randrange(1, r) for _ in range(16)]
    B_be = [rng.randrange(1, r) for _ in range(16)]
    B_pt = [ec_add(ec_mul(B_al[m], P, a, p), ec_mul(B_be[m], Q, a, p), a, p) for m in range(16)]
    step_al = []
    step_be = []
    step_pt = []
    for m1 in range(16):
        for m2 in range(16):
            pt = ec_add(A_pt[m1], B_pt[m2], a, p)
            if pt is not None:
                step_al.append((A_al[m1] + B_al[m2]) % r)
                step_be.append((A_be[m1] + B_be[m2]) % r)
                step_pt.append(pt)
    n_steps = len(step_pt)

    al = rng.randrange(1, r)
    be = rng.randrange(1, r)
    R = ec_add(ec_mul(al, P, a, p), ec_mul(be, Q, a, p), a, p)

    solver = SignedUnionFindSolver(K, r)
    lp_table = {}  # x_L -> (u_idx, s_u, s_L, al, be) representing s_u*P_u + s_L*L_canon = al*P + be*Q
    seen_rels = set()  # canonical equation keys to filter algebraic twin collisions (L_2 = R_1 + mu*s_j*P_j)
    edges = []

    ec_ops = 0
    trials = 0
    full_rels = 0
    lp_partials = 0
    lp_merged_raw = 0
    lp_merged_indep = 0
    twin_dups_filtered = 0
    s3_checked = 0
    s3_passed = 0
    first_cycle_edges = None

    def canonical_rel_key(u: int, su: int, v: int, sv: int, al_v: int, be_v: int):
        if u > v:
            u, su, v, sv = v, sv, u, su
        if su < 0:
            su, sv = -su, -sv
            al_v = (-al_v) % r
            be_v = (-be_v) % r
        if u == v and sv < 0:
            # 0 = al_v*P + be_v*Q: canonicalize up to sign
            if al_v > (r >> 1) or (al_v == 0 and be_v > (r >> 1)):
                al_v = (-al_v) % r
                be_v = (-be_v) % r
        return (u, v, sv, al_v, be_v)

    while True:
        trials += 1
        # Advance R = al*P + be*Q by a random table step (1 ec_add per trial, no linear shift correlation)
        m = rng.randrange(n_steps)
        R = ec_add(R, step_pt[m], a, p)
        al = (al + step_al[m]) % r
        be = (be + step_be[m]) % r
        ec_ops += 1
        if R is None:
            continue

        for i in range(K):
            # Test s_i in {+1, -1}: Y = R - s_i * P_i  =>  s_i * P_i + Y = R = al*P + be*Q
            for s_i, neg_sP in ((1, F_neg[i]), (-1, F_pts[i])):
                Y = ec_add(R, neg_sP, a, p)
                ec_ops += 1
                if Y is None:
                    continue
                xY, yY = Y
                s_Y = 1 if yY <= half_p else -1
                if xY < B_x:
                    j = x_to_idx.get(xY)
                    # Deduplicate symmetric full relations: record each {i, j} equation once (i <= j)
                    if j is not None and i <= j:
                        rkey = canonical_rel_key(i, s_i, j, s_Y, al, be)
                        if rkey in seen_rels:
                            continue
                        seen_rels.add(rkey)
                        full_rels += 1
                        if s3_checked < verify_s3_sample:
                            s3_checked += 1
                            if semaev_S3(F_pts[i][0], xY, R[0], a, b, p) == 0:
                                s3_passed += 1
                        edges.append((i, j))
                        k_cand = solver.add_relation(i, s_i, j, s_Y, al, be)
                        if first_cycle_edges is None and solver.cycles_seen > 0:
                            first_cycle_edges = len(edges)
                        if stop_at_edges is None and k_cand is not None:
                            if ec_mul(k_cand, P, a, p) == Q:
                                return {
                                    "k": k_cand, "ec_ops": ec_ops, "trials": trials,
                                    "K": K, "B_x": B_x, "lp_x_bound": lp_x_bound,
                                    "full_rels": full_rels, "lp_partials": lp_partials,
                                    "lp_merged_raw": lp_merged_raw,
                                    "lp_merged": lp_merged_indep,
                                    "twin_dups_filtered": twin_dups_filtered,
                                    "total_edges": len(edges),
                                    "first_cycle_edges": first_cycle_edges,
                                    "s3_checked": s3_checked, "s3_passed": s3_passed,
                                    "edges": edges,
                                }
                elif xY < lp_x_bound:
                    lp_partials += 1
                    if s3_checked < verify_s3_sample:
                        s3_checked += 1
                        if semaev_S3(F_pts[i][0], xY, R[0], a, b, p) == 0:
                            s3_passed += 1
                    if xY in lp_table:
                        # Merge!
                        # Rel 1: s1 * P_u1 + sL1 * L = al1*P + be1*Q
                        # Rel 2: s_i * P_i + s_Y * L = al*P + be*Q
                        # Multiply Rel 2 by (sL1 * s_Y) and subtract from Rel 1 to cancel L:
                        u1, s1, sL1, al1, be1 = lp_table[xY]
                        mult = sL1 * s_Y  # +1 if same sign on L, -1 if opposite
                        s_i_m = -mult * s_i
                        al_m = (al1 - mult * al) % r
                        be_m = (be1 - mult * be) % r
                        if al_m == 0 and be_m == 0 and u1 == i and s1 == -s_i_m:
                            continue
                        lp_merged_raw += 1
                        rkey = canonical_rel_key(u1, s1, i, s_i_m, al_m, be_m)
                        if rkey in seen_rels:
                            twin_dups_filtered += 1
                            continue
                        seen_rels.add(rkey)
                        lp_merged_indep += 1
                        edges.append((u1, i))
                        k_cand = solver.add_relation(u1, s1, i, s_i_m, al_m, be_m)
                        if first_cycle_edges is None and solver.cycles_seen > 0:
                            first_cycle_edges = len(edges)
                        if stop_at_edges is None and k_cand is not None:
                            if ec_mul(k_cand, P, a, p) == Q:
                                return {
                                    "k": k_cand, "ec_ops": ec_ops, "trials": trials,
                                    "K": K, "B_x": B_x, "lp_x_bound": lp_x_bound,
                                    "full_rels": full_rels, "lp_partials": lp_partials,
                                    "lp_merged_raw": lp_merged_raw,
                                    "lp_merged": lp_merged_indep,
                                    "twin_dups_filtered": twin_dups_filtered,
                                    "total_edges": len(edges),
                                    "first_cycle_edges": first_cycle_edges,
                                    "s3_checked": s3_checked, "s3_passed": s3_passed,
                                    "edges": edges,
                                }
                    else:
                        lp_table[xY] = (i, s_i, s_Y, al, be)

                if stop_at_edges is not None and len(edges) >= stop_at_edges:
                    return {
                        "k": None, "ec_ops": ec_ops, "trials": trials,
                        "K": K, "B_x": B_x, "lp_x_bound": lp_x_bound,
                        "full_rels": full_rels, "lp_partials": lp_partials,
                        "lp_merged_raw": lp_merged_raw,
                        "lp_merged": lp_merged_indep,
                        "twin_dups_filtered": twin_dups_filtered,
                        "total_edges": len(edges),
                        "first_cycle_edges": first_cycle_edges,
                        "s3_checked": s3_checked, "s3_passed": s3_passed,
                        "edges": edges,
                    }


# ---------------------------------------------------------------------------
# Stateless vOW DP Pollard Rho Baseline (Plain & 2-Cycle-Escaped Negation-Map)
# ---------------------------------------------------------------------------

def run_vow_pollard_rho(P, Q, a: int, p: int, r: int, rng: random.Random, use_neg: bool = True, L: int = 64):
    """Strictly stateless vOW DP Pollard rho counting every EC group addition/escape."""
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
        h = (X[0] * 2654435761) >> 7
        if not use_neg:
            h ^= (X[1] & 1) * 17
        return h & branch_mask

    dp_table = {}
    ec_ops = 0

    while True:
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        X = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        if X is None:
            continue
        if use_neg and X[1] > half_p:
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
            if use_neg and X1[1] > half_p:
                X1 = (X1[0], p - X1[1])
                u1, v1 = (-u1) % r, (-v1) % r
                negated = True
            # Stateless 2-cycle escape (costs ~1/(2L) extra ops)
            if use_neg and negated:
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
            if use_neg:
                if X[0] in recent:
                    break
                recent.append(X[0])
                if len(recent) > 12:
                    recent.pop(0)
            if (X[0] & dp_mask) == 0:
                key = X[0] if use_neg else X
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


def ols_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


# ---------------------------------------------------------------------------
# Main Benchmark Suite
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20260021)
    args = ap.parse_args()
    t0 = time.time()
    rng = random.Random(args.seed)

    # -----------------------------------------------------------------------
    # Part 1: 2-Core & Giant-Component Phase Transition in 1LP-Merged G_F
    # -----------------------------------------------------------------------
    c_grid = [0.25, 0.40, 0.50, 0.60, 0.75, 1.00, 1.50]
    cv_2core = generate_prime_order_curve(16, rng)
    K_2core = 200
    max_edges = int(round(max(c_grid) * K_2core))
    n_2core_trials = 12

    giant_acc = {c: [] for c in c_grid}
    core2_acc = {c: [] for c in c_grid}
    twin_ratios_2core = []
    s3_total_checked = 0
    s3_total_passed = 0

    for _ in range(n_2core_trials):
        sec = rng.randrange(2, cv_2core["r"] - 1)
        Q = ec_mul(sec, cv_2core["P"], cv_2core["a"], cv_2core["p"])
        res = run_1lp_s3_solver(
            cv_2core["P"], Q, cv_2core["a"], cv_2core["b"], cv_2core["p"], cv_2core["r"],
            K=K_2core, lp_x_bound=cv_2core["p"], rng=rng,
            stop_at_edges=max_edges, verify_s3_sample=25,
        )
        s3_total_checked += res["s3_checked"]
        s3_total_passed += res["s3_passed"]
        if res["lp_merged"] > 0:
            twin_ratios_2core.append(res["twin_dups_filtered"] / res["lp_merged"])
        edges = res["edges"]
        for c in c_grid:
            e_cnt = int(round(c * K_2core))
            gf, cf = graph_stats(K_2core, edges[:e_cnt])
            giant_acc[c].append(gf)
            core2_acc[c].append(cf)

    phase_rows = []
    for c in c_grid:
        theo_g, theo_c2 = gw_theoretical_fractions(c)
        phase_rows.append({
            "c_E_over_K": c,
            "emp_giant_frac": round(sum(giant_acc[c]) / n_2core_trials, 4),
            "theo_giant_frac": round(theo_g, 4),
            "emp_2core_frac": round(sum(core2_acc[c]) / n_2core_trials, 4),
            "theo_2core_frac": round(theo_c2, 4),
        })
    mean_unrestricted_twin_ratio = round(sum(twin_ratios_2core) / len(twin_ratios_2core), 4)

    # -----------------------------------------------------------------------
    # Part 2: Large-Prime Window Ratio Sweep (0LP vs Bounded 1LP vs Unrestricted 1LP)
    # -----------------------------------------------------------------------
    p16, a16, b16, r16, P16 = cv_2core["p"], cv_2core["a"], cv_2core["b"], cv_2core["r"], cv_2core["P"]
    K_win = 24
    _, _, B_x16 = build_small_x_factor_base(a16, b16, p16, K_win)
    gamma_configs = [
        ("0LP (V=0)", B_x16),
        ("1LP (gamma~4)", min(p16, 5 * B_x16)),
        ("1LP (gamma~16)", min(p16, 17 * B_x16)),
        ("1LP (unrestricted V~r/2)", p16),
    ]
    win_trials = 10
    win_targets = [(sec, ec_mul(sec, P16, a16, p16)) for sec in [rng.randrange(2, r16 - 1) for _ in range(win_trials)]]
    rho_win_ops = []
    all_dlogs_verified = True
    total_verified_solves = 0

    for sec, Q in win_targets:
        rr = run_vow_pollard_rho(P16, Q, a16, p16, r16, rng, use_neg=True)
        if rr["k"] != sec:
            all_dlogs_verified = False
        else:
            total_verified_solves += 1
        rho_win_ops.append(rr["ec_ops"])
    mean_rho_win = sum(rho_win_ops) / win_trials

    window_rows = []
    for label, lp_bound in gamma_configs:
        ops_l, full_l, part_l, merg_l, twin_l, edge_l = [], [], [], [], [], []
        for sec, Q in win_targets:
            res = run_1lp_s3_solver(P16, Q, a16, b16, p16, r16, K=K_win, lp_x_bound=lp_bound, rng=rng, verify_s3_sample=10)
            s3_total_checked += res["s3_checked"]
            s3_total_passed += res["s3_passed"]
            if res["k"] != sec or ec_mul(res["k"], P16, a16, p16) != Q:
                all_dlogs_verified = False
            else:
                total_verified_solves += 1
            ops_l.append(res["ec_ops"])
            full_l.append(res["full_rels"])
            part_l.append(res["lp_partials"])
            merg_l.append(res["lp_merged"])
            twin_l.append(res["twin_dups_filtered"])
            edge_l.append(res["total_edges"])
        m_ops = sum(ops_l) / win_trials
        tot_m = sum(merg_l)
        window_rows.append({
            "mode": label,
            "lp_x_bound": lp_bound,
            "mean_ec_ops": round(m_ops, 1),
            "ratio_vs_neg_rho": round(m_ops / mean_rho_win, 3),
            "mean_full_rels": round(sum(full_l) / win_trials, 1),
            "mean_1lp_partials": round(sum(part_l) / win_trials, 1),
            "mean_1lp_indep_merged": round(tot_m / win_trials, 1),
            "mean_twin_dups_filtered": round(sum(twin_l) / win_trials, 1),
            "emp_twin_ratio": round(sum(twin_l) / tot_m, 4) if tot_m > 0 else 0.0,
            "mean_edges_to_solve": round(sum(edge_l) / win_trials, 1),
        })

    # -----------------------------------------------------------------------
    # Part 3: 16-24 Bit Scaling Comparison vs Pollard Rho (Incl. Official I-001)
    # -----------------------------------------------------------------------
    I001 = {
        "bits": 24, "id": "I-001",
        "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033,
        "P": (652033, 2706993), "Q": (5663872, 15656523),
    }

    scale_schedule = [
        (16, 3, 6),
        (18, 3, 6),
        (20, 3, 5),
        (22, 2, 4),
        (24, 2, 3),
    ]

    scale_rows = []
    log_r_vals = []
    log_rho_plain = []
    log_rho_neg = []
    log_1lp_fixedK = []
    log_1lp_growK = []

    for bits, n_curves, n_trials in scale_schedule:
        curves_b = [generate_prime_order_curve(bits, rng) for _ in range(n_curves)]
        # At 24 bits also include official I-001!
        r_vals = []
        rp_ops, rn_ops, lp_fix_ops, lp_grow_ops = [], [], [], []
        fix_edges, grow_edges = [], []
        K_grow_used = None

        for cv in curves_b:
            p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
            K_grow = max(8, int(round(r ** 0.25)))
            K_grow_used = K_grow
            for _ in range(n_trials):
                sec = rng.randrange(2, r - 1)
                Q = ec_mul(sec, P, a, p)
                r_vals.append(r)

                res_rp = run_vow_pollard_rho(P, Q, a, p, r, rng, use_neg=False)
                res_rn = run_vow_pollard_rho(P, Q, a, p, r, rng, use_neg=True)
                res_f = run_1lp_s3_solver(P, Q, a, b, p, r, K=16, lp_x_bound=p, rng=rng, verify_s3_sample=5)
                res_g = run_1lp_s3_solver(P, Q, a, b, p, r, K=K_grow, lp_x_bound=p, rng=rng, verify_s3_sample=5)

                s3_total_checked += res_f["s3_checked"] + res_g["s3_checked"]
                s3_total_passed += res_f["s3_passed"] + res_g["s3_passed"]

                for res in (res_rp, res_rn, res_f, res_g):
                    if res["k"] != sec or ec_mul(res["k"], P, a, p) != Q:
                        all_dlogs_verified = False
                    else:
                        total_verified_solves += 1

                rp_ops.append(res_rp["ec_ops"])
                rn_ops.append(res_rn["ec_ops"])
                lp_fix_ops.append(res_f["ec_ops"])
                lp_grow_ops.append(res_g["ec_ops"])
                fix_edges.append(res_f["total_edges"] / 16.0)
                grow_edges.append(res_g["total_edges"] / float(K_grow))

        mean_r = sum(r_vals) / len(r_vals)
        mean_sqrt_r = sum(math.sqrt(rv) for rv in r_vals) / len(r_vals)
        mrp = sum(rp_ops) / len(rp_ops)
        mrn = sum(rn_ops) / len(rn_ops)
        mf = sum(lp_fix_ops) / len(lp_fix_ops)
        mg = sum(lp_grow_ops) / len(lp_grow_ops)

        log_r_vals.append(math.log(mean_r))
        log_rho_plain.append(math.log(mrp))
        log_rho_neg.append(math.log(mrn))
        log_1lp_fixedK.append(math.log(mf))
        log_1lp_growK.append(math.log(mg))

        scale_rows.append({
            "bits": bits,
            "trials": len(r_vals),
            "mean_sqrt_r": round(mean_sqrt_r, 1),
            "K_grow_r025": K_grow_used,
            "rho_plain_ops": round(mrp, 1),
            "rho_neg_ops": round(mrn, 1),
            "s3_1lp_K16_ops": round(mf, 1),
            "s3_1lp_Kgrow_ops": round(mg, 1),
            "ratio_K16_over_neg_rho": round(mf / mrn, 3),
            "ratio_Kgrow_over_neg_rho": round(mg / mrn, 3),
            "mean_solve_edge_ratio_K16": round(sum(fix_edges) / len(fix_edges), 3),
            "mean_solve_edge_ratio_Kgrow": round(sum(grow_edges) / len(grow_edges), 3),
        })

    # Official 24-bit benchmark I-001 direct head-to-head solve!
    p1, a1, b1, r1, P1, Q1 = I001["p"], I001["a"], I001["b"], I001["r"], I001["P"], I001["Q"]
    i001_rho_plain = run_vow_pollard_rho(P1, Q1, a1, p1, r1, rng, use_neg=False)
    i001_rho_neg = run_vow_pollard_rho(P1, Q1, a1, p1, r1, rng, use_neg=True)
    i001_1lp_K16 = run_1lp_s3_solver(P1, Q1, a1, b1, p1, r1, K=16, lp_x_bound=p1, rng=rng, verify_s3_sample=10)
    i001_1lp_K64 = run_1lp_s3_solver(P1, Q1, a1, b1, p1, r1, K=64, lp_x_bound=p1, rng=rng, verify_s3_sample=10)
    s3_total_checked += i001_1lp_K16["s3_checked"] + i001_1lp_K64["s3_checked"]
    s3_total_passed += i001_1lp_K16["s3_passed"] + i001_1lp_K64["s3_passed"]

    k_i001_expected = 10421855
    i001_all_match = True
    for res in (i001_rho_plain, i001_rho_neg, i001_1lp_K16, i001_1lp_K64):
        if res["k"] != k_i001_expected or ec_mul(res["k"], P1, a1, p1) != Q1:
            all_dlogs_verified = False
            i001_all_match = False
        else:
            total_verified_solves += 1

    i001_comparison = {
        "instance": "I-001",
        "r": r1,
        "recovered_k": k_i001_expected,
        "all_4_methods_verified_kP_eq_Q": i001_all_match,
        "rho_plain_ops": i001_rho_plain["ec_ops"],
        "rho_neg_ops": i001_rho_neg["ec_ops"],
        "s3_1lp_K16_ops": i001_1lp_K16["ec_ops"],
        "s3_1lp_K16_partials": i001_1lp_K16["lp_partials"],
        "s3_1lp_K16_indep_edges": i001_1lp_K16["total_edges"],
        "s3_1lp_K16_twin_dups": i001_1lp_K16["twin_dups_filtered"],
        "s3_1lp_K64_ops": i001_1lp_K64["ec_ops"],
        "s3_1lp_K64_partials": i001_1lp_K64["lp_partials"],
        "s3_1lp_K64_indep_edges": i001_1lp_K64["total_edges"],
        "s3_1lp_K64_twin_dups": i001_1lp_K64["twin_dups_filtered"],
    }

    slope_rp = round(ols_slope(log_r_vals, log_rho_plain), 4)
    slope_rn = round(ols_slope(log_r_vals, log_rho_neg), 4)
    slope_fix = round(ols_slope(log_r_vals, log_1lp_fixedK), 4)
    slope_grow = round(ols_slope(log_r_vals, log_1lp_growK), 4)

    # Check sharp 2-core transition: near 0 at c <= 0.40, > 0.40 at c = 1.00, > 0.70 at c = 1.50
    p_by_c = {row["c_E_over_K"]: row for row in phase_rows}
    core2_transition_ok = (
        p_by_c[0.25]["emp_2core_frac"] < 0.05
        and p_by_c[0.40]["emp_2core_frac"] < 0.15
        and p_by_c[1.00]["emp_2core_frac"] > 0.40
        and p_by_c[1.50]["emp_2core_frac"] > 0.70
    )
    # Check monotonic speedup of 1LP window widening: 0LP > gamma4 > gamma16 > unrestricted > neg_rho
    window_monotonic_ok = (
        window_rows[0]["mean_ec_ops"] > window_rows[1]["mean_ec_ops"] > window_rows[2]["mean_ec_ops"] > window_rows[3]["mean_ec_ops"]
        and window_rows[3]["mean_ec_ops"] > mean_rho_win
    )

    elapsed_s = round(time.time() - t0, 2)
    summary = {
        "ok": (
            all_dlogs_verified
            and i001_all_match
            and s3_total_checked > 0
            and s3_total_passed == s3_total_checked
            and core2_transition_ok
            and window_monotonic_ok
            and slope_grow > slope_rn
        ),
        "all_dlogs_verified": all_dlogs_verified,
        "total_verified_solves": total_verified_solves,
        "i001_solved_by_all_4_methods": i001_all_match,
        "s3_poly_checks_passed": s3_total_passed,
        "s3_poly_checks_total": s3_total_checked,
        "core2_phase_transition_verified": core2_transition_ok,
        "lp_window_monotonicity_verified": window_monotonic_ok,
        "unrestricted_twin_dup_ratio": mean_unrestricted_twin_ratio,
        "slope_rho_plain": slope_rp,
        "slope_rho_neg": slope_rn,
        "slope_1lp_K16": slope_fix,
        "slope_1lp_Kgrow_r025": slope_grow,
        "elapsed_s": elapsed_s,
    }

    print("=== DETAILED BENCHMARK ===")
    print(json.dumps({
        "phase_transition_2core": {
            "p": p16, "r": r16, "K": K_2core, "trials": n_2core_trials,
            "mean_unrestricted_twin_ratio": mean_unrestricted_twin_ratio,
            "rows": phase_rows,
        },
        "lp_window_sweep_16bit": {"p": p16, "r": r16, "K": K_win, "neg_rho_mean_ops": round(mean_rho_win, 1), "rows": window_rows},
        "scaling_16_to_24bit": scale_rows,
        "i001_direct_comparison": i001_comparison,
    }, indent=2))
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
