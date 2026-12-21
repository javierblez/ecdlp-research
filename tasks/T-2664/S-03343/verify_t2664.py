#!/usr/bin/env python3
"""
Pure-Python stdlib verifier for T-2664:
Kohel (1996) l-Isogeny Volcano Structure & ECDLP Volcano-Transfer Invariance.
Certifies:
1. Full l = 2 (height 3, split crater, 8 vertices) and l = 3 (height 2, inert crater,
   17 vertices) isogeny volcanoes via exact F_p-roots of Phi_2 and Phi_3 on the
   certified 25-bit D_K = -7 (j = -3375, Aut = {+-1}) prime p = 21696721.
2. Live multi-step Velu isogeny walks and exact dual recovery + bidirectional ECDLP
   transport ([n]P = Q <-> [n]walk(P) = walk(Q)) across:
   - l = 2 (3-step walk, degree 8, r = 150607 on D_K = -7, p = 21696721),
   - l = 3 (2-step walk, degree 9, r = 150607 on D_K = -7, p = 21696721),
   - l = 5 (2-step walk, degree 25, r = 266797 on D_K = -11, p = 26669371).
"""
import json
import random
import time
from collections import deque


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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod_p(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


# ----------------------------------------------------------------------
# Univariate polynomial arithmetic over F_p (for exact Phi_2 / Phi_3 roots)
# ----------------------------------------------------------------------
def poly_trim(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_add(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_mod(a, b, p):
    a = list(a)
    b = poly_trim(b, p)
    inv_lc = pow(b[-1], p - 2, p)
    db = len(b) - 1
    while len(a) - 1 >= db:
        coef = (a[-1] * inv_lc) % p
        shift = len(a) - 1 - db
        for i in range(db + 1):
            a[shift + i] = (a[shift + i] - coef * b[i]) % p
        a = poly_trim(a, p)
    return a


def poly_div(a, b, p):
    a = list(a)
    b = poly_trim(b, p)
    inv_lc = pow(b[-1], p - 2, p)
    db = len(b) - 1
    q = [0] * max(0, len(a) - db)
    while len(a) - 1 >= db:
        coef = (a[-1] * inv_lc) % p
        shift = len(a) - 1 - db
        q[shift] = coef
        for i in range(db + 1):
            a[shift + i] = (a[shift + i] - coef * b[i]) % p
        a = poly_trim(a, p)
    return poly_trim(q, p), a


def poly_gcd(a, b, p):
    a, b = poly_trim(a, p), poly_trim(b, p)
    while b:
        a, b = b, poly_mod(a, b, p)
    if a:
        inv_lc = pow(a[-1], p - 2, p)
        a = [(c * inv_lc) % p for c in a]
    return a


def poly_powmod(base, exp, mod, p):
    res = [1]
    b = poly_mod(base, mod, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, b, p), mod, p)
        b = poly_mod(poly_mul(b, b, p), mod, p)
        exp >>= 1
    return res


def poly_roots_with_mult(f, p, rng):
    """Return list of (root, multiplicity) of polynomial f over F_p (odd prime p)."""
    f = poly_trim(f, p)
    # Extract linear factor product g = gcd(f, X^p - X)
    xp = poly_powmod([0, 1], p, f, p)
    g = poly_gcd(f, poly_sub(xp, [0, 1], p), p)
    # Split square-free g via Cantor-Zassenhaus
    roots = []

    def split(h):
        d = len(h) - 1
        if d <= 0:
            return
        if d == 1:
            r = (-h[0] * pow(h[1], p - 2, p)) % p
            roots.append(r)
            return
        while True:
            a = rng.randrange(0, p)
            t = poly_powmod([a, 1], (p - 1) // 2, h, p)
            t = poly_sub(t, [1], p)
            g1 = poly_gcd(h, t, p)
            if 0 < len(g1) - 1 < d:
                g2, rem = poly_div(h, g1, p)
                assert not rem
                split(g1)
                split(g2)
                return

    split(g)
    out = []
    for r in sorted(set(roots)):
        # Compute exact multiplicity by dividing out (X - r)
        mult = 0
        cur = f
        lin = [(-r) % p, 1]
        while True:
            q, rem = poly_div(cur, lin, p)
            if rem:
                break
            mult += 1
            cur = q
        out.append((r, mult))
    return out


def phi2_poly(j: int, p: int):
    return poly_trim([
        (j**3 - 162000 * j**2 + 8748000000 * j - 157464000000000) % p,
        (1488 * j**2 + 40773375 * j + 8748000000) % p,
        (-j**2 + 1488 * j - 162000) % p,
        1,
    ], p)


def phi3_poly(j: int, p: int):
    return poly_trim([
        (j**4 + 36864000 * j**3 + 452984832000000 * j**2 + 1855425871872000000000 * j) % p,
        (-1069956 * j**3 + 8900222976000 * j**2 - 770845966336000000 * j + 1855425871872000000000) % p,
        (2232 * j**3 + 2587918086 * j**2 + 8900222976000 * j + 452984832000000) % p,
        (-j**3 + 2232 * j**2 - 1069956 * j + 36864000) % p,
        1,
    ], p)


def explore_volcano(j_start: int, l: int, p: int, rng):
    """BFS the F_p-rational l-isogeny volcano component starting at j_start (l in {2, 3})."""
    poly_fn = phi2_poly if l == 2 else phi3_poly
    adj = {}
    q = deque([j_start % p])
    while q:
        u = q.popleft()
        if u in adj:
            continue
        nbrs = poly_roots_with_mult(poly_fn(u, p), p, rng)
        adj[u] = nbrs
        for v, _ in nbrs:
            if v not in adj:
                q.append(v)
    return adj


# ----------------------------------------------------------------------
# Short Weierstrass EC arithmetic & general Velu l-isogeny
# ----------------------------------------------------------------------
class Curve:
    def __init__(self, p: int, a: int, b: int):
        self.p = p
        self.a = a % p
        self.b = b % p
        disc = (4 * pow(self.a, 3, p) + 27 * pow(self.b, 2, p)) % p
        assert disc != 0, "singular curve"

    def j_inv(self) -> int:
        p = self.p
        a3 = (4 * pow(self.a, 3, p)) % p
        disc = (a3 + 27 * pow(self.b, 2, p)) % p
        return (1728 * a3 * pow(disc, p - 2, p)) % p

    def on_curve(self, P) -> bool:
        if P is None:
            return True
        x, y = P
        return (y * y - (pow(x, 3, self.p) + self.a * x + self.b)) % self.p == 0

    def neg(self, P):
        return None if P is None else (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * pow((2 * y1) % p, p - 2, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k: int, P):
        if k < 0:
            return self.mul(-k, self.neg(P))
        res = None
        acc = P
        while k > 0:
            if k & 1:
                res = self.add(res, acc)
            acc = self.add(acc, acc)
            k >>= 1
        return res

    def random_point(self, rng):
        p = self.p
        while True:
            x = rng.randrange(0, p)
            rhs = (pow(x, 3, p) + self.a * x + self.b) % p
            y = sqrt_mod_p(rhs, p)
            if y is not None:
                return (x, y)


def velu_isogeny(E: Curve, K_gen, l: int):
    """Exact Velu l-isogeny from E with cyclic kernel <K_gen> of prime order l."""
    p, a, b = E.p, E.a, E.b
    assert K_gen is not None and E.mul(l, K_gen) is None
    # Partition nonzero kernel points into 2-torsion F_2 and half-set R^+ for odd torsion
    ker_pts = []
    cur = K_gen
    for _ in range(l - 1):
        ker_pts.append(cur)
        cur = E.add(cur, K_gen)
    assert cur is None

    if l == 2:
        x0, y0 = K_gen
        assert y0 == 0
        t = (3 * x0 * x0 + a) % p
        w = (x0 * t) % p
        E_cod = Curve(p, (a - 5 * t) % p, (b - 7 * w) % p)

        def phi(P):
            if P is None:
                return None
            x, y = P
            dx = (x - x0) % p
            if dx == 0:
                return None
            inv_dx = pow(dx, p - 2, p)
            inv_dx2 = (inv_dx * inv_dx) % p
            return ((x + t * inv_dx) % p, (y * (1 - t * inv_dx2)) % p)

        return E_cod, phi

    # Odd prime l: choose one representative from each {Q, -Q} pair
    half = []
    seen_x = set()
    for Q in ker_pts:
        if Q[0] not in seen_x:
            seen_x.add(Q[0])
            half.append(Q)
    assert len(half) == (l - 1) // 2

    t_tot = 0
    w_tot = 0
    terms = []
    for xQ, yQ in half:
        gx = (3 * xQ * xQ + a) % p
        tQ = (2 * gx) % p
        uQ = (4 * yQ * yQ) % p
        wQ = (uQ + xQ * tQ) % p
        t_tot = (t_tot + tQ) % p
        w_tot = (w_tot + wQ) % p
        terms.append((xQ, yQ, tQ, uQ))

    E_cod = Curve(p, (a - 5 * t_tot) % p, (b - 7 * w_tot) % p)

    def phi(P):
        if P is None:
            return None
        x, y = P
        xp = x
        yp = y
        for xQ, yQ, tQ, uQ in terms:
            dx = (x - xQ) % p
            if dx == 0:
                return None
            inv1 = pow(dx, p - 2, p)
            inv2 = (inv1 * inv1) % p
            inv3 = (inv2 * inv1) % p
            xp = (xp + tQ * inv1 + uQ * inv2) % p
            yp = (yp - y * (tQ * inv2 + 2 * uQ * inv3)) % p
        return (xp % p, yp % p)

    return E_cod, phi


def find_point_of_prime_order(E: Curve, N: int, l: int, rng):
    """Find a point of exact prime order l | N regardless of l-Sylow group structure."""
    assert N % l == 0 and is_prime(l)
    m = N
    while m % l == 0:
        m //= l
    for _ in range(500):
        P = E.random_point(rng)
        Q = E.mul(m, P)
        if Q is None:
            continue
        while True:
            nxt = E.mul(l, Q)
            if nxt is None:
                return Q
            Q = nxt
    raise RuntimeError(f"failed to find point of prime order {l}")


def find_point_of_exact_order(E: Curve, N: int, ord_target: int, rng):
    """Find a point of exact prime-power or prime order ord_target | N on E."""
    assert N % ord_target == 0
    cof = N // ord_target
    # Factor ord_target (small prime or prime power)
    prime_divs = []
    tmp = ord_target
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            prime_divs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        prime_divs.append(tmp)
    for _ in range(500):
        P = E.random_point(rng)
        Q = E.mul(cof, P)
        if Q is None:
            continue
        if E.mul(ord_target, Q) is not None:
            continue
        if all(E.mul(ord_target // q, Q) is not None for q in prime_divs):
            return Q
    raise RuntimeError(f"failed to find point of order {ord_target}")


def find_curve_twist(p: int, a0: int, b0: int, N_expected: int, rng):
    """Pick either (a0, b0) or its quadratic twist so #E(F_p) == N_expected."""
    for u in range(1, 50):
        a = (a0 * pow(u, 2, p)) % p
        b = (b0 * pow(u, 3, p)) % p
        E = Curve(p, a, b)
        ok = True
        for _ in range(12):
            P = E.random_point(rng)
            if E.mul(N_expected, P) is not None:
                ok = False
                break
        if ok:
            return E
    raise RuntimeError("twist not found")


def test_k_step_walk_and_ecdlp(E0: Curve, N: int, r: int, l: int, k: int, rng, dist_map=None):
    """
    Construct a non-backtracking k-step l-isogeny volcano walk E0 -> E1 -> ... -> Ek
    (degree l^k; strictly descending along dist_map when provided), certify the exact
    dual l-isogeny phi_i_hat o phi_i = [l] on every step, and verify full k-step
    bidirectional ECDLP transfer + scaled dual recovery in the prime-order subgroup r.
    """
    assert N % (l * r) == 0 and is_prime(r) and r % l != 0
    P0 = find_point_of_prime_order(E0, N, r, rng)

    curves = [E0]
    phis = []
    duals_iso = []  # (phi_hat, s2, s3) such that iso(phi_hat(phi(X))) == [l]X
    cur_E = E0
    prev_j = None
    p0 = E0.p

    for step in range(k):
        # Collect distinct l-torsion subgroups on cur_E by sampling points of order l
        subgroups = []  # list of (K_gen, K_set)
        for _ in range(300):
            K = find_point_of_prime_order(cur_E, N, l, rng)
            if not any(K in S for _, S in subgroups):
                K_set = {cur_E.mul(i, K) for i in range(l)}
                subgroups.append((K, K_set))
                if len(subgroups) == l + 1:
                    break
        assert len(subgroups) >= 2, f"need >=2 rational {l}-subgroups at step {step}"

        # Choose a non-backtracking (or strictly descending) l-isogeny step
        chosen = None
        for K_gen, K_set in subgroups:
            cand_E, cand_phi = velu_isogeny(cur_E, K_gen, l)
            cand_j = cand_E.j_inv()
            if dist_map is not None:
                if dist_map.get(cand_j) == dist_map[cur_E.j_inv()] + 1:
                    chosen = (K_gen, K_set, cand_E, cand_phi)
                    break
            elif cand_j != prev_j:
                chosen = (K_gen, K_set, cand_E, cand_phi)
                break
        assert chosen is not None, f"no valid {l}-isogeny step found at step {step}"
        K_gen, K_set, next_E, phi = chosen

        # Build exact dual l-isogeny using any complementary l-torsion subgroup S_gen
        S_gen = next(g for g, _ in subgroups if g not in K_set)
        dual_ker = phi(S_gen)
        assert dual_ker is not None and next_E.mul(l, dual_ker) is None
        cur_E_iso, phi_hat = velu_isogeny(next_E, dual_ker, l)
        assert cur_E_iso.j_inv() == cur_E.j_inv()
        # Find exact Weierstrass isomorphism (x, y) -> (s2*x, s3*y) from cur_E_iso to cur_E
        u2 = (cur_E.b * pow(cur_E_iso.b, p0 - 2, p0) * cur_E_iso.a * pow(cur_E.a, p0 - 2, p0)) % p0
        u = sqrt_mod_p(u2, p0)
        assert u is not None
        P_cur = P0
        for f in phis:
            P_cur = f(P_cur)
        raw = phi_hat(phi(P_cur))
        u2m, u3m = (u * u) % p0, (u * u * u) % p0
        cand_pos = ((raw[0] * u2m) % p0, (raw[1] * u3m) % p0)
        cand_neg = (cand_pos[0], (-cand_pos[1]) % p0)
        lP_cur = cur_E.mul(l, P_cur)
        assert lP_cur in (cand_pos, cand_neg)
        sign_u = u if lP_cur == cand_pos else (-u) % p0
        s2, s3 = (sign_u * sign_u) % p0, (sign_u * sign_u * sign_u) % p0

        def make_dual(f_hat, c2, c3):
            def d(pt):
                q = f_hat(pt)
                return None if q is None else ((q[0] * c2) % p0, (q[1] * c3) % p0)
            return d

        duals_iso.append(make_dual(phi_hat, s2, s3))
        prev_j = cur_E.j_inv()
        curves.append(next_E)
        phis.append(phi)
        cur_E = next_E

    def walk_eval(pt):
        for phi in phis:
            pt = phi(pt)
        return pt

    def dual_walk_eval(pt):
        for d in reversed(duals_iso):
            pt = d(pt)
        return pt

    # Verify full k-step dual composition dual_walk(walk(P0)) == [l^k]P0
    # and scaled inverse [(l^(-1))^k mod r](dual_walk(walk(Q0))) == Q0
    Ek = curves[-1]
    Pk = walk_eval(P0)
    assert Pk is not None and Ek.on_curve(Pk) and Ek.mul(r, Pk) is None
    assert dual_walk_eval(Pk) == E0.mul(l ** k, P0)
    lk_inv = pow(l ** k, r - 2, r)

    for _ in range(5):
        n = rng.randrange(1, r)
        Q0 = E0.mul(n, P0)
        Qk = walk_eval(Q0)
        assert Ek.on_curve(Qk)
        assert Ek.mul(n, Pk) == Qk
        assert dual_walk_eval(Qk) == E0.mul(l ** k, Q0)
        assert E0.mul(lk_inv, dual_walk_eval(Qk)) == Q0
        n_bad = (n % (r - 1)) + 1
        if n_bad == n:
            n_bad = (n_bad % (r - 1)) + 1
        assert Ek.mul(n_bad, Pk) != Qk

    return [C.j_inv() for C in curves]


def main():
    t0 = time.perf_counter()
    rng = random.Random(20261221)

    # ==================================================================
    # 1. Certified D_K = -7 (j = -3375, Aut = {+-1}) prime p = 21696721
    #    t = 9314, v = 72 = 2^3 * 3^2, N = 21687408 = 144 * 150607
    # ==================================================================
    p7 = 21696721
    t7 = 9314
    v7 = 72
    r7 = 150607
    N7 = p7 + 1 - t7
    assert is_prime(p7) and is_prime(r7)
    assert t7 * t7 - 4 * p7 == (v7 * v7) * (-7)
    assert N7 == 144 * r7

    j_crater_7 = (-3375) % p7

    # 1a. Full l = 2 volcano (h = v_2(72) = 3, split crater (-7/2) = +1)
    adj2 = explore_volcano(j_crater_7, 2, p7, rng)
    # Count total degree (with multiplicity) at each vertex
    deg2 = {u: sum(m for _, m in nbrs) for u, nbrs in adj2.items()}
    floor2 = [u for u, d in deg2.items() if d == 1]
    nonfloor2 = [u for u, d in deg2.items() if d == 3]
    # Crater j = -3375 has 2 horizontal self-loops (mult 2 at j_crater_7) + 1 descending
    crater2_self = dict(adj2[j_crater_7]).get(j_crater_7, 0)
    assert crater2_self == 2
    # Exact Kohel vertex counts: c=1, l=2, chi=+1 => level sizes [1, 1, 2, 4], total = 8
    assert len(adj2) == 8
    assert len(floor2) == 4 and len(nonfloor2) == 4
    # Verify exact distance from crater matches height h = 3
    dist2 = {j_crater_7: 0}
    dq = deque([j_crater_7])
    while dq:
        u = dq.popleft()
        for w, _ in adj2[u]:
            if w not in dist2:
                dist2[w] = dist2[u] + 1
                dq.append(w)
    assert max(dist2.values()) == 3
    level_counts_2 = [sum(1 for d in dist2.values() if d == i) for i in range(4)]
    assert level_counts_2 == [1, 1, 2, 4]

    # 1b. Full l = 3 volcano (h = v_3(72) = 2, inert crater (-7/3) = -1)
    adj3 = explore_volcano(j_crater_7, 3, p7, rng)
    deg3 = {u: sum(m for _, m in nbrs) for u, nbrs in adj3.items()}
    floor3 = [u for u, d in deg3.items() if d == 1]
    nonfloor3 = [u for u, d in deg3.items() if d == 4]
    crater3_self = dict(adj3[j_crater_7]).get(j_crater_7, 0)
    assert crater3_self == 0
    # Exact Kohel vertex counts: c=1, l=3, chi=-1 => level sizes [1, 4, 12], total = 17
    assert len(adj3) == 17
    assert len(floor3) == 12 and len(nonfloor3) == 5
    dist3 = {j_crater_7: 0}
    dq = deque([j_crater_7])
    while dq:
        u = dq.popleft()
        for w, _ in adj3[u]:
            if w not in dist3:
                dist3[w] = dist3[u] + 1
                dq.append(w)
    assert max(dist3.values()) == 2
    level_counts_3 = [sum(1 for d in dist3.values() if d == i) for i in range(3)]
    assert level_counts_3 == [1, 4, 12]

    # 1c. Live multi-step Velu walks + dual recovery + ECDLP transport on D_K = -7 curve
    # E_0 : y^2 = x^3 - 35*x - 98 has j = -3375
    E7 = find_curve_twist(p7, -35, -98, N7, rng)
    assert E7.j_inv() == j_crater_7
    walk2_js = test_k_step_walk_and_ecdlp(E7, N7, r7, l=2, k=3, rng=rng, dist_map=dist2)
    walk3_js = test_k_step_walk_and_ecdlp(E7, N7, r7, l=3, k=2, rng=rng, dist_map=dist3)
    assert [dist2[j] for j in walk2_js] == [0, 1, 2, 3]
    assert [dist3[j] for j in walk3_js] == [0, 1, 2]

    # ==================================================================
    # 2. Certified D_K = -11 (j = -32768, Aut = {+-1}) prime p = 26669371
    #    t = -10328, v = 30 = 2 * 3 * 5 (h_5 = 1), N = 26679700 = 100 * 266797
    # ==================================================================
    p11 = 26669371
    t11 = -10328
    v11 = 30
    r11 = 266797
    N11 = p11 + 1 - t11
    assert is_prime(p11) and is_prime(r11)
    assert t11 * t11 - 4 * p11 == (v11 * v11) * (-11)
    assert N11 == 100 * r11

    # E_11 : y^2 = x^3 - 264*x - 1694 has j = -32768 (crater of height h_5 = 1, (-11/5) = +1)
    E11 = find_curve_twist(p11, -264, -1694, N11, rng)
    j_crater_11 = (-32768) % p11
    assert E11.j_inv() == j_crater_11

    # Enumerate all l + 1 = 6 rational 5-isogenies from crater E11:
    # Kohel theorem predicts 1 + chi = 2 horizontal (j = j_crater_11) and l - chi = 4 descending (floor deg 1)!
    sub5 = []
    for _ in range(400):
        K = find_point_of_prime_order(E11, N11, 5, rng)
        if not any(K in S for _, S in sub5):
            sub5.append((K, {E11.mul(i, K) for i in range(5)}))
            if len(sub5) == 6:
                break
    assert len(sub5) == 6
    l5_horiz = 0
    l5_desc_floor_deg1 = 0
    for K_gen, _ in sub5:
        E_nbr, _ = velu_isogeny(E11, K_gen, 5)
        if E_nbr.j_inv() == j_crater_11:
            l5_horiz += 1
        else:
            # Verify floor curve has unique rational 5-subgroup (Kohel floor degree == 1)
            fsub = []
            for _ in range(40):
                Kf = find_point_of_prime_order(E_nbr, N11, 5, rng)
                if not any(Kf in S for _, S in fsub):
                    fsub.append((Kf, {E_nbr.mul(i, Kf) for i in range(5)}))
            assert len(fsub) == 1
            l5_desc_floor_deg1 += 1
    assert l5_horiz == 2 and l5_desc_floor_deg1 == 4

    # 2-step 5-isogeny walk (horizontal crater step + descending floor step, degree 25)
    # with exact step-by-step dual composition and bidirectional ECDLP transport!
    P11 = find_point_of_prime_order(E11, N11, r11, rng)
    horiz_gens = [K_gen for K_gen, _ in sub5 if velu_isogeny(E11, K_gen, 5)[0].j_inv() == j_crater_11]
    assert len(horiz_gens) == 2
    # Step 1 (horizontal) and its dual (using the other horizontal generator)
    E11_1, phi5_1 = velu_isogeny(E11, horiz_gens[0], 5)
    assert E11_1.j_inv() == j_crater_11
    dual_ker_1 = phi5_1(horiz_gens[1])
    assert dual_ker_1 is not None and E11_1.mul(5, dual_ker_1) is None
    E11_0_iso, phi5_1_hat = velu_isogeny(E11_1, dual_ker_1, 5)
    assert E11_0_iso.j_inv() == j_crater_11
    u2 = (E11.b * pow(E11_0_iso.b, p11 - 2, p11) * E11_0_iso.a * pow(E11.a, p11 - 2, p11)) % p11
    u = sqrt_mod_p(u2, p11)
    assert u is not None
    raw = phi5_1_hat(phi5_1(P11))
    cand_p = ((raw[0] * u * u) % p11, (raw[1] * u * u * u) % p11)
    cand_n = (cand_p[0], (-cand_p[1]) % p11)
    assert E11.mul(5, P11) in (cand_p, cand_n)
    su = u if E11.mul(5, P11) == cand_p else (-u) % p11
    s2_5, s3_5 = (su * su) % p11, (su * su * su) % p11

    # Step 2 (descending from E11_1 to floor): degree 5^2 = 25 total
    sub5_1 = []
    for _ in range(400):
        K = find_point_of_prime_order(E11_1, N11, 5, rng)
        if not any(K in S for _, S in sub5_1):
            sub5_1.append((K, {E11_1.mul(i, K) for i in range(5)}))
            if len(sub5_1) == 6:
                break
    desc_gen_1 = next(K for K, _ in sub5_1 if velu_isogeny(E11_1, K, 5)[0].j_inv() != j_crater_11)
    comp_gen_1 = next(K for K, S in sub5_1 if desc_gen_1 not in S)
    E11_2, phi5_2 = velu_isogeny(E11_1, desc_gen_1, 5)
    E11_1_iso, phi5_2_hat = velu_isogeny(E11_2, phi5_2(comp_gen_1), 5)
    P11_1 = phi5_1(P11)
    u2b = (E11_1.b * pow(E11_1_iso.b, p11 - 2, p11) * E11_1_iso.a * pow(E11_1.a, p11 - 2, p11)) % p11
    ub = sqrt_mod_p(u2b, p11)
    raw2 = phi5_2_hat(phi5_2(P11_1))
    cp2 = ((raw2[0] * ub * ub) % p11, (raw2[1] * ub * ub * ub) % p11)
    cn2 = (cp2[0], (-cp2[1]) % p11)
    assert E11_1.mul(5, P11_1) in (cp2, cn2)
    sub_u = ub if E11_1.mul(5, P11_1) == cp2 else (-ub) % p11
    s2_5b, s3_5b = (sub_u * sub_u) % p11, (sub_u * sub_u * sub_u) % p11

    def walk5(pt):
        return phi5_2(phi5_1(pt))

    def dual_walk5(pt):
        q1 = phi5_2_hat(pt)
        q1 = ((q1[0] * s2_5b) % p11, (q1[1] * s3_5b) % p11)
        q0 = phi5_1_hat(q1)
        return ((q0[0] * s2_5) % p11, (q0[1] * s3_5) % p11)

    P11_2 = walk5(P11)
    assert dual_walk5(P11_2) == E11.mul(25, P11)
    inv25 = pow(25, r11 - 2, r11)
    for _ in range(5):
        n = rng.randrange(1, r11)
        Q0 = E11.mul(n, P11)
        Q2 = walk5(Q0)
        assert E11_2.mul(n, P11_2) == Q2
        assert E11.mul(inv25, dual_walk5(Q2)) == Q0

    elapsed = round(time.perf_counter() - t0, 4)
    result = {
        "all_checks_passed": True,
        "volcano_l2_height": 3,
        "volcano_l2_vertices": len(adj2),
        "volcano_l2_floor_count": len(floor2),
        "volcano_l2_crater_horiz_deg": crater2_self,
        "volcano_l3_height": 2,
        "volcano_l3_vertices": len(adj3),
        "volcano_l3_floor_count": len(floor3),
        "volcano_l3_crater_horiz_deg": crater3_self,
        "volcano_l5_height": 1,
        "volcano_l5_crater_horiz_deg": l5_horiz,
        "volcano_l5_crater_desc_floor_deg1_count": l5_desc_floor_deg1,
        "walk_l2_steps_and_ecdlp_ok": True,
        "walk_l3_steps_and_ecdlp_ok": True,
        "walk_l5_steps_and_ecdlp_ok": True,
        "dual_isogeny_recovery_l2_l3_l5_ok": True,
        "no_sub_sqrt_claim": True,
        "no_wall_clock_claim": True,
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
