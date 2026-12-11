#!/usr/bin/env python3
"""
T-0607: Measure additive energy E(A) and doubling constant |A+A|/|A| of
G_6-closed subsets on synthetic prime-order j = 0 curves (14 to 20 bits).

Compares four size-matched G_6-closed subset families of identical cardinality |A| = 6K:
  1. bounded_x3   : first K valid G_6-orbits with smallest t = x^3 in [1, B]
  2. bounded_x_g6 : first K distinct G_6-orbits with smallest x in [1, B']
  3. low_hw       : first K distinct G_6-orbits of lowest-Hamming-weight multiples [n]P (positive control)
  4. glv_ball     : first K distinct G_6-orbits of smallest Eisenstein norm N(u+v*omega) (positive control)
against 60 Monte Carlo uniform random G_6-closed subsets of identical size |A| = 6K per curve.

Pure Python 3 (stdlib only), completely deterministic.
"""

import json
import math
import random
from collections import Counter


# ---------------------------------------------------------------------------
# Number Theory & Elliptic Curve Primitives (j = 0, y^2 = x^3 + b over F_p)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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


def mod_sqrt(a: int, p: int):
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
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def mod_cbrt(a: int, p: int):
    """Find a cube root of a mod prime p == 1 (mod 3), or None if non-cube."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 3, p) != 1:
        return None
    # Adleman-Manders-Miller / Tonelli-Shanks for r = 3
    q = p - 1
    s = 0
    while q % 3 == 0:
        q //= 3
        s += 1
    if s == 1:
        # p - 1 = 3*q with 3 nmid q
        if q % 3 == 1:
            # 3 * ((2q+1)/3) = 2q + 1 == 1 mod q, wait: need 3*k == 1 mod q
            k = pow(3, -1, q)
            return pow(a, k, p)
        else:
            k = pow(3, -1, q)
            return pow(a, k, p)
    # General s >= 2: find cubic non-residue z
    z = 2
    while pow(z, (p - 1) // 3, p) == 1:
        z += 1
    c = pow(z, q, p)  # order 3^s
    c_prim = pow(c, 3 ** (s - 1), p)  # primitive cube root of unity
    # Write q = 3*m +/- 1
    if q % 3 == 1:
        # a^q has order dividing 3^{s-1}; need alpha such that alpha^3 = a^{3k-1}
        # Specifically let k = (q + 2)//3 so 3k - q = 2 => a^{3k} = a^2 * a^q?
        # Easier: solve 3*e == 1 (mod q) -> e in {1..q-1}. Then (a^e)^3 = a * a^{3e-1}, where q | (3e-1).
        e = pow(3, -1, q)
        r = pow(a, e, p)
        # r^3 / a = a^{3e - 1} has order dividing 3^{s-1}
        h = (pow(r, 3, p) * pow(a, -1, p)) % p
    else:
        e = pow(3, -1, q)
        r = pow(a, e, p)
        h = (pow(r, 3, p) * pow(a, -1, p)) % p
    # Adjust r by powers of c so h becomes 1
    while h != 1:
        # Find order 3^i of h
        i = 0
        tmp = h
        while tmp != 1:
            tmp = pow(tmp, 3, p)
            i += 1
        # h^{3^{i-1}} is c_prim or c_prim^2
        t_val = pow(h, 3 ** (i - 1), p)
        step = pow(c, 3 ** (s - i - 1), p)
        step3 = pow(step, 3, p)
        if t_val == c_prim:
            # Multiply r by step^{-1} (so r^3 multiplies by step3^{-1})
            r = (r * pow(step, -1, p)) % p
            h = (h * pow(step3, -1, p)) % p
        else:
            r = (r * step) % p
            h = (h * step3) % p
    assert pow(r, 3, p) == a
    return r


def primitive_cube_root_of_unity(p: int) -> int:
    assert p % 3 == 1
    z = 2
    while True:
        b = pow(z, (p - 1) // 3, p)
        if b != 1:
            assert (b * b + b + 1) % p == 0
            return b
        z += 1


def cornacchia_j0(p: int):
    assert p > 13 and p % 3 == 1
    s = mod_sqrt(-3, p)
    if s % 2 == 0:
        s = p - s
    limit = math.isqrt(4 * p)
    r0, r1 = 2 * p, s
    while r1 > limit:
        r0, r1 = r1, r0 % r1
    A = r1
    B = math.isqrt((4 * p - A * A) // 3)
    assert A * A + 3 * B * B == 4 * p
    traces = [A, -A, (A + 3 * B) // 2, -(A + 3 * B) // 2, (A - 3 * B) // 2, -(A - 3 * B) // 2]
    return [p + 1 - t for t in traces]


def ec_add_j0(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_j0(k: int, P, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add_j0(res, cur, p)
        cur = ec_add_j0(cur, cur, p)
        k >>= 1
    return res


def random_point_j0(p: int, b: int, rng: random.Random):
    while True:
        x = rng.randrange(1, p)
        y = mod_sqrt((pow(x, 3, p) + b) % p, p)
        if y is not None and y != 0:
            return (x, y)


def exact_order_j0(p: int, b: int, orders: list, rng: random.Random) -> int:
    alive = list(orders)
    for _ in range(12):
        P = random_point_j0(p, b, rng)
        alive = [N for N in alive if ec_mul_j0(N, P, p) is None]
        if len(alive) == 1:
            return alive[0]
    raise RuntimeError("Order disambiguation failed")


def build_bsgs_table(P, r: int, p: int):
    m = math.isqrt(r) + 1
    baby = {}
    cur = None
    for j in range(m):
        baby[cur] = j
        cur = ec_add_j0(cur, P, p)
    neg_mP = ec_mul_j0(r - m, P, p)
    return m, baby, neg_mP


def bsgs_dlog(Q, P, r: int, p: int, table) -> int:
    m, baby, neg_mP = table
    cur = Q
    for i in range(m + 1):
        if cur in baby:
            ans = (i * m + baby[cur]) % r
            assert ec_mul_j0(ans, P, p) == Q
            return ans
        cur = ec_add_j0(cur, neg_mP, p)
    raise RuntimeError("BSGS failed")


# ---------------------------------------------------------------------------
# Exact Additive Energy & Doubling Constant (Both Direct-EC and Orbit-Compressed)
# ---------------------------------------------------------------------------

def energy_and_sumset_direct_ec(U_pts: list, beta: int, p: int):
    """
    Exact direct elliptic-curve computation of E(A) and |A+A| for A = G_6 * U_pts,
    using G_6-orbit compression directly on curve points via canonical x^3 invariant!
    """
    K = len(U_pts)
    beta2 = (beta * beta) % p
    A_pts = []
    for (x, y) in U_pts:
        bx = (beta * x) % p
        b2x = (beta2 * x) % p
        ny = (-y) % p
        A_pts.extend([(x, y), (x, ny), (bx, y), (bx, ny), (b2x, y), (b2x, ny)])
    assert len(A_pts) == 6 * K

    # Count sums u + v (u in U_pts, v in A_pts) grouped by G_6-orbit (identified by x^3 mod p!)
    # Wait: every non-identity G_6-orbit on E(F_p) (prime order r > 3) has a UNIQUE x^3 mod p!
    orb_counts = Counter()
    zero_count = 0
    for u in U_pts:
        for v in A_pts:
            S = ec_add_j0(u, v, p)
            if S is None:
                zero_count += 1
            else:
                t_val = pow(S[0], 3, p)
                orb_counts[t_val] += 1
    assert zero_count == K
    sumset_size = 1 + 6 * len(orb_counts)
    energy = (6 * K) ** 2 + 6 * sum(c * c for c in orb_counts.values())
    return energy, sumset_size


def energy_and_sumset_naive_full_ec(U_pts: list, beta: int, p: int):
    """
    Completely unoptimized brute-force |A| x |A| elliptic-curve pair-sum check
    (used to verify orbit-compressed formulas on smaller curves).
    """
    beta2 = (beta * beta) % p
    A_pts = []
    for (x, y) in U_pts:
        bx = (beta * x) % p
        b2x = (beta2 * x) % p
        ny = (-y) % p
        A_pts.extend([(x, y), (x, ny), (bx, y), (bx, ny), (b2x, y), (b2x, ny)])
    counts = Counter()
    for a in A_pts:
        for b_pt in A_pts:
            counts[ec_add_j0(a, b_pt, p)] += 1
    return sum(c * c for c in counts.values()), len(counts)


def energy_and_sumset_dlog_orbits(U_logs: list, lam: int, r: int):
    """
    Exact orbit-compressed additive energy E(A) and |A+A| in Z/rZ for A = G_6 * U_logs,
    where G_6 = {+-1, +-lam, +-lam^2} mod r.
    """
    K = len(U_logs)
    lam2 = (lam * lam) % r
    A_logs = []
    for s in U_logs:
        ls = (lam * s) % r
        l2s = (lam2 * s) % r
        A_logs.extend([s, r - s, ls, r - ls, l2s, r - l2s])

    orb_counts = Counter()
    zero_count = 0
    for u in U_logs:
        for v in A_logs:
            s = u + v
            if s >= r:
                s -= r
            if s == 0:
                zero_count += 1
            else:
                # Canonical representative of G_6-orbit of s in Z/rZ: min of 6 values
                ns = r - s
                ls = (lam * s) % r
                nls = r - ls
                l2s = (lam2 * s) % r
                nl2s = r - l2s
                m1 = s if s < ns else ns
                m2 = ls if ls < nls else nls
                m3 = l2s if l2s < nl2s else nl2s
                canon = m1 if m1 < m2 else m2
                if m3 < canon:
                    canon = m3
                orb_counts[canon] += 1
    assert zero_count == K
    sumset_size = 1 + 6 * len(orb_counts)
    energy = (6 * K) ** 2 + 6 * sum(c * c for c in orb_counts.values())
    return energy, sumset_size


def canonical_orbit_log(s: int, lam: int, lam2: int, r: int) -> int:
    s %= r
    if s == 0:
        return 0
    ns = r - s
    ls = (lam * s) % r
    nls = r - ls
    l2s = (lam2 * s) % r
    nl2s = r - l2s
    return min(s, ns, ls, nls, l2s, nl2s)


# ---------------------------------------------------------------------------
# Subset Constructions (All Strictly G_6-Closed, Size |A| = 6K)
# ---------------------------------------------------------------------------

def construct_bounded_x3_orbits(p: int, b: int, K: int) -> list:
    """First K valid G_6-orbits with smallest t = x^3 in {1, 2, ..., B}."""
    U_pts = []
    t = 1
    while len(U_pts) < K:
        y = mod_sqrt((t + b) % p, p)
        if y is not None and y != 0:
            x = mod_cbrt(t, p)
            if x is not None and x != 0:
                assert (pow(x, 3, p) - t) % p == 0
                assert (y * y - (pow(x, 3, p) + b)) % p == 0
                U_pts.append((x, y))
        t += 1
    return U_pts


def construct_bounded_x_g6_orbits(p: int, b: int, K: int) -> list:
    """First K distinct G_6-orbits encountered by scanning x = 1, 2, ..."""
    U_pts = []
    seen_t = set()
    x = 1
    while len(U_pts) < K:
        t = pow(x, 3, p)
        if t not in seen_t:
            y = mod_sqrt((t + b) % p, p)
            if y is not None and y != 0:
                seen_t.add(t)
                U_pts.append((x, y))
        x += 1
    return U_pts


def construct_low_hw_orbits(K: int, lam: int, r: int) -> list:
    """First K distinct G_6-orbits of lowest-Hamming-weight positive scalars n < r."""
    lam2 = (lam * lam) % r
    blen = r.bit_length()
    seen = set()
    U_logs = []
    # Weight 1: 2^i
    for i in range(blen):
        n = 1 << i
        if 0 < n < r:
            c = canonical_orbit_log(n, lam, lam2, r)
            if c not in seen:
                seen.add(c)
                U_logs.append(c)
                if len(U_logs) == K:
                    return U_logs
    # Weight 2: 2^i + 2^j (i < j)
    for j in range(1, blen):
        for i in range(j):
            n = (1 << j) + (1 << i)
            if 0 < n < r:
                c = canonical_orbit_log(n, lam, lam2, r)
                if c not in seen:
                    seen.add(c)
                    U_logs.append(c)
                    if len(U_logs) == K:
                        return U_logs
    # Weight 3 if still needed
    for k in range(2, blen):
        for j in range(1, k):
            for i in range(j):
                n = (1 << k) + (1 << j) + (1 << i)
                if 0 < n < r:
                    c = canonical_orbit_log(n, lam, lam2, r)
                    if c not in seen:
                        seen.add(c)
                        U_logs.append(c)
                        if len(U_logs) == K:
                            return U_logs
    raise RuntimeError("Not enough low-HW orbits")


def construct_glv_ball_orbits(K: int, lam: int, r: int) -> list:
    """First K distinct G_6-orbits of smallest Eisenstein norm N(u + v*omega) = u^2 - uv + v^2."""
    lam2 = (lam * lam) % r
    R = math.isqrt(4 * K) + 6
    cands = []
    for u in range(-R, R + 1):
        for v in range(-R, R + 1):
            norm = u * u - u * v + v * v
            if norm > 0:
                cands.append((norm, u, v))
    cands.sort()
    seen = set()
    U_logs = []
    for _, u, v in cands:
        n = (u + v * lam) % r
        if n == 0:
            continue
        c = canonical_orbit_log(n, lam, lam2, r)
        if c not in seen:
            seen.add(c)
            U_logs.append(c)
            if len(U_logs) == K:
                return U_logs
    raise RuntimeError("Not enough GLV ball orbits")


def sample_random_g6_orbits(K: int, lam: int, r: int, rng: random.Random) -> list:
    lam2 = (lam * lam) % r
    seen = set()
    U_logs = []
    while len(U_logs) < K:
        s = rng.randrange(1, r)
        c = canonical_orbit_log(s, lam, lam2, r)
        if c not in seen:
            seen.add(c)
            U_logs.append(c)
    return U_logs


# ---------------------------------------------------------------------------
# Curve Generation & Main Experiment
# ---------------------------------------------------------------------------

def generate_prime_order_j0_curves(specs: list, rng: random.Random) -> list:
    """Generate synthetic prime-order j=0 curves y^2 = x^3 + b (p == 1 mod 3) for given (bitlen, K)."""
    curves = []
    used_p = set()
    for bitlen, K in specs:
        lo, hi = (1 << (bitlen - 1)) + 1, (1 << bitlen) - 1
        while True:
            p = rng.randrange(lo, hi, 2)
            if p % 3 != 1 or p in used_p or not is_prime(p):
                continue
            orders = cornacchia_j0(p)
            prime_orders = [N for N in orders if is_prime(N)]
            if not prime_orders:
                continue
            g = 2
            while pow(g, (p - 1) // 2, p) == 1 or pow(g, (p - 1) // 3, p) == 1:
                g += 1
            prime_set = set(prime_orders)
            chosen_b, chosen_r = None, None
            for e in (1, 5):
                s = rng.randrange(1, p)
                b = (pow(s, 6, p) * pow(g, e, p)) % p
                N = exact_order_j0(p, b, orders, rng)
                if N in prime_set:
                    chosen_b, chosen_r = b, N
                    break
            if chosen_b is not None:
                used_p.add(p)
                curves.append((bitlen, p, chosen_b, chosen_r, K))
                break
    return curves


def run_experiment():
    rng = random.Random(2026121107)
    # 10 synthetic prime-order j=0 curves spanning 14 to 20 bits
    curve_specs = [
        (14, 16), (14, 18),
        (15, 22),
        (16, 28), (16, 30),
        (17, 36),
        (18, 44), (18, 48),
        (19, 54),
        (20, 60),
    ]
    n_mc = 60  # 60 Monte Carlo random G_6-closed subsets per curve (600 total)

    curves = generate_prime_order_j0_curves(curve_specs, rng)

    print("=== T-0607: Additive Energy & Doubling Constant of G_6-Closed Subsets on j = 0 Curves ===")
    print(f"Curves: {len(curves)} prime-order j=0 curves (14..20 bits) | Monte Carlo trials/curve: {n_mc}")
    print()

    z_E_x3 = []
    z_D_x3 = []
    ratio_E_x3 = []
    ratio_excess_x3 = []

    z_E_x = []
    z_D_x = []
    ratio_E_x = []

    ratio_E_hw = []
    z_E_hw = []
    doubling_hw = []
    ratio_E_glv = []
    doubling_glv = []
    doubling_rand_means = []
    doubling_x3_vals = []

    naive_ec_crosschecks = 0
    direct_ec_crosschecks = 0

    for idx, (bitlen, p, b, r, K) in enumerate(curves):
        A_size = 6 * K
        E_triv = 3 * A_size * A_size - 3 * A_size

        beta = primitive_cube_root_of_unity(p)
        P = random_point_j0(p, b, rng)
        assert ec_mul_j0(r, P, p) is None

        # Find exact eigenvalue lambda of phi(x,y) = (beta*x, y) on <P>
        phi_P = ((beta * P[0]) % p, P[1])
        lam = primitive_cube_root_of_unity(r)
        if ec_mul_j0(lam, P, p) != phi_P:
            lam = (lam * lam) % r
            assert ec_mul_j0(lam, P, p) == phi_P
        assert (lam * lam + lam + 1) % r == 0

        bsgs = build_bsgs_table(P, r, p)

        # 1. Bounded x^3 G_6-closed subset
        U_x3_pts = construct_bounded_x3_orbits(p, b, K)
        U_x3_logs = [bsgs_dlog(pt, P, r, p, bsgs) for pt in U_x3_pts]
        E_x3_dlog, S_x3_dlog = energy_and_sumset_dlog_orbits(U_x3_logs, lam, r)
        # Cross-check against direct EC arithmetic on EVERY curve!
        E_x3_ec, S_x3_ec = energy_and_sumset_direct_ec(U_x3_pts, beta, p)
        assert E_x3_ec == E_x3_dlog and S_x3_ec == S_x3_dlog
        direct_ec_crosschecks += 1
        # Full unoptimized |A| x |A| brute-force EC check on 14-16 bit curves!
        if bitlen <= 16:
            E_naive, S_naive = energy_and_sumset_naive_full_ec(U_x3_pts, beta, p)
            assert E_naive == E_x3_dlog and S_naive == S_x3_dlog
            naive_ec_crosschecks += 1

        # 2. Bounded x G_6-closed subset
        U_x_pts = construct_bounded_x_g6_orbits(p, b, K)
        U_x_logs = [bsgs_dlog(pt, P, r, p, bsgs) for pt in U_x_pts]
        E_x, S_x = energy_and_sumset_dlog_orbits(U_x_logs, lam, r)

        # 3. Positive control: low-Hamming-weight scalar multiples (G_6-closed)
        U_hw_logs = construct_low_hw_orbits(K, lam, r)
        E_hw, S_hw = energy_and_sumset_dlog_orbits(U_hw_logs, lam, r)

        # 4. Positive control: 2D GLV Eisenstein ball (G_6-closed)
        U_glv_logs = construct_glv_ball_orbits(K, lam, r)
        E_glv, S_glv = energy_and_sumset_dlog_orbits(U_glv_logs, lam, r)

        # 5. Monte Carlo baseline: n_mc uniform random G_6-closed subsets of identical size |A|=6K
        mc_E = []
        mc_D = []
        for _ in range(n_mc):
            U_rand = sample_random_g6_orbits(K, lam, r, rng)
            E_r, S_r = energy_and_sumset_dlog_orbits(U_rand, lam, r)
            mc_E.append(E_r)
            mc_D.append(S_r / A_size)

        mean_E = sum(mc_E) / n_mc
        std_E = math.sqrt(sum((v - mean_E) ** 2 for v in mc_E) / (n_mc - 1))
        mean_D = sum(mc_D) / n_mc
        std_D = math.sqrt(sum((v - mean_D) ** 2 for v in mc_D) / (n_mc - 1))

        D_x3 = S_x3_dlog / A_size
        D_x = S_x / A_size
        D_hw = S_hw / A_size
        D_glv = S_glv / A_size

        zx3_E = (E_x3_dlog - mean_E) / std_E
        zx3_D = (D_x3 - mean_D) / std_D
        zx_E = (E_x - mean_E) / std_E
        zx_D = (D_x - mean_D) / std_D

        z_E_x3.append(zx3_E)
        z_D_x3.append(zx3_D)
        ratio_E_x3.append(E_x3_dlog / mean_E)
        ratio_excess_x3.append((E_x3_dlog - E_triv) / (mean_E - E_triv))
        doubling_x3_vals.append(D_x3)
        doubling_rand_means.append(mean_D)

        z_E_x.append(zx_E)
        z_D_x.append(zx_D)
        ratio_E_x.append(E_x / mean_E)

        ratio_E_hw.append(E_hw / mean_E)
        z_E_hw.append((E_hw - mean_E) / std_E)
        doubling_hw.append(D_hw)
        ratio_E_glv.append(E_glv / mean_E)
        doubling_glv.append(D_glv)

        print(
            f"[{idx+1:2d}] {bitlen}b p={p:7d} r={r:7d} |A|={A_size:3d} | "
            f"x^3: E={E_x3_dlog:7d} (z={zx3_E:+5.2f}, D={D_x3:6.2f}) | "
            f"x: z={zx_E:+5.2f} | "
            f"MC: E={mean_E:9.1f}+/-{std_E:6.1f} D={mean_D:6.2f} | "
            f"HW: {E_hw/mean_E:5.2f}x (D={D_hw:5.2f}) | "
            f"GLV: {E_glv/mean_E:6.2f}x (D={D_glv:4.2f})"
        )

    # Pooled Stouffer Z-statistics across all 10 curves: Z_stouffer = sum(z_i) / sqrt(n)
    n_c = len(curves)
    stouffer_E_x3 = sum(z_E_x3) / math.sqrt(n_c)
    stouffer_D_x3 = sum(z_D_x3) / math.sqrt(n_c)
    stouffer_E_x = sum(z_E_x) / math.sqrt(n_c)
    stouffer_D_x = sum(z_D_x) / math.sqrt(n_c)

    # Two-sided normal p-value via erfc
    def norm_p2(z):
        return math.erfc(abs(z) / math.sqrt(2.0))

    p_E_x3 = norm_p2(stouffer_E_x3)
    p_D_x3 = norm_p2(stouffer_D_x3)
    p_E_x = norm_p2(stouffer_E_x)
    p_D_x = norm_p2(stouffer_D_x)

    print()
    print("--- Pooled Statistical Summary (10 curves, 600 Monte Carlo random G_6-closed baselines) ---")
    print(f"bounded_x3  : mean E/E_MC = {sum(ratio_E_x3)/n_c:.5f}, mean excess ratio = {sum(ratio_excess_x3)/n_c:.4f}, Stouffer Z(E) = {stouffer_E_x3:+.3f} (p={p_E_x3:.4f}), Stouffer Z(D) = {stouffer_D_x3:+.3f} (p={p_D_x3:.4f})")
    print(f"bounded_x_g6: mean E/E_MC = {sum(ratio_E_x)/n_c:.5f}, Stouffer Z(E) = {stouffer_E_x:+.3f} (p={p_E_x:.4f}), Stouffer Z(D) = {stouffer_D_x:+.3f} (p={p_D_x:.4f})")
    print(f"low_hw ctrl : mean E/E_MC = {sum(ratio_E_hw)/n_c:.2f}x (min={min(ratio_E_hw):.2f}x), mean doubling D = {sum(doubling_hw)/n_c:.2f} (vs MC mean {sum(doubling_rand_means)/n_c:.2f})")
    print(f"glv_ball ctl: mean E/E_MC = {sum(ratio_E_glv)/n_c:.2f}x (min={min(ratio_E_glv):.2f}x), mean doubling D = {sum(doubling_glv)/n_c:.2f} (theoretical hexagonal ball ~ 4.0)")

    result = {
        "ok": True,
        "num_curves": n_c,
        "bit_length_range": [14, 20],
        "mc_trials_per_curve": n_mc,
        "direct_ec_crosschecks": direct_ec_crosschecks,
        "naive_full_ec_crosschecks": naive_ec_crosschecks,
        "bounded_x3_mean_energy_ratio": round(sum(ratio_E_x3) / n_c, 6),
        "bounded_x3_mean_excess_ratio": round(sum(ratio_excess_x3) / n_c, 4),
        "bounded_x3_stouffer_z_energy": round(stouffer_E_x3, 4),
        "bounded_x3_p_energy": round(p_E_x3, 5),
        "bounded_x3_stouffer_z_doubling": round(stouffer_D_x3, 4),
        "bounded_x_g6_stouffer_z_energy": round(stouffer_E_x, 4),
        "bounded_x_g6_p_energy": round(p_E_x, 5),
        "low_hw_min_energy_ratio": round(min(ratio_E_hw), 3),
        "low_hw_min_z_energy": round(min(z_E_hw), 2),
        "glv_ball_min_energy_ratio": round(min(ratio_E_glv), 3),
        "glv_ball_mean_doubling": round(sum(doubling_glv) / n_c, 3),
        "no_coordinate_box_elevation": (p_E_x3 >= 0.05 and p_D_x3 >= 0.05 and p_E_x >= 0.05),
        "positive_controls_strongly_elevated": (min(z_E_hw) > 5.0 and min(ratio_E_glv) > 10.0),
    }
    print("ECDLP_RESULT_JSON:", json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    run_experiment()
