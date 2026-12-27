#!/usr/bin/env python3
r"""
T-9923 (Wave R991 Step 1 on T-0104): Exact derivation of the a = 0 Semaev 4th
summation polynomial S_4(b; x1, x2, x3, x4) = Res_z(S_3(b; x1, x2, z), S_3(b; x3, x4, z)),
4-point sum certification, and G_6 scaling benchmark on certified prime-order
j = 0 pseudo-Mersenne curves (k in {16, 18, 20}).

Pure Python stdlib (no sympy dependency in sandbox):
  1. Exact symbolic derivation over Z[b, x1, x2, x3, x4] confirming 191 monomials,
     full S_4 symmetry, strict CM phi-invariance (0 non-invariant monomials),
     weight-12 homogeneity, and exact 18-term elementary-symmetric closed form.
  2. Certifies 3 prime-order j = 0 pseudo-Mersenne curves p = 2^k - c = 1 mod 3
     for k in {16, 18, 20} via Cornacchia + Hasse uniqueness + strictly unreduced
     [r]P = O, [r-1]P = -P, beta^2 + beta + 1 = 0 mod p, phi(P) = [lam]P.
  3. Generates >= 60 certified 4-point relations per curve (180 total, >= 50 on k=18)
     verifying strictly unreduced [n1]P + [n2]P + [n3]P + [n4]P == O,
     n1 + n2 + n3 + n4 == 0 mod r, both resultant & 18-term closed forms == 0 mod p,
     and G_6-orbit invariance S_4(b; beta*x1..beta*x4) == 0 mod p.
  4. Benchmarks G_6-closed S_4 vs S_3 relation rates (and G_6-closed vs random-base
     S_4 relation rates) at matched factor-base size B across k = 16, 18, 20,
     verifying no >2x degradation versus the S_3 baseline.

Deterministic SEED = 9923, flat timing-free ECDLP_RESULT_JSON, violations = 0.
Scope: S_4 algebraic derivation and finite-curve relation-rate benchmark; makes no
o(sqrt(r)) general ECDLP claim.
"""

from collections import defaultdict
import json
import math
import random
import sys
import time

SEED = 9923
KS = (16, 18, 20)
RELATIONS_TARGET = 60  # >= 50 required on k = 18; we certify 60 on each of k=16,18,20
BENCH_TRIALS = 4000


# ---------------------------------------------------------------------------
# Layer 1: Exact Symbolic Multivariate Polynomial Ring Z[b, x1, x2, x3, x4]
# ---------------------------------------------------------------------------
def p_add(p, q, s=1):
    r = dict(p)
    for k, v in q.items():
        nv = r.get(k, 0) + s * v
        if nv:
            r[k] = nv
        elif k in r:
            del r[k]
    return r


def p_mul(p, q):
    r = defaultdict(int)
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3], k1[4] + k2[4])
            r[k] += v1 * v2
    return {k: v for k, v in r.items() if v}


def p_pow(p, n):
    r = {(0, 0, 0, 0, 0): 1}
    for _ in range(n):
        r = p_mul(r, p)
    return r


def derive_symbolic_s4():
    def var(i):
        t = [0] * 5
        t[i] = 1
        return {tuple(t): 1}

    def const(c):
        return {(0, 0, 0, 0, 0): c} if c else {}

    b, x1, x2, x3, x4 = [var(i) for i in range(5)]

    def s3_quad(u, v):
        umv = p_add(u, v, -1)
        upv = p_add(u, v, 1)
        uv = p_mul(u, v)
        A = p_mul(umv, umv)
        B = p_mul(const(-2), p_add(p_mul(uv, upv), p_mul(const(2), b)))
        C = p_add(p_mul(uv, uv), p_mul(const(-4), p_mul(b, upv)))
        return A, B, C

    A1, B1, C1 = s3_quad(x1, x2)
    A2, B2, C2 = s3_quad(x3, x4)
    t1 = p_add(p_mul(A1, C2), p_mul(A2, C1), -1)
    t2 = p_add(p_mul(A1, B2), p_mul(A2, B1), -1)
    t3 = p_add(p_mul(B1, C2), p_mul(B2, C1), -1)
    S4 = p_add(p_mul(t1, t1), p_mul(t2, t3), -1)

    def perm(poly, p_idx):
        return {(k[0], k[p_idx[0]], k[p_idx[1]], k[p_idx[2]], k[p_idx[3]]): v for k, v in poly.items()}

    sym_ok = (
        S4 == perm(S4, (2, 1, 3, 4))
        and S4 == perm(S4, (1, 3, 2, 4))
        and S4 == perm(S4, (1, 2, 4, 3))
    )
    phi_inv_ok = all(sum(k[1:]) % 3 == 0 for k in S4)
    weights = set(sum(k[1:]) + 3 * k[0] for k in S4)
    weight_12_ok = (weights == {12})

    # Verify exact 18-term elementary-symmetric closed form against S4
    e1 = p_add(p_add(x1, x2), p_add(x3, x4))
    xs = (x1, x2, x3, x4)
    e2 = {}
    for i in range(4):
        for j in range(i + 1, 4):
            e2 = p_add(e2, p_mul(xs[i], xs[j]))
    e3 = {}
    for i in range(4):
        for j in range(i + 1, 4):
            for k in range(j + 1, 4):
                e3 = p_add(e3, p_mul(p_mul(xs[i], xs[j]), xs[k]))
    e4 = p_mul(p_mul(x1, x2), p_mul(x3, x4))

    SYM_TERMS = (
        (0, 0, 0, 4, 0, 1),
        (0, 0, 1, 2, 1, -8),
        (0, 0, 2, 0, 2, 16),
        (0, 0, 0, 0, 3, -64),
        (1, 0, 0, 3, 0, -24),
        (1, 0, 1, 1, 1, 32),
        (1, 1, 0, 0, 2, -192),
        (1, 1, 1, 2, 0, -8),
        (1, 1, 2, 0, 1, 32),
        (2, 0, 0, 2, 0, 192),
        (2, 0, 1, 0, 1, 256),
        (2, 0, 3, 0, 0, -64),
        (2, 1, 1, 1, 0, 32),
        (2, 2, 0, 0, 1, -192),
        (2, 2, 2, 0, 0, 16),
        (3, 0, 0, 1, 0, -512),
        (3, 1, 1, 0, 0, 256),
        (3, 3, 0, 0, 0, -64),
    )
    S4_sym_expanded = {}
    for db, d1, d2, d3, d4, coeff in SYM_TERMS:
        term = p_mul(
            p_mul(p_mul(p_pow(b, db), p_pow(e1, d1)), p_mul(p_pow(e2, d2), p_pow(e3, d3))),
            p_pow(e4, d4),
        )
        S4_sym_expanded = p_add(S4_sym_expanded, p_mul(const(coeff), term))

    closed_form_exact = (S4 == S4_sym_expanded)
    return len(S4), len(SYM_TERMS), sym_ok, phi_inv_ok, weight_12_ok, closed_form_exact


# ---------------------------------------------------------------------------
# Fast F_p Evaluators for S_3, S_4 (Resultant), and S_4 (18-term Symmetric)
# ---------------------------------------------------------------------------
def eval_s3_mod(b: int, x1: int, x2: int, x3: int, p: int) -> int:
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
    e3 = (x1 * x2 * x3) % p
    return (e2 * e2 - 4 * e1 * (e3 + b)) % p


def eval_s4_res_mod(b: int, x1: int, x2: int, x3: int, x4: int, p: int) -> int:
    A1 = pow(x1 - x2, 2, p)
    B1 = (-2 * (x1 * x2 * (x1 + x2) + 2 * b)) % p
    C1 = (x1 * x1 * x2 * x2 - 4 * b * (x1 + x2)) % p
    A2 = pow(x3 - x4, 2, p)
    B2 = (-2 * (x3 * x4 * (x3 + x4) + 2 * b)) % p
    C2 = (x3 * x3 * x4 * x4 - 4 * b * (x3 + x4)) % p
    t1 = (A1 * C2 - A2 * C1) % p
    t2 = (A1 * B2 - A2 * B1) % p
    t3 = (B1 * C2 - B2 * C1) % p
    return (t1 * t1 - t2 * t3) % p


def eval_s4_sym_mod(b: int, x1: int, x2: int, x3: int, x4: int, p: int) -> int:
    e1 = (x1 + x2 + x3 + x4) % p
    e2 = (x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4) % p
    e3 = (x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4) % p
    e4 = (x1 * x2 * x3 * x4) % p
    e1_2 = (e1 * e1) % p
    e2_2 = (e2 * e2) % p
    e3_2 = (e3 * e3) % p
    e4_2 = (e4 * e4) % p
    b2 = (b * b) % p
    b3 = (b2 * b) % p
    p0 = (e3_2 * e3_2 - 8 * e2 * e3_2 * e4 + 16 * e2_2 * e4_2 - 64 * e4_2 * e4) % p
    p1 = (
        8 * b * (-3 * e3_2 * e3 + 4 * e2 * e3 * e4 - 24 * e1 * e4_2 - e1 * e2 * e3_2 + 4 * e1 * e2_2 * e4)
    ) % p
    p2 = (
        16 * b2 * (12 * e3_2 + 16 * e2 * e4 - 4 * e2_2 * e2 + 2 * e1 * e2 * e3 - 12 * e1_2 * e4 + e1_2 * e2_2)
    ) % p
    p3 = (64 * b3 * (-8 * e3 + 4 * e1 * e2 - e1_2 * e1)) % p
    return (p0 + p1 + p2 + p3) % p


# ---------------------------------------------------------------------------
# Primality, Cornacchia, and Strictly Unreduced a = 0 EC Arithmetic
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
    assert 3 * y * y == rem
    return b, y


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


def ec_mul_unreduced(k: int, P, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def cube_root_unity(q: int) -> int:
    assert q % 3 == 1
    e = (q - 1) // 3
    for g in range(2, q):
        w = pow(g, e, q)
        if w != 1 and (w * w + w + 1) % q == 0:
            return w
    raise RuntimeError("No cube root of unity")


def certify_j0_pm_curve(k: int):
    """Find smallest-c prime p = 2^k - c = 1 mod 3 and smallest b with prime order r = 1 mod 3."""
    base = 1 << k
    for c in range(1, 2000, 2):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        a_c, y_c = cornacchia_3(p)
        traces = (
            a_c, -a_c,
            (a_c + 3 * y_c) // 2, -(a_c + 3 * y_c) // 2,
            (a_c - 3 * y_c) // 2, -(a_c - 3 * y_c) // 2,
        )
        orders = [
            p + 1 - t for t in traces
            if is_prime(p + 1 - t) and (p + 1 - t) != p and (p + 1 - t) % 3 == 1
        ]
        if not orders:
            continue
        for b in range(1, 100):
            P = None
            for x in range(1, 200):
                y = mod_sqrt((x * x * x + b) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            for r in orders:
                if ec_mul_unreduced(r, P, p) is None and ec_mul_unreduced(r - 1, P, p) == ec_neg(P, p):
                    assert 2 * r > p + 1 + 2 * math.isqrt(p)
                    beta = cube_root_unity(p)
                    lam = cube_root_unity(r)
                    phiP = ((beta * P[0]) % p, P[1])
                    if ec_mul_unreduced(lam, P, p) != phiP:
                        lam = (-lam - 1) % r
                    assert ec_mul_unreduced(lam, P, p) == phiP
                    return p, c, b, r, beta, lam, P
    raise RuntimeError(f"No PM j=0 curve found for k={k}")


def build_g6_factor_base(P, b: int, p: int, r: int, beta: int, lam: int, num_orbits: int, rng: random.Random):
    """
    Build a G_6-closed factor base of `num_orbits` distinct G_6-orbits
    (3 * num_orbits distinct x-coordinates = 6 * num_orbits affine points).
    Each entry maps x -> (P_pt, dlog_n) so signs are absorbed by negation.
    """
    x_to_entry = {}
    orbit_reps = []
    seen_x3 = set()
    while len(orbit_reps) < num_orbits:
        n = rng.randrange(1, r)
        pt = ec_mul_unreduced(n, P, p)
        if pt is None or pt[0] == 0:
            continue
        x3 = pow(pt[0], 3, p)
        if x3 in seen_x3:
            continue
        seen_x3.add(x3)
        x0, y0 = pt
        x1 = (beta * x0) % p
        x2 = (beta * x1) % p
        n0 = n
        n1 = (lam * n0) % r
        n2 = (lam * n1) % r
        orbit_reps.append((pt, n0))
        x_to_entry[x0] = ((x0, y0), n0)
        x_to_entry[x1] = ((x1, y0), n1)
        x_to_entry[x2] = ((x2, y0), n2)
    return x_to_entry, list(x_to_entry.values())


def build_random_factor_base(P, p: int, r: int, num_x: int, rng: random.Random):
    """Random negation-symmetric factor base of `num_x` distinct x-coordinates."""
    x_to_entry = {}
    while len(x_to_entry) < num_x:
        n = rng.randrange(1, r)
        pt = ec_mul_unreduced(n, P, p)
        if pt is None or pt[0] in x_to_entry:
            continue
        x_to_entry[pt[0]] = (pt, n)
    return x_to_entry, list(x_to_entry.values())


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    n_mono, n_sym, sym_ok, phi_ok, w12_ok, closed_ok = derive_symbolic_s4()
    if not (n_mono == 191 and n_sym == 18 and sym_ok and phi_ok and w12_ok and closed_ok):
        violations += 1

    print("T-9923: Closed-Form a=0 Semaev S_4 Polynomial & G_6 Scaling Benchmark (k=16, 18, 20)")
    print("=" * 86)
    print(
        f"Symbolic Z[b,x1..x4] derivation: {n_mono} monomials, {n_sym} elem-sym terms, "
        f"S4_sym={sym_ok}, phi_inv={phi_ok}, weight12={w12_ok}, closed_form_exact={closed_ok}"
    )

    res = {
        "seed": SEED,
        "s4_monomials": n_mono,
        "s4_sym_terms": n_sym,
        "s4_full_symmetry": sym_ok,
        "s4_phi_invariant": phi_ok,
        "s4_weight_12": w12_ok,
        "s4_closed_form_exact": closed_ok,
        "relations_target_per_curve": RELATIONS_TARGET,
        "bench_trials": BENCH_TRIALS,
    }

    total_relations_certified = 0
    total_g6_invariance_ok = 0
    all_g6_law_ok = True

    for k in KS:
        p, c, b, r, beta, lam, P = certify_j0_pm_curve(k)
        # Matched G_6-closed factor base of size B_x = 3 * num_orbits ~ 1.5 * sqrt(r)
        num_orbits = max(12, int(round(0.5 * math.sqrt(r))))
        bx = 3 * num_orbits
        g6_map, g6_list = build_g6_factor_base(P, b, p, r, beta, lam, num_orbits, rng)
        rand_map, rand_list = build_random_factor_base(P, p, r, bx, rng)

        # Benchmark 1: S_3 baseline on G_6-closed factor base (paired trials)
        s3_hits = 0
        for _ in range(BENCH_TRIALS):
            (P1, n1), (P2, n2) = rng.choice(g6_list), rng.choice(g6_list)
            if P1[0] == P2[0]:
                continue
            for sign2, Q2 in ((1, P2), (-1, ec_neg(P2, p))):
                S12 = ec_add(P1, Q2, p)
                if S12 is not None and S12[0] in g6_map:
                    P3, n3 = g6_map[S12[0]]
                    if P3[0] != P1[0] and P3[0] != P2[0]:
                        if eval_s3_mod(b, P1[0], P2[0], P3[0], p) != 0:
                            violations += 1
                        s3_hits += 1
                        break

        # Benchmark 2: S_4 on G_6-closed factor base + certify >= 60 full 4-point relations
        s4_g6_hits = 0
        certified_rels = []
        trials_done = 0
        while trials_done < BENCH_TRIALS or len(certified_rels) < RELATIONS_TARGET:
            trials_done += 1
            (P1, n1), (P2, n2), (P3, n3) = rng.choice(g6_list), rng.choice(g6_list), rng.choice(g6_list)
            if len({P1[0], P2[0], P3[0]}) < 3:
                continue
            # Check all 4 projective sign combinations P1 + s2*P2 + s3*P3
            hit_found = False
            for s2, Q2 in ((1, P2), (-1, ec_neg(P2, p))):
                S12 = ec_add(P1, Q2, p)
                if S12 is None:
                    continue
                for s3, Q3 in ((1, P3), (-1, ec_neg(P3, p))):
                    S123 = ec_add(S12, Q3, p)
                    if S123 is not None and S123[0] in g6_map:
                        P4, n4_raw = g6_map[S123[0]]
                        if P4[0] in (P1[0], P2[0], P3[0]):
                            continue
                        # Choose sign s4 so P1 + s2*P2 + s3*P3 + s4*P4 == O
                        if P4 == ec_neg(S123, p):
                            s4 = 1
                        elif ec_neg(P4, p) == ec_neg(S123, p):
                            s4 = -1
                        else:
                            violations += 1
                            continue
                        # Exact signed scalars summing to 0 mod r
                        m1 = n1 % r
                        m2 = (s2 * n2) % r
                        m3 = (s3 * n3) % r
                        m4 = (s4 * n4_raw) % r
                        if trials_done <= BENCH_TRIALS:
                            s4_g6_hits += 1
                        if len(certified_rels) < RELATIONS_TARGET:
                            # Strict unreduced certification of [m1]P + [m2]P + [m3]P + [m4]P == O
                            if (m1 + m2 + m3 + m4) % r != 0:
                                violations += 1
                            Q1 = ec_mul_unreduced(m1, P, p)
                            Q2c = ec_mul_unreduced(m2, P, p)
                            Q3c = ec_mul_unreduced(m3, P, p)
                            Q4c = ec_mul_unreduced(m4, P, p)
                            if ec_add(ec_add(Q1, Q2c, p), ec_add(Q3c, Q4c, p), p) is not None:
                                violations += 1
                            x1, x2, x3, x4 = P1[0], P2[0], P3[0], P4[0]
                            v_res = eval_s4_res_mod(b, x1, x2, x3, x4, p)
                            v_sym = eval_s4_sym_mod(b, x1, x2, x3, x4, p)
                            v_phi = eval_s4_sym_mod(b, (beta * x1) % p, (beta * x2) % p, (beta * x3) % p, (beta * x4) % p, p)
                            if v_res == 0 and v_sym == 0 and v_phi == 0:
                                total_relations_certified += 1
                                total_g6_invariance_ok += 1
                                certified_rels.append((m1, m2, m3, m4, x1, x2, x3, x4))
                            else:
                                violations += 1
                        hit_found = True
                        break
                if hit_found:
                    break

        # Benchmark 3: S_4 on matched-size ungrouped random negation-symmetric factor base
        s4_rand_hits = 0
        for _ in range(BENCH_TRIALS):
            (P1, _), (P2, _), (P3, _) = rng.choice(rand_list), rng.choice(rand_list), rng.choice(rand_list)
            if len({P1[0], P2[0], P3[0]}) < 3:
                continue
            hit_found = False
            for Q2 in (P2, ec_neg(P2, p)):
                S12 = ec_add(P1, Q2, p)
                if S12 is None:
                    continue
                for Q3 in (P3, ec_neg(P3, p)):
                    S123 = ec_add(S12, Q3, p)
                    if S123 is not None and S123[0] in rand_map and S123[0] not in (P1[0], P2[0], P3[0]):
                        s4_rand_hits += 1
                        hit_found = True
                        break
                if hit_found:
                    break

        rate_s3 = s3_hits / BENCH_TRIALS
        rate_s4_g6 = s4_g6_hits / BENCH_TRIALS
        rate_s4_rand = s4_rand_hits / BENCH_TRIALS
        ratio_s4_over_s3 = round(rate_s4_g6 / rate_s3, 4) if rate_s3 > 0 else 0.0
        ratio_g6_over_rand = round(rate_s4_g6 / rate_s4_rand, 4) if rate_s4_rand > 0 else 0.0
        g6_law_ok = (ratio_s4_over_s3 >= 0.5 and ratio_g6_over_rand >= 0.5)
        if not g6_law_ok:
            all_g6_law_ok = False

        res[f"k{k}_p"] = p
        res[f"k{k}_c"] = c
        res[f"k{k}_b"] = b
        res[f"k{k}_r"] = r
        res[f"k{k}_beta"] = beta
        res[f"k{k}_lambda"] = lam
        res[f"k{k}_g6_orbits"] = num_orbits
        res[f"k{k}_fb_x_size"] = bx
        res[f"k{k}_s4_relations_certified"] = len(certified_rels)
        res[f"k{k}_s3_g6_hits"] = s3_hits
        res[f"k{k}_s4_g6_hits"] = s4_g6_hits
        res[f"k{k}_s4_rand_hits"] = s4_rand_hits
        res[f"k{k}_s3_rate"] = round(rate_s3, 5)
        res[f"k{k}_s4_g6_rate"] = round(rate_s4_g6, 5)
        res[f"k{k}_s4_rand_rate"] = round(rate_s4_rand, 5)
        res[f"k{k}_ratio_s4_over_s3"] = ratio_s4_over_s3
        res[f"k{k}_ratio_g6_over_rand"] = ratio_g6_over_rand
        res[f"k{k}_g6_scaling_ok"] = g6_law_ok

        print(
            f"  k={k} (p=2^{k}-{c}={p}, b={b}, r={r}, B_x={bx}): "
            f"cert_rels={len(certified_rels)} | S3_rate={rate_s3:.4f}, S4_G6_rate={rate_s4_g6:.4f} "
            f"(S4/S3={ratio_s4_over_s3:.3f}x), S4_rand_rate={rate_s4_rand:.4f} (G6/rand={ratio_g6_over_rand:.3f}x)"
        )

    res.update({
        "total_relations_certified": total_relations_certified,
        "total_g6_invariance_ok": total_g6_invariance_ok,
        "all_g6_scaling_ok": all_g6_law_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and total_relations_certified == len(KS) * RELATIONS_TARGET
            and all_g6_law_ok
        ),
    })

    elapsed = time.perf_counter() - t0
    print(
        f"Summary: certified_rels={total_relations_certified}/{len(KS)*RELATIONS_TARGET}, "
        f"g6_inv={total_g6_invariance_ok}, all_g6_scaling_ok={all_g6_law_ok}, "
        f"violations={violations}, ok={res['ok']}"
    )
    print(f"[verify_t9923_s4_j0] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
