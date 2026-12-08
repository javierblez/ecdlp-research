#!/usr/bin/env python3
r"""
T-0015 Reproducible Hypothesis Test:
Frobenius Trace and Elkies-Prime Splitting Correlation with Semaev S_3 Relation Yield on E/F_p.

Pure Python 3 standard library only, deterministic for fixed --seed.

Key methodological features:
  1. Exact Elkies classification on prime-order curves (r > 23 prime):
     - l = 2 is ALWAYS Atkin on odd-prime-order curves (r = p+1-t odd => X^2-tX+p = X^2+X+1 mod 2).
     - l = 3 is NEVER strictly split on prime-order curves (Kronecker(Delta_pi, 3) = +1 forces 3 | r);
       only ramified (Kronecker = 0, p=1, t=1 mod 3) or Atkin (Kronecker = -1).
     - Explicitly tests BOTH:
         (a) N_strict: count of strictly split Elkies primes l in {5,7,11,13,17,19,23}
             with Kronecker(Delta_pi, l) = +1 (primary predictor),
         (b) N_nonneg: count of primes l in {3,5,7,11,13,17,19,23} with Kronecker >= 0
             (any F_p-rational l-isogeny, including ramified l=3),
         (c) |t|/(2*sqrt(p)): normalized Frobenius trace magnitude,
       on BOTH all curves AND the provably squarefree-conductor subset (l^2 !| Delta_pi for l<=23,
       where Kronecker(Delta_pi, l) determines Phi_l(j, Y) splitting with zero volcano ambiguity).
  2. Direct algebraic verification on 60 curves:
     - Exact Phi_2(j, Y) root count (= 0 on every prime-order curve),
     - Exact Phi_3(j, Y) root count matching Kronecker(Delta_pi, 3) (when 9 !| Delta_pi),
     - Exact psi_5(x) Frobenius-eigenspace F_p-rational 5-isogeny count matching Kronecker(Delta_pi, 5),
     - Brute-force EC cross-check of Montgomery-batched full-group S_3 coverage + 500 exact S_3=0 checks.
  3. Exact zero-target-sampling-noise S_3 coverage de-confounded by the exact closed-form random
     negation-symmetric expectation 1 - C(N-K, K)/C(N, K) (N = (r-1)/2, K = round(0.75*sqrt(r))).
  4. Two complementary statistical designs with transparent inferential scope:
     - Design A (Primary, genuinely i.i.d. across primes): N = 3,200 independent draws (p_i, E_i)
       sampling p_i WITH REPLACEMENT from Primes[3501, 16384] and E_i uniformly among prime-order
       curves over p_i. Reports Pearson r, Monte Carlo permutation p-value (5,000 shuffles,
       conditional on observed marginals), nonparametric percentile bootstrap 95%/90% CIs (2,000
       resamples), approximate asymptotic Fisher-z 95% CI and TOST at fixed margin |rho| < 0.10,
       Spearman rho, Welch high-vs-low test, and a synthetic positive-control power check (rho=+0.10).
     - Design B (Within-prime sensitivity): B = 40 fixed primes from a disjoint interval [16385, 22000]
       with m = 40 independent curves per prime (1,600 curves), analyzed via per-prime Fisher-z
       meta-analysis (approximate inverse-variance weights m-3 = 37, total weight 1,480), conservative
       cluster-robust t_{39} SE across the 40 primes, prime-level cluster bootstrap (2,000 resamples),
       Cochran's Q homogeneity statistic, and conditional within-prime block permutation (5,000 shuffles).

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


# Polynomial arithmetic over F_p for exact Phi_2, Phi_3, and psi_5 verification
def poly_trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_add(a, b, p: int):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % p
    for i in range(len(b)):
        res[i] = (res[i] + b[i]) % p
    return poly_trim(res)


def poly_sub(a, b, p: int):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % p
    for i in range(len(b)):
        res[i] = (res[i] - b[i]) % p
    return poly_trim(res)


def poly_mul(a, b, p: int):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            res[i + j] = (res[i + j] + ca * cb) % p
    return poly_trim(res)


def poly_mod(f, g, p: int):
    f = poly_trim(f[:])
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
    return poly_mod(poly_mul(a, b, p), mod, p)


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


def count_fp_roots(f, p: int) -> int:
    """Count distinct F_p-rational roots of polynomial f(x) via deg gcd(f, x^p - x)."""
    f = poly_trim([c % p for c in f])
    if len(f) <= 1:
        return 0
    xp = poly_pow_mod([0, 1], p, f, p)
    g = poly_gcd(f, poly_sub(xp, [0, 1], p), p)
    return max(0, len(g) - 1)


def phi2_poly_in_Y(j: int, p: int):
    """Exact classical modular polynomial Phi_2(j, Y) mod p as polynomial in Y."""
    j2 = (j * j) % p
    j3 = (j2 * j) % p
    c0 = (j3 - 162000 * j2 + 8748000000 * j - 157464000000000) % p
    c1 = (1488 * j2 + 40773375 * j + 8748000000) % p
    c2 = (-j2 + 1488 * j - 162000) % p
    c3 = 1
    return [c0, c1, c2, c3]


def phi3_poly_in_Y(j: int, p: int):
    """Exact classical modular polynomial Phi_3(j, Y) mod p as polynomial in Y."""
    j2 = (j * j) % p
    j3 = (j2 * j) % p
    j4 = (j3 * j) % p
    c0 = (j4 + 36864000 * j3 + 452984832000000 * j2 + 1855425871872000000000 * j) % p
    c1 = (-1069956 * j3 + 8900222976000 * j2 - 770845966336000000 * j + 1855425871872000000000) % p
    c2 = (2232 * j3 + 2587918086 * j2 + 8900222976000 * j + 452984832000000) % p
    c3 = (-j3 + 2232 * j2 - 1069956 * j + 36864000) % p
    c4 = 1
    return [c0, c1, c2, c3, c4]


def psi5_poly(a: int, b: int, p: int):
    """Exact 5-division polynomial psi_5(x) of degree 12 for y^2 = x^3 + a*x + b over F_p."""
    # Standard recurrence: psi_1=1, psi_2_bar=1, psi_3=3x^4+6ax^2+12bx-a^2,
    # psi_4_bar = 2x^6 + 10ax^4 + 40bx^3 - 10a^2x^2 - 8abx - 2a^3 - 16b^2,
    # psi_5 = psi_4_bar * psi_2^3 - psi_3^3 * psi_1? Wait: psi_5 = psi_4*psi_2^3 - psi_3^3*psi_1
    # where psi_2 = 2y => psi_2^2 = 4(x^3+ax+b), psi_4 = 2y * psi_4_bar => psi_4*psi_2^3 = 16(x^3+ax+b)^2 * psi_4_bar!
    psi3 = [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p]
    psi4_bar = [
        (-2 * pow(a, 3, p) - 16 * pow(b, 2, p)) % p,
        (-8 * a * b) % p,
        (-10 * a * a) % p,
        (40 * b) % p,
        (10 * a) % p,
        0,
        2 % p,
    ]
    f_rhs = [b % p, a % p, 0, 1]
    f2 = poly_mul(f_rhs, f_rhs, p)
    t1 = poly_mul([(16 * c) % p for c in f2], psi4_bar, p)
    t2 = poly_mul(poly_mul(psi3, psi3, p), psi3, p)
    return poly_sub(t1, t2, p)


def count_fp_rational_5_isogenies(a: int, b: int, p: int) -> int:
    """
    Exact count of F_p-rational 5-isogenies on E(F_p) via Frobenius eigenspaces in psi_5(x):
    On E[5], lambda in F_5^* satisfies lambda = +/-1 (x^p = x) or lambda = +/-2 (x^p = x([2]P)).
    Each cyclic order-5 subgroup contributes 2 distinct x-coordinates.
    """
    psi5 = psi5_poly(a, b, p)
    xp = poly_pow_mod([0, 1], p, psi5, p)
    g1 = poly_gcd(psi5, poly_sub(xp, [0, 1], p), p)
    # x([2]P) = (x^4 - 2ax^2 - 8bx + a^2) / (4(x^3 + ax + b))
    num2 = [(a * a) % p, (-8 * b) % p, (-2 * a) % p, 0, 1]
    den2 = [(4 * b) % p, (4 * a) % p, 0, 4 % p]
    expr2 = poly_sub(poly_mul_mod(den2, xp, psi5, p), poly_mod(num2, psi5, p), p)
    g2 = poly_gcd(psi5, expr2, p)
    deg_sum = max(0, len(g1) - 1) + max(0, len(g2) - 1)
    assert deg_sum % 2 == 0
    return deg_sum // 2


# ---------------------------------------------------------------------------
# Fast Prime-Order Curve Generator & Montgomery-Batched Exact S_3 Coverage
# ---------------------------------------------------------------------------

def hasse_bsgs_prime_order(P, a: int, p: int):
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
    primes = [n for n in found if n != p and n > 23 and is_prime(n)]
    if len(primes) != 1:
        return None
    r = primes[0]
    if ec_mul(r, P, a, p) is not None:
        return None
    return r


def sample_prime_order_curve_over_p(p: int, rng: random.Random):
    """Sample a random non-anomalous prime-order curve E/F_p (r > 23 prime, r != p)."""
    while True:
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        P = None
        for x in range(1, 25):
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None:
            continue
        r = hasse_bsgs_prime_order(P, a, p)
        if r is not None:
            return {"p": p, "a": a, "b": b, "r": r, "t": p + 1 - r}


def build_small_x_fb(a: int, b: int, p: int, K: int):
    half_p = (p - 1) >> 1
    pts = []
    x = 0
    while len(pts) < K and x < p:
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            pts.append((x, y if y <= half_p else p - y))
        x += 1
    return pts


def exact_s3_coverage_batched(F_pts, a: int, p: int, r: int):
    r"""
    Compute 100% EXACT full-group Semaev S_3 coverage |(F+F)\{O}| / (r-1) for a negation-symmetric
    factor base F = +/- F_pts using Montgomery batch inversion (1 modular inverse per curve).
    """
    K = len(F_pts)
    xs = [pt[0] for pt in F_pts]
    ys = [pt[1] for pt in F_pts]

    # Collect denominators: (x_j - x_i) for i < j, and (2*y_i) for doublings
    denoms = []
    for i in range(K):
        xi = xs[i]
        for j in range(i + 1, K):
            denoms.append((xs[j] - xi) % p)
    for i in range(K):
        denoms.append((2 * ys[i]) % p)

    # Montgomery batch inversion
    n_d = len(denoms)
    prefix = [1] * n_d
    acc = 1
    for idx, d in enumerate(denoms):
        prefix[idx] = acc
        acc = (acc * d) % p
    inv_acc = pow(acc, -1, p)
    invs = [0] * n_d
    for idx in range(n_d - 1, -1, -1):
        invs[idx] = (inv_acc * prefix[idx]) % p
        inv_acc = (inv_acc * denoms[idx]) % p

    x_sumset = set()
    pos = 0
    for i in range(K):
        xi, yi = xs[i], ys[i]
        for j in range(i + 1, K):
            inv_dx = invs[pos]
            pos += 1
            xj, yj = xs[j], ys[j]
            s_xy = xi + xj
            lam_p = ((yj - yi) * inv_dx) % p
            lam_m = ((-yj - yi) * inv_dx) % p
            x_sumset.add((lam_p * lam_p - s_xy) % p)
            x_sumset.add((lam_m * lam_m - s_xy) % p)
    for i in range(K):
        inv_2y = invs[pos]
        pos += 1
        xi = xs[i]
        lam = ((3 * xi * xi + a) * inv_2y) % p
        x_sumset.add((lam * lam - 2 * xi) % p)

    return (2.0 * len(x_sumset)) / (r - 1), x_sumset


def exact_s3_coverage_bruteforce(F_pts, a: int, p: int, r: int):
    """Reference brute-force ec_add implementation for cross-checking batched computation."""
    K = len(F_pts)
    x_set = set()
    for i in range(K):
        Pi = F_pts[i]
        Q2 = ec_add(Pi, Pi, a, p)
        if Q2 is not None:
            x_set.add(Q2[0])
        for j in range(i + 1, K):
            Pj = F_pts[j]
            Qp = ec_add(Pi, Pj, a, p)
            Qm = ec_add(Pi, (Pj[0], p - Pj[1]), a, p)
            if Qp is not None:
                x_set.add(Qp[0])
            if Qm is not None:
                x_set.add(Qm[0])
    return (2.0 * len(x_set)) / (r - 1), x_set


def exact_random_sym_expectation(r: int, K: int) -> float:
    r"""
    Exact mean nonzero sumset coverage of a uniformly sampled negation-symmetric subset
    of K canonical pairs in ZMod r (N = (r-1)/2):
        E[|(F+F)\{0}| / (r-1)] = 1 - C(N - K, K) / C(N, K).
    """
    N = (r - 1) >> 1
    if 2 * K > N:
        return 1.0
    # Compute C(N-K, K) / C(N, K) = prod_{i=0}^{K-1} (N - K - i) / (N - i) without huge ints
    ratio = 1.0
    for i in range(K):
        ratio *= (N - K - i) / (N - i)
    return 1.0 - ratio


# ---------------------------------------------------------------------------
# Elkies Classification & Exact Statistical Analysis
# ---------------------------------------------------------------------------

ELKIES_ODD_PRIMES_STRICT = (5, 7, 11, 13, 17, 19, 23)
ELKIES_ODD_PRIMES_ALL = (3, 5, 7, 11, 13, 17, 19, 23)


def analyze_curve(cv: dict):
    p, a, b, r, t = cv["p"], cv["a"], cv["b"], cv["r"], cv["t"]
    K = max(8, int(round(0.75 * math.sqrt(r))))
    F_pts = build_small_x_fb(a, b, p, K)
    cov, _ = exact_s3_coverage_batched(F_pts, a, p, r)
    baseline = exact_random_sym_expectation(r, K)
    delta_y = cov - baseline

    delta_pi = t * t - 4 * p
    n_strict = 0
    n_nonneg = 0
    sqfree_cond = True
    kr_3 = legendre(delta_pi, 3)
    assert kr_3 != 1, "Strict split at l=3 is impossible for prime r > 3!"
    if kr_3 >= 0:
        n_nonneg += 1
    if delta_pi % 9 == 0:
        sqfree_cond = False
    for ell in ELKIES_ODD_PRIMES_STRICT:
        kr = legendre(delta_pi, ell)
        if kr == 1:
            n_strict += 1
            n_nonneg += 1
        elif kr == 0:
            n_nonneg += 1
        if delta_pi % (ell * ell) == 0:
            sqfree_cond = False

    return {
        "p": p, "r": r, "t": t, "K": K,
        "cov": cov, "baseline": baseline, "delta_y": delta_y,
        "n_strict": n_strict, "n_nonneg": n_nonneg,
        "norm_trace": abs(t) / (2.0 * math.sqrt(p)),
        "sqfree_cond": sqfree_cond,
        "delta_pi": delta_pi, "a": a, "b": b, "F_pts": F_pts,
    }


def pearson_r(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return 0.0 if dx == 0.0 or dy == 0.0 else num / (dx * dy)


def rank_array(xs):
    n = len(xs)
    order = sorted(range(n), key=lambda i: xs[i])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and xs[order[j + 1]] == xs[order[i]]:
            j += 1
        avg_r = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg_r
        i = j + 1
    return ranks


def norm_cdf(z: float) -> float:
    return 0.5 * (1.0 + math.erf(z / math.sqrt(2.0)))


def iid_correlation_suite(xs, ys, rng: random.Random, n_perm: int = 10000, n_boot: int = 2000, tost_margin: float = 0.08):
    """
    Correlation analysis for i.i.d. observations (p_i, E_i):
      - Pearson r,
      - Approximate asymptotic Fisher-z 95% CI and TOST at fixed margin |rho| < tost_margin
        (bivariate-normal approximation; complemented by nonparametric tests below),
      - Conditional Monte Carlo two-sided permutation p-value (n_perm shuffles),
      - Nonparametric percentile bootstrap 95% & 90% CIs (n_boot resamples),
      - Spearman rank correlation + Monte Carlo permutation p-value.
    """
    n = len(xs)
    r_obs = pearson_r(xs, ys)
    z_obs = math.atanh(max(-0.999999, min(0.999999, r_obs)))
    se_z = 1.0 / math.sqrt(n - 3)
    ci95_lo = math.tanh(z_obs - 1.959964 * se_z)
    ci95_hi = math.tanh(z_obs + 1.959964 * se_z)

    # Schuirmann TOST on Fisher-z scale for |rho| < tost_margin
    z_m = math.atanh(tost_margin)
    p_upper = norm_cdf((z_obs - z_m) / se_z)      # H0: z >= +z_m
    p_lower = 1.0 - norm_cdf((z_obs + z_m) / se_z)  # H0: z <= -z_m
    p_tost = max(p_upper, p_lower)

    # Fast exact permutation p-value for Pearson r (centered xs fixed; permute ys)
    mx = sum(xs) / n
    my = sum(ys) / n
    xc = [x - mx for x in xs]
    yc = [y - my for y in ys]
    denom = math.sqrt(sum(x * x for x in xc) * sum(y * y for y in yc))
    abs_obs = abs(r_obs) * denom - 1e-15
    y_perm = yc[:]
    ge_cnt = 0
    for _ in range(n_perm):
        rng.shuffle(y_perm)
        dot = sum(a * b for a, b in zip(xc, y_perm))
        if abs(dot) >= abs_obs:
            ge_cnt += 1
    p_perm = (ge_cnt + 1) / (n_perm + 1)

    # Spearman rank correlation + 2,000-permutation p-value
    rx = rank_array(xs)
    ry = rank_array(ys)
    rho_s = pearson_r(rx, ry)
    mrx = sum(rx) / n
    mry = sum(ry) / n
    rxc = [x - mrx for x in rx]
    ryc = [y - mry for y in ry]
    s_denom = math.sqrt(sum(x * x for x in rxc) * sum(y * y for y in ryc))
    s_abs = abs(rho_s) * s_denom - 1e-15
    ry_perm = ryc[:]
    s_ge = 0
    n_sperm = 2000
    for _ in range(n_sperm):
        rng.shuffle(ry_perm)
        if abs(sum(a * b for a, b in zip(rxc, ry_perm))) >= s_abs:
            s_ge += 1
    p_spearman = (s_ge + 1) / (n_sperm + 1)

    # Nonparametric bootstrap (n_boot)
    boot_rs = []
    for _ in range(n_boot):
        sx = sy = sxx = syy = sxy = 0.0
        for _ in range(n):
            idx = rng.randrange(n)
            x = xs[idx]
            y = ys[idx]
            sx += x
            sy += y
            sxx += x * x
            syy += y * y
            sxy += x * y
        vx = sxx - sx * sx / n
        vy = syy - sy * sy / n
        boot_rs.append(0.0 if vx <= 0.0 or vy <= 0.0 else (sxy - sx * sy / n) / math.sqrt(vx * vy))
    boot_rs.sort()
    b95_lo = boot_rs[int(0.025 * n_boot)]
    b95_hi = boot_rs[int(0.975 * n_boot)]
    b90_lo = boot_rs[int(0.05 * n_boot)]
    b90_hi = boot_rs[int(0.95 * n_boot)]

    return {
        "n": n,
        "pearson_r": round(r_obs, 4),
        "r_times_sqrt_n": round(abs(r_obs) * math.sqrt(n), 3),
        "approx_fisher_ci95": [round(ci95_lo, 4), round(ci95_hi, 4)],
        "boot_ci95": [round(b95_lo, 4), round(b95_hi, 4)],
        "boot_ci90": [round(b90_lo, 4), round(b90_hi, 4)],
        "p_perm": round(p_perm, 4),
        "tost_margin": tost_margin,
        "approx_p_tost_fisher": round(p_tost, 6),
        "tost_equiv_boot90": (b90_lo > -tost_margin and b90_hi < tost_margin),
        "spearman_rho": round(rho_s, 4),
        "p_spearman_perm": round(p_spearman, 4),
    }


def welch_high_low_test(xs, ys, thresh: float):
    hi = [y for x, y in zip(xs, ys) if x >= thresh]
    lo = [y for x, y in zip(xs, ys) if x < thresh]
    m_hi = sum(hi) / len(hi)
    m_lo = sum(lo) / len(lo)
    v_hi = sum((y - m_hi) ** 2 for y in hi) / (len(hi) - 1)
    v_lo = sum((y - m_lo) ** 2 for y in lo) / (len(lo) - 1)
    se = math.sqrt(v_hi / len(hi) + v_lo / len(lo))
    diff = m_hi - m_lo
    z_stat = diff / se if se > 0 else 0.0
    p_val = 2.0 * (1.0 - norm_cdf(abs(z_stat)))
    return {
        "threshold": thresh,
        "n_high": len(hi), "n_low": len(lo),
        "mean_high": round(m_hi, 6), "mean_low": round(m_lo, 6),
        "diff_high_minus_low": round(diff, 6),
        "ci95": [round(diff - 1.959964 * se, 6), round(diff + 1.959964 * se, 6)],
        "welch_z": round(z_stat, 3),
        "p_two_sided": round(p_val, 4),
    }


def within_prime_meta_analysis(blocks, key: str, rng: random.Random, n_perm: int = 5000, n_boot: int = 2000, tost_margin: float = 0.10):
    """
    Within-prime meta-analytic sensitivity analysis across B independent fixed primes (m curves/prime):
      1. Per-prime Fisher-z fixed-effects meta-analysis using approximate asymptotic inverse-variance
         weights m - 3 (total weight B*(m - 3) = 925; avoids invalid pooled N - 3 denominator).
      2. Conservative cluster-robust t_{B-1} SE across the B independent primes + Cochran's Q.
      3. Prime-level cluster bootstrap (resampling the B primes with replacement).
      4. Conditional within-prime block permutation test (permuting delta_y strictly within each prime).
    """
    B = len(blocks)
    m = len(blocks[0])
    df_per_prime = m - 3
    df_total = B * df_per_prime

    r_list = []
    z_list = []
    for blk in blocks:
        xs = [row[key] for row in blk]
        ys = [row["delta_y"] for row in blk]
        rb = pearson_r(xs, ys)
        r_list.append(rb)
        z_list.append(math.atanh(max(-0.999999, min(0.999999, rb))))

    z_bar = sum(z_list) / B
    r_meta = math.tanh(z_bar)
    se_fe = 1.0 / math.sqrt(df_total)
    var_cluster = sum((zb - z_bar) ** 2 for zb in z_list) / (B - 1)
    se_cluster = math.sqrt(var_cluster / B)
    cochran_Q = df_per_prime * sum((zb - z_bar) ** 2 for zb in z_list)

    # Exact fixed-effects 95% CI & TOST (valid df = B*(m-3))
    fe_ci95 = [math.tanh(z_bar - 1.959964 * se_fe), math.tanh(z_bar + 1.959964 * se_fe)]
    z_m = math.atanh(tost_margin)
    p_tost_fe = max(norm_cdf((z_bar - z_m) / se_fe), 1.0 - norm_cdf((z_bar + z_m) / se_fe))

    # Conservative cluster-robust t-based CI (t_{0.975, df=39} = 2.0227, t_{0.95, df=39} = 1.6849)
    t_975 = 2.0227 if B == 40 else 2.0639
    t_95 = 1.6849 if B == 40 else 1.7109
    cl_ci95 = [math.tanh(z_bar - t_975 * se_cluster), math.tanh(z_bar + t_975 * se_cluster)]
    cl_ci90 = [math.tanh(z_bar - t_95 * se_cluster), math.tanh(z_bar + t_95 * se_cluster)]

    # Prime-level cluster bootstrap (resampling the B primes)
    boot_rm = []
    for _ in range(n_boot):
        zb_avg = sum(z_list[rng.randrange(B)] for _ in range(B)) / B
        boot_rm.append(math.tanh(zb_avg))
    boot_rm.sort()
    b95 = [boot_rm[int(0.025 * n_boot)], boot_rm[int(0.975 * n_boot)]]
    b90 = [boot_rm[int(0.05 * n_boot)], boot_rm[int(0.95 * n_boot)]]

    # Exact within-prime block permutation test on z_bar (permuting y within each prime block)
    precomp = []
    for blk in blocks:
        xs = [row[key] for row in blk]
        ys = [row["delta_y"] for row in blk]
        mx = sum(xs) / m
        my = sum(ys) / m
        xc = [x - mx for x in xs]
        yc = [y - my for y in ys]
        dn = math.sqrt(sum(x * x for x in xc) * sum(y * y for y in yc))
        precomp.append((xc, yc[:], dn))

    abs_z_obs = abs(z_bar) - 1e-15
    ge_cnt = 0
    for _ in range(n_perm):
        z_sum = 0.0
        for xc, yc, dn in precomp:
            rng.shuffle(yc)
            rp = 0.0 if dn == 0.0 else sum(a * b for a, b in zip(xc, yc)) / dn
            z_sum += math.atanh(max(-0.999999, min(0.999999, rp)))
        if abs(z_sum / B) >= abs_z_obs:
            ge_cnt += 1
    p_block_perm = (ge_cnt + 1) / (n_perm + 1)

    return {
        "B_primes": B, "m_per_prime": m, "total_curves": B * m,
        "total_fe_weight": df_total,
        "r_meta": round(r_meta, 4),
        "se_z_fixed_effects_approx": round(se_fe, 5),
        "se_z_cluster_robust": round(se_cluster, 5),
        "cochran_Q": round(cochran_Q, 2),
        "cochran_df": B - 1,
        "approx_fe_ci95": [round(fe_ci95[0], 4), round(fe_ci95[1], 4)],
        "cluster_t_ci95": [round(cl_ci95[0], 4), round(cl_ci95[1], 4)],
        "cluster_boot_ci95": [round(b95[0], 4), round(b95[1], 4)],
        "cluster_boot_ci90": [round(b90[0], 4), round(b90[1], 4)],
        "p_block_perm_5k": round(p_block_perm, 4),
        "tost_margin": tost_margin,
        "approx_p_tost_fe": round(p_tost_fe, 6),
        "tost_equiv_cluster_t90": (cl_ci90[0] > -tost_margin and cl_ci90[1] < tost_margin),
        "tost_equiv_cluster_boot90": (b90[0] > -tost_margin and b90[1] < tost_margin),
    }


# ---------------------------------------------------------------------------
# Main Experiment Driver
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20260015)
    args = ap.parse_args()
    t0 = time.time()
    rng = random.Random(args.seed)

    # -----------------------------------------------------------------------
    # Design A: N = 3,200 genuinely i.i.d. draws (p_i, E_i) WITH REPLACEMENT
    #           from all primes in [3501, 16384]
    # Design B: B = 40 fixed primes from disjoint [16385, 22000] x m = 40 curves
    # -----------------------------------------------------------------------
    prime_pool_A = [q for q in range(3501, 16384, 2) if is_prime(q)]
    prime_pool_B = [q for q in range(16385, 22000, 2) if is_prime(q)]
    primes_A = [rng.choice(prime_pool_A) for _ in range(3200)]
    rng.shuffle(prime_pool_B)
    primes_B = prime_pool_B[:40]
    assert len(set(primes_A) & set(primes_B)) == 0
    distinct_primes_A = len(set(primes_A))

    rows_A = []
    for p in primes_A:
        cv = sample_prime_order_curve_over_p(p, rng)
        rows_A.append(analyze_curve(cv))

    # -----------------------------------------------------------------------
    # Direct Algebraic Verification on 60 curves from Design A
    # -----------------------------------------------------------------------
    phi2_passed = 0
    phi3_checked = 0
    phi3_passed = 0
    psi5_checked = 0
    psi5_passed = 0
    bf_passed = 0
    s3_checked = 0
    s3_passed = 0

    for idx_v in range(60):
        row = rows_A[idx_v]
        p, a, b, r, delta_pi = row["p"], row["a"], row["b"], row["r"], row["delta_pi"]
        j = j_invariant(a, b, p)
        # 1. Phi_2(j, Y) must have 0 roots on every odd-prime-order curve
        if count_fp_roots(phi2_poly_in_Y(j, p), p) == 0:
            phi2_passed += 1
        # 2. Phi_3(j, Y) root count matches Kronecker(Delta_pi, 3) whenever 9 !| Delta_pi
        if delta_pi % 9 != 0:
            phi3_checked += 1
            r3 = count_fp_roots(phi3_poly_in_Y(j, p), p)
            exp3 = 1 if (delta_pi % 3 == 0) else 0
            if r3 == exp3:
                phi3_passed += 1
        # 3. psi_5(x) Frobenius-eigenspace count matches Kronecker(Delta_pi, 5) whenever 25 !| Delta_pi
        if delta_pi % 25 != 0:
            psi5_checked += 1
            c5 = count_fp_rational_5_isogenies(a, b, p)
            kr5 = legendre(delta_pi, 5)
            exp5 = 2 if kr5 == 1 else (1 if kr5 == 0 else 0)
            if c5 == exp5:
                psi5_passed += 1
        # 4. Cross-check batched S_3 coverage against brute-force ec_add on first 25 curves + S_3=0
        if idx_v < 25:
            F_pts = row["F_pts"]
            cov_bf, x_bf = exact_s3_coverage_bruteforce(F_pts, a, p, r)
            if abs(cov_bf - row["cov"]) < 1e-12:
                bf_passed += 1
            # Verify 20 exact S_3(x1, x2, xR) = 0 identities per curve (= 500 total)
            for k_chk in range(20):
                i1 = rng.randrange(len(F_pts))
                i2 = rng.randrange(len(F_pts))
                while i2 == i1:
                    i2 = rng.randrange(len(F_pts))
                R_pt = ec_add(F_pts[i1], F_pts[i2], a, p)
                if R_pt is not None:
                    s3_checked += 1
                    if semaev_S3(F_pts[i1][0], F_pts[i2][0], R_pt[0], a, b, p) == 0:
                        s3_passed += 1

    # Design A statistical analyses (All N=1,600 and Squarefree-conductor clean subset)
    ys_A = [row["delta_y"] for row in rows_A]
    xs_strict_A = [row["n_strict"] for row in rows_A]
    xs_nonneg_A = [row["n_nonneg"] for row in rows_A]
    xs_trace_A = [row["norm_trace"] for row in rows_A]
    raw_cov_A = [row["cov"] for row in rows_A]

    res_A_strict = iid_correlation_suite(xs_strict_A, ys_A, rng, n_perm=5000, n_boot=2000, tost_margin=0.10)
    res_A_nonneg = iid_correlation_suite(xs_nonneg_A, ys_A, rng, n_perm=5000, n_boot=2000, tost_margin=0.10)
    res_A_trace = iid_correlation_suite(xs_trace_A, ys_A, rng, n_perm=5000, n_boot=2000, tost_margin=0.10)
    res_A_raw_strict = iid_correlation_suite(xs_strict_A, raw_cov_A, rng, n_perm=2000, n_boot=1000, tost_margin=0.10)
    welch_A_strict = welch_high_low_test(xs_strict_A, ys_A, thresh=4.0)

    # Clean squarefree-conductor subset (l^2 !| Delta_pi for all l in {3,5,7,11,13,17,19,23})
    rows_A_sqf = [row for row in rows_A if row["sqfree_cond"]]
    ys_sqf = [row["delta_y"] for row in rows_A_sqf]
    xs_strict_sqf = [row["n_strict"] for row in rows_A_sqf]
    xs_nonneg_sqf = [row["n_nonneg"] for row in rows_A_sqf]
    res_A_sqf_strict = iid_correlation_suite(xs_strict_sqf, ys_sqf, rng, n_perm=5000, n_boot=2000, tost_margin=0.10)
    res_A_sqf_nonneg = iid_correlation_suite(xs_nonneg_sqf, ys_sqf, rng, n_perm=5000, n_boot=2000, tost_margin=0.10)

    # Synthetic positive-control power check (inject exact rho = +0.10 signal into ys_A)
    sd_x = math.sqrt(sum((x - sum(xs_strict_A) / len(xs_strict_A)) ** 2 for x in xs_strict_A) / len(xs_strict_A))
    sd_y = math.sqrt(sum((y - sum(ys_A) / len(ys_A)) ** 2 for y in ys_A) / len(ys_A))
    ys_synth = [y + 0.10 * (sd_y / sd_x) * x for x, y in zip(xs_strict_A, ys_A)]
    power_check = iid_correlation_suite(xs_strict_A, ys_synth, rng, n_perm=2000, n_boot=500, tost_margin=0.10)

    # -----------------------------------------------------------------------
    # Design B: B = 25 Fixed Disjoint Primes x m = 40 Curves/Prime = 1,000 Curves
    # -----------------------------------------------------------------------
    blocks_B = []
    for p in primes_B:
        blk = []
        for _ in range(40):
            cv = sample_prime_order_curve_over_p(p, rng)
            blk.append(analyze_curve(cv))
        blocks_B.append(blk)

    res_B_strict = within_prime_meta_analysis(blocks_B, "n_strict", rng, n_perm=5000, n_boot=2000, tost_margin=0.10)
    res_B_nonneg = within_prime_meta_analysis(blocks_B, "n_nonneg", rng, n_perm=5000, n_boot=2000, tost_margin=0.10)
    res_B_trace = within_prime_meta_analysis(blocks_B, "norm_trace", rng, n_perm=5000, n_boot=2000, tost_margin=0.10)

    # Mean de-confounded residual check (confirming exact random-symmetric baseline accuracy!)
    mean_delta_A = sum(ys_A) / len(ys_A)
    se_delta_A = math.sqrt(sum((y - mean_delta_A) ** 2 for y in ys_A) / (len(ys_A) * (len(ys_A) - 1)))

    elapsed_s = round(time.time() - t0, 2)
    alg_all_ok = (
        phi2_passed == 60
        and phi3_checked > 40 and phi3_passed == phi3_checked
        and psi5_checked > 50 and psi5_passed == psi5_checked
        and bf_passed == 25
        and s3_checked == 500 and s3_passed == 500
    )
    equiv_all_ok = (
        res_A_strict["approx_p_tost_fisher"] < 0.05
        and res_A_strict["tost_equiv_boot90"]
        and res_A_nonneg["approx_p_tost_fisher"] < 0.05
        and res_A_sqf_strict["approx_p_tost_fisher"] < 0.05
        and res_B_strict["approx_p_tost_fe"] < 0.05
        and res_B_strict["tost_equiv_cluster_boot90"]
        and power_check["p_perm"] < 0.005
    )

    summary = {
        "ok": alg_all_ok and equiv_all_ok,
        "design_A_iid_draws": len(rows_A),
        "design_A_distinct_primes_drawn": distinct_primes_A,
        "design_A_sqfree_curves": len(rows_A_sqf),
        "design_B_primes": len(blocks_B),
        "design_B_total_curves": sum(len(b) for b in blocks_B),
        "phi2_zero_roots_verified": f"{phi2_passed}/60",
        "phi3_splitting_verified": f"{phi3_passed}/{phi3_checked}",
        "psi5_eigenspace_verified": f"{psi5_passed}/{psi5_checked}",
        "batched_vs_bruteforce_verified": f"{bf_passed}/25",
        "s3_poly_checks": f"{s3_passed}/{s3_checked}",
        "A_strict_r": res_A_strict["pearson_r"],
        "A_strict_p_perm": res_A_strict["p_perm"],
        "A_strict_approx_p_tost_010": res_A_strict["approx_p_tost_fisher"],
        "A_strict_equiv_boot90_010": res_A_strict["tost_equiv_boot90"],
        "A_nonneg_r": res_A_nonneg["pearson_r"],
        "A_nonneg_p_perm": res_A_nonneg["p_perm"],
        "A_sqfree_strict_r": res_A_sqf_strict["pearson_r"],
        "A_sqfree_approx_p_tost_010": res_A_sqf_strict["approx_p_tost_fisher"],
        "A_trace_r": res_A_trace["pearson_r"],
        "B_strict_r_meta": res_B_strict["r_meta"],
        "B_strict_p_block_perm": res_B_strict["p_block_perm_5k"],
        "B_strict_approx_p_tost_010_fe": res_B_strict["approx_p_tost_fe"],
        "B_strict_equiv_cluster_boot90": res_B_strict["tost_equiv_cluster_boot90"],
        "power_check_injected_010_r": power_check["pearson_r"],
        "elapsed_s": elapsed_s,
    }

    print("=== DETAILED BENCHMARK ===")
    print(json.dumps({
        "algebraic_verification": {
            "phi2_zero_roots": f"{phi2_passed}/60",
            "phi3_matches_kronecker": f"{phi3_passed}/{phi3_checked}",
            "psi5_eigenspace_matches_kronecker": f"{psi5_passed}/{psi5_checked}",
            "batched_vs_bruteforce_s3": f"{bf_passed}/25",
            "s3_poly_zero_checks": f"{s3_passed}/{s3_checked}",
        },
        "design_A_cross_prime_iid": {
            "iid_draws": len(rows_A),
            "distinct_primes_drawn": distinct_primes_A,
            "prime_pool_size": len(prime_pool_A),
            "sqfree_conductor_curves": len(rows_A_sqf),
            "mean_delta_y": round(mean_delta_A, 6),
            "se_delta_y": round(se_delta_A, 6),
            "N_strict_all": res_A_strict,
            "N_nonneg_all": res_A_nonneg,
            "norm_trace_all": res_A_trace,
            "N_strict_raw_cov": res_A_raw_strict,
            "welch_high_vs_low_strict": welch_A_strict,
            "N_strict_sqfree_conductor": res_A_sqf_strict,
            "N_nonneg_sqfree_conductor": res_A_sqf_nonneg,
            "synthetic_power_check_rho_010": power_check,
        },
        "design_B_within_prime_meta": {
            "N_strict": res_B_strict,
            "N_nonneg": res_B_nonneg,
            "norm_trace": res_B_trace,
        },
    }, indent=2))
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
