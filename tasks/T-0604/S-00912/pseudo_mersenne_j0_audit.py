#!/usr/bin/env python3
"""
T-0604: Audit pseudo-Mersenne p = 2^k - c structure on j = 0 division polynomials.

Compares matched cohorts of j = 0 curves y^2 = x^3 + b over pseudo-Mersenne primes
p = 2^k - c (small c, p == 1 mod 3) and random primes of matching bit-lengths
k in 20..36:
  - Cohort A (Prime-Order): 34 pseudo-Mersenne vs 34 random-prime prime-order j=0 curves (2 per k)
  - Cohort B (Unconstrained-Order): 34 pseudo-Mersenne vs 34 random-prime random-b j=0 curves (2 per k)
  - Special Mersenne cubic-character audit (e.g. p = 2^31 - 1)

Pure Python 3 (stdlib only), completely deterministic.
"""

import json
import math
import random
from collections import Counter


# ---------------------------------------------------------------------------
# Deterministic Primality, Factorization, Square Roots, Cornacchia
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
    # Deterministic bases for all n < 3.317e24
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


def _pollard_rho_brent(n: int) -> int:
    if n % 2 == 0:
        return 2
    for c in range(1, 200):
        y = 2
        m = 128
        g = 1
        r = 1
        q = 1
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = min(m, r - k)
                for _ in range(lim):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                g = math.gcd(q, n)
                k += lim
            r <<= 1
        if g == n:
            while True:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                if g > 1:
                    break
        if 1 < g < n:
            return g
    raise RuntimeError(f"Pollard rho failed for {n}")


def factor_int(n: int) -> dict:
    """Exact prime factorization of positive integer n."""
    factors = {}
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61):
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
    d = 67
    while d * d <= n and d < 1000:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 2
    stack = [n] if n > 1 else []
    while stack:
        cur = stack.pop()
        if cur == 1:
            continue
        if is_prime(cur):
            factors[cur] = factors.get(cur, 0) + 1
        else:
            f = _pollard_rho_brent(cur)
            stack.append(f)
            stack.append(cur // f)
    return factors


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


def cornacchia_j0(p: int):
    """
    For prime p == 1 (mod 3), compute positive integers (A, B) with A^2 + 3*B^2 = 4*p,
    and return the 6 distinct candidate orders of the sextic twists y^2 = x^3 + b over F_p.
    """
    assert p > 13 and p % 3 == 1
    s = mod_sqrt(-3, p)
    assert s is not None
    if s % 2 == 0:
        s = p - s  # ensure s is odd so s^2 == -3 (mod 4p)
    assert (s * s + 3) % (4 * p) == 0
    limit = math.isqrt(4 * p)
    r0, r1 = 2 * p, s
    while r1 > limit:
        r0, r1 = r1, r0 % r1
    A = r1
    rem = 4 * p - A * A
    assert rem % 3 == 0
    B2 = rem // 3
    B = math.isqrt(B2)
    assert B * B == B2 and A * A + 3 * B * B == 4 * p
    traces = [
        A,
        -A,
        (A + 3 * B) // 2,
        -(A + 3 * B) // 2,
        (A - 3 * B) // 2,
        -(A - 3 * B) // 2,
    ]
    assert len(set(traces)) == 6
    orders = [p + 1 - t for t in traces]
    return A, B, traces, orders


# ---------------------------------------------------------------------------
# Elliptic Curve Arithmetic for j = 0 (y^2 = x^3 + b over F_p)
# ---------------------------------------------------------------------------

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
        x = rng.randrange(p)
        rhs = (pow(x, 3, p) + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None and y != 0:
            return (x, y)


def exact_order_j0(p: int, b: int, candidate_orders: list, rng: random.Random) -> int:
    """Identify the unique exact order of y^2 = x^3 + b mod p among the 6 Cornacchia candidates."""
    alive = list(candidate_orders)
    for _ in range(12):
        P = random_point_j0(p, b, rng)
        alive = [N for N in alive if ec_mul_j0(N, P, p) is None]
        if len(alive) == 1:
            # Extra confirmation with 2 fresh points
            N = alive[0]
            for _ in range(2):
                Q = random_point_j0(p, b, rng)
                assert ec_mul_j0(N, Q, p) is None
            return N
    raise RuntimeError(f"Could not disambiguate order for p={p}, b={b}, alive={alive}")


def find_b_with_prime_order(p: int, orders: list, rng: random.Random):
    """If any of the 6 sextic twists of j=0 over F_p has prime order, find a b achieving it."""
    prime_orders = [N for N in orders if is_prime(N)]
    if not prime_orders:
        return None, None
    # Find a generator g of F_p^* / (F_p^*)^6 (non-square and non-cube)
    # Try small b = 1, 2, 3, ... or random b; for prime order b must be neither square nor cube.
    # Actually 6 sextic twist classes are represented by g^0, g^1, g^2, g^3, g^4, g^5.
    g = 2
    while pow(g, (p - 1) // 2, p) == 1 or pow(g, (p - 1) // 3, p) == 1:
        g += 1
    # Only odd powers not divisible by 3 (i.e. g^1, g^5) are neither square nor cube!
    # Pick random scalar s^6 * g^e so b is a genuine representative without small-b bias.
    prime_set = set(prime_orders)
    for e in (1, 5):
        s = rng.randrange(1, p)
        b = (pow(s, 6, p) * pow(g, e, p)) % p
        N = exact_order_j0(p, b, orders, rng)
        if N in prime_set:
            return b, N
    raise RuntimeError("Prime order existed among twists but neither g^1 nor g^5 hit it!")


# ---------------------------------------------------------------------------
# Polynomial Arithmetic over F_p and Division Polynomials at a = 0
# ---------------------------------------------------------------------------

def poly_trim(a: list, p: int) -> list:
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_sub(a: list, b: list, p: int) -> list:
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % p
    for i in range(len(b)):
        res[i] = (res[i] - b[i]) % p
    return poly_trim(res, p)


def poly_mul(a: list, b: list, p: int) -> list:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res, p)


def poly_scale(a: list, s: int, p: int) -> list:
    s %= p
    if s == 0:
        return []
    return poly_trim([(c * s) % p for c in a], p)


def poly_divmod(a: list, b: list, p: int):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    da, db = len(a) - 1, len(b) - 1
    if da < db:
        return [], a
    inv_lb = pow(b[-1], -1, p)
    q = [0] * (da - db + 1)
    r = list(a)
    for i in range(da - db, -1, -1):
        coef = (r[i + db] * inv_lb) % p
        q[i] = coef
        if coef:
            for j in range(db + 1):
                r[i + j] = (r[i + j] - coef * b[j]) % p
    return poly_trim(q, p), poly_trim(r, p)


def poly_monic(a: list, p: int) -> list:
    a = poly_trim(a, p)
    if not a:
        return []
    inv = pow(a[-1], -1, p)
    return [(c * inv) % p for c in a]


def poly_gcd(a: list, b: list, p: int) -> list:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    return poly_monic(a, p)


def poly_powmod(base: list, exp: int, mod: list, p: int) -> list:
    res = [1]
    b = poly_divmod(base, mod, p)[1]
    while exp > 0:
        if exp & 1:
            res = poly_divmod(poly_mul(res, b, p), mod, p)[1]
        b = poly_divmod(poly_mul(b, b, p), mod, p)[1]
        exp >>= 1
    return res


def poly_deriv(a: list, p: int) -> list:
    if len(a) <= 1:
        return []
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def ddf_degree_profile(f: list, p: int) -> tuple:
    """
    Deterministic distinct-degree factorization of a square-free polynomial f in F_p[x].
    Returns sorted tuple of irreducible factor degrees (with multiplicity).
    """
    f = poly_monic(f, p)
    assert len(poly_gcd(f, poly_deriv(f, p), p)) == 1, "Expected square-free division polynomial"
    degs = []
    h = [0, 1]
    d = 1
    while len(f) - 1 >= 2 * d:
        h = poly_powmod(h, p, f, p)
        g = poly_gcd(poly_sub(h, [0, 1], p), f, p)
        if len(g) > 1:
            cnt = (len(g) - 1) // d
            assert (len(g) - 1) % d == 0
            degs.extend([d] * cnt)
            f, _ = poly_divmod(f, g, p)
            h = poly_divmod(h, f, p)[1]
        d += 1
    if len(f) > 1:
        degs.append(len(f) - 1)
    degs.sort()
    return tuple(degs)


def division_polys_j0_357(p: int, b: int):
    """Compute exact reduced division polynomials psi_3, psi_5, psi_7 for y^2 = x^3 + b mod p."""
    F = [b % p, 0, 0, 1]
    F2_16 = poly_scale(poly_mul(F, F, p), 16, p)
    f = [None] * 8
    f[0] = []
    f[1] = [1]
    f[2] = [1]
    f[3] = poly_trim([0, (12 * b) % p, 0, 0, 3 % p], p)
    f[4] = poly_trim([(-16 * b * b) % p, 0, 0, (40 * b) % p, 0, 0, 2 % p], p)
    for n in range(5, 8):
        if n % 2 == 1:
            m = n // 2
            fm3 = poly_mul(poly_mul(f[m], f[m], p), f[m], p)
            fmp1_3 = poly_mul(poly_mul(f[m + 1], f[m + 1], p), f[m + 1], p)
            t1 = poly_mul(f[m + 2], fm3, p)
            t2 = poly_mul(f[m - 1], fmp1_3, p)
            if m % 2 == 0:
                f[n] = poly_sub(poly_mul(F2_16, t1, p), t2, p)
            else:
                f[n] = poly_sub(t1, poly_mul(F2_16, t2, p), p)
        else:
            m = n // 2
            t1 = poly_mul(f[m + 2], poly_mul(f[m - 1], f[m - 1], p), p)
            t2 = poly_mul(f[m - 2], poly_mul(f[m + 1], f[m + 1], p), p)
            f[n] = poly_mul(f[m], poly_sub(t1, t2, p), p)

    # Structural sanity checks for a = 0:
    # psi_3 = 3*x*(x^3 + 4*b); psi_5 and psi_7 are pure polynomials in x^3!
    assert len(f[3]) - 1 == 4 and f[3][0] == 0 and f[3][2] == 0 and f[3][3] == 0
    assert len(f[5]) - 1 == 12 and all(f[5][i] == 0 for i in range(len(f[5])) if i % 3 != 0)
    assert len(f[7]) - 1 == 24 and all(f[7][i] == 0 for i in range(len(f[7])) if i % 3 != 0)
    return f[3], f[5], f[7]


# ---------------------------------------------------------------------------
# Exact Embedding Degree and Bit-Pattern Statistics
# ---------------------------------------------------------------------------

def exact_embedding_degree(p: int, r: int) -> int:
    """Exact multiplicative order ord_r(p) for prime r not dividing p."""
    assert is_prime(r) and p % r != 0
    fac = factor_int(r - 1)
    e = r - 1
    for q in sorted(fac.keys()):
        while e % q == 0 and pow(p, e // q, r) == 1:
            e //= q
    # Verify exactness
    assert pow(p, e, r) == 1
    for q in factor_int(e).keys():
        assert pow(p, e // q, r) != 1
    return e


def bit_pattern_stats(n: int) -> dict:
    """Hamming weight ratio, NAF weight ratio, and bit-transition rate of |n|."""
    v = abs(n)
    bits = bin(v)[2:]
    blen = len(bits)
    hw = bits.count("1")
    transitions = sum(1 for i in range(blen - 1) if bits[i] != bits[i + 1])
    # Compute NAF nonzero count
    x = v
    naf_nz = 0
    while x > 0:
        if x & 1:
            naf_nz += 1
            if x & 2:
                x += 1
            else:
                x -= 1
        x >>= 1
    return {
        "bitlen": blen,
        "hw_ratio": hw / blen,
        "naf_ratio": naf_nz / blen,
        "transition_rate": transitions / max(1, blen - 1),
    }


def welch_and_perm_test(xs: list, ys: list, n_perm: int = 10000, seed: int = 4242) -> dict:
    """Compute sample means, stds, Welch t-statistic, and deterministic two-sided permutation p-value."""
    nx, ny = len(xs), len(ys)
    mx = sum(xs) / nx
    my = sum(ys) / ny
    vx = sum((v - mx) ** 2 for v in xs) / (nx - 1)
    vy = sum((v - my) ** 2 for v in ys) / (ny - 1)
    se = math.sqrt(vx / nx + vy / ny)
    t_stat = (mx - my) / se if se > 0 else 0.0
    obs_diff = abs(mx - my)

    rng = random.Random(seed)
    pooled = list(xs) + list(ys)
    tot = sum(pooled)
    ge_count = 0
    for _ in range(n_perm):
        rng.shuffle(pooled)
        sx = sum(pooled[:nx])
        diff = abs(sx / nx - (tot - sx) / ny)
        if diff >= obs_diff - 1e-15:
            ge_count += 1
    p_val = (ge_count + 1) / (n_perm + 1)
    return {
        "mean_pm": round(mx, 6),
        "std_pm": round(math.sqrt(vx), 6),
        "mean_rand": round(my, 6),
        "std_rand": round(math.sqrt(vy), 6),
        "welch_t": round(t_stat, 4),
        "perm_p": round(p_val, 5),
    }


# ---------------------------------------------------------------------------
# Cohort Construction & Full Audit
# ---------------------------------------------------------------------------

def analyze_curve(p: int, b: int, N: int, k_bits: int, kind: str, c_val=None) -> dict:
    t = p + 1 - N
    psi3, psi5, psi7 = division_polys_j0_357(p, b)
    prof3 = ddf_degree_profile(psi3, p)
    prof5 = ddf_degree_profile(psi5, p)
    prof7 = ddf_degree_profile(psi7, p)

    # Largest prime factor r of N (equals N itself for prime-order cohort)
    fac_N = factor_int(N)
    r = max(fac_N.keys())
    e = exact_embedding_degree(p, r)

    p_bits = bit_pattern_stats(p)
    t_bits = bit_pattern_stats(t)
    return {
        "kind": kind,
        "k_bits": k_bits,
        "p": p,
        "c": c_val,
        "b": b,
        "N": N,
        "r": r,
        "trace": t,
        "abs_t_over_2sqrtp": abs(t) / (2.0 * math.sqrt(p)),
        "p_hw_ratio": p_bits["hw_ratio"],
        "p_naf_ratio": p_bits["naf_ratio"],
        "t_hw_ratio": t_bits["hw_ratio"],
        "t_naf_ratio": t_bits["naf_ratio"],
        "t_trans_rate": t_bits["transition_rate"],
        "psi3_profile": prof3,
        "psi3_factors": len(prof3),
        "psi5_profile": prof5,
        "psi5_factors": len(prof5),
        "psi7_profile": prof7,
        "psi7_factors": len(prof7),
        "emb_deg": e,
        "emb_ratio": e / (r - 1),
        "emb_log_ratio": math.log2(e) / math.log2(r),
        "two_is_cube": (pow(2, (p - 1) // 3, p) == 1),
    }


def run_audit():
    rng = random.Random(2026121104)
    bit_lengths = list(range(20, 37))  # 17 bit-lengths: 20..36

    # -----------------------------------------------------------------------
    # COHORT A: Prime-Order j=0 curves (2 per bit-length => 34 PM + 34 Rand)
    # -----------------------------------------------------------------------
    pm_po = []
    rand_po = []
    used_p_po = set()

    for k in bit_lengths:
        base = 1 << k
        # Find 2 smallest odd c > 0 with p = 2^k - c prime, p == 1 mod 3, and a prime-order j=0 twist
        found_pm = 0
        c = 1
        while found_pm < 2:
            p = base - c
            if p % 3 == 1 and is_prime(p) and p not in used_p_po:
                _, _, _, orders = cornacchia_j0(p)
                b, N = find_b_with_prime_order(p, orders, rng)
                if b is not None:
                    used_p_po.add(p)
                    pm_po.append(analyze_curve(p, b, N, k, "pseudo_mersenne", c_val=c))
                    found_pm += 1
            c += 2

        # Find 2 random primes of exact bit-length k (p in [2^{k-1}, 2^k - 1], p == 1 mod 3) with prime-order j=0 twist
        found_rand = 0
        lo, hi = (1 << (k - 1)) + 1, (1 << k) - 1
        while found_rand < 2:
            p = rng.randrange(lo, hi, 2)
            if p % 3 != 1 or p in used_p_po or not is_prime(p):
                continue
            _, _, _, orders = cornacchia_j0(p)
            b, N = find_b_with_prime_order(p, orders, rng)
            if b is not None:
                used_p_po.add(p)
                rand_po.append(analyze_curve(p, b, N, k, "random_prime", c_val=None))
                found_rand += 1

    # -----------------------------------------------------------------------
    # COHORT B: Unconstrained-Order j=0 curves (random b in F_p^*, 34 PM + 34 Rand)
    # -----------------------------------------------------------------------
    pm_unc = []
    rand_unc = []
    used_p_unc = set()

    for k in bit_lengths:
        base = 1 << k
        found_pm = 0
        c = 1
        while found_pm < 2:
            p = base - c
            if p % 3 == 1 and is_prime(p) and p not in used_p_unc:
                _, _, _, orders = cornacchia_j0(p)
                b = rng.randrange(1, p)
                N = exact_order_j0(p, b, orders, rng)
                used_p_unc.add(p)
                pm_unc.append(analyze_curve(p, b, N, k, "pseudo_mersenne", c_val=c))
                found_pm += 1
            c += 2

        found_rand = 0
        lo, hi = (1 << (k - 1)) + 1, (1 << k) - 1
        while found_rand < 2:
            p = rng.randrange(lo, hi, 2)
            if p % 3 != 1 or p in used_p_unc or not is_prime(p):
                continue
            _, _, _, orders = cornacchia_j0(p)
            b = rng.randrange(1, p)
            N = exact_order_j0(p, b, orders, rng)
            used_p_unc.add(p)
            rand_unc.append(analyze_curve(p, b, N, k, "random_prime", c_val=None))
            found_rand += 1

    # -----------------------------------------------------------------------
    # SPECIAL EDGE-CASE AUDIT: True Mersenne prime p = 2^31 - 1 (k = 31 == 1 mod 3, c = 1)
    # -----------------------------------------------------------------------
    p_m31 = (1 << 31) - 1
    assert is_prime(p_m31) and p_m31 % 3 == 1
    assert pow(2, (p_m31 - 1) // 3, p_m31) == 1  # 2 is ALWAYS a cubic residue mod 2^31 - 1!
    _, _, _, orders_m31 = cornacchia_j0(p_m31)
    # Test all 6 sextic twist classes over p = 2^31 - 1
    g31 = 2
    while pow(g31, (p_m31 - 1) // 2, p_m31) == 1 or pow(g31, (p_m31 - 1) // 3, p_m31) == 1:
        g31 += 1
    m31_twists = []
    for e_tw in range(6):
        b_tw = pow(g31, e_tw, p_m31)
        N_tw = exact_order_j0(p_m31, b_tw, orders_m31, rng)
        psi3_tw, psi5_tw, psi7_tw = division_polys_j0_357(p_m31, b_tw)
        p3 = ddf_degree_profile(psi3_tw, p_m31)
        p5 = ddf_degree_profile(psi5_tw, p_m31)
        p7 = ddf_degree_profile(psi7_tw, p_m31)
        # For non-cube twists (e_tw % 3 != 0), since 4 = 2^2 is a cube mod p_m31,
        # -4*b_tw is NEVER a cube, so psi_3 ALWAYS has profile (1, 3)!
        if e_tw % 3 != 0:
            assert p3 == (1, 3)
        else:
            assert p3 == (1, 1, 1, 1)
        m31_twists.append({"twist_exp": e_tw, "N": N_tw, "is_prime_order": is_prime(N_tw), "psi3": p3, "psi5": p5, "psi7": p7})

    # -----------------------------------------------------------------------
    # Statistical Comparisons (Cohort A: Prime-Order, Cohort B: Unconstrained)
    # -----------------------------------------------------------------------
    metrics = [
        ("p_hw_ratio (positive control)", "p_hw_ratio"),
        ("p_naf_ratio (positive control)", "p_naf_ratio"),
        ("psi3_factors", "psi3_factors"),
        ("psi5_factors", "psi5_factors"),
        ("psi7_factors", "psi7_factors"),
        ("t_hw_ratio", "t_hw_ratio"),
        ("t_naf_ratio", "t_naf_ratio"),
        ("t_trans_rate", "t_trans_rate"),
        ("abs_t_over_2sqrtp", "abs_t_over_2sqrtp"),
        ("emb_ratio (e/(r-1))", "emb_ratio"),
        ("emb_log_ratio (log e / log r)", "emb_log_ratio"),
    ]

    stats_po = {}
    stats_unc = {}
    for idx_m, (label, key) in enumerate(metrics):
        stats_po[key] = welch_and_perm_test([r[key] for r in pm_po], [r[key] for r in rand_po], seed=1000 + idx_m)
        stats_unc[key] = welch_and_perm_test([r[key] for r in pm_unc], [r[key] for r in rand_unc], seed=2000 + idx_m)

    # Profile distributions
    def profile_dist(rows, key):
        return {str(k): v for k, v in sorted(Counter(r[key] for r in rows).items(), key=lambda kv: (-kv[1], kv[0]))}

    print("=== T-0604: Pseudo-Mersenne vs Random-Prime j=0 Audit (20..36 bits) ===")
    print(f"Cohort A (Prime-Order):        {len(pm_po)} pseudo-Mersenne vs {len(rand_po)} random-prime (max c={max(r['c'] for r in pm_po)})")
    print(f"Cohort B (Unconstrained-Order):{len(pm_unc)} pseudo-Mersenne vs {len(rand_unc)} random-prime (max c={max(r['c'] for r in pm_unc)})")
    print()
    print("--- Cohort A (Prime-Order j=0) Statistical Comparison ---")
    for label, key in metrics:
        s = stats_po[key]
        print(f"  {label:32s}: PM={s['mean_pm']:.4f}+/-{s['std_pm']:.4f} | Rand={s['mean_rand']:.4f}+/-{s['std_rand']:.4f} | t={s['welch_t']:+7.3f} | p={s['perm_p']:.5f}")
    print()
    print("--- Cohort B (Unconstrained-Order j=0) Statistical Comparison ---")
    for label, key in metrics:
        s = stats_unc[key]
        print(f"  {label:32s}: PM={s['mean_pm']:.4f}+/-{s['std_pm']:.4f} | Rand={s['mean_rand']:.4f}+/-{s['std_rand']:.4f} | t={s['welch_t']:+7.3f} | p={s['perm_p']:.5f}")
    print()
    print("--- Cohort A Division Polynomial Factor-Count Histograms ---")
    for m_key in ("psi3_factors", "psi5_factors", "psi7_factors"):
        c_pm = dict(sorted(Counter(r[m_key] for r in pm_po).items()))
        c_rd = dict(sorted(Counter(r[m_key] for r in rand_po).items()))
        print(f"  {m_key}: PM={c_pm} | Rand={c_rd}")
    print()
    print("--- Cohort A Embedding Degree Extremes ---")
    print(f"  PM   min emb_log_ratio={min(r['emb_log_ratio'] for r in pm_po):.4f}, median={sorted(r['emb_log_ratio'] for r in pm_po)[17]:.4f}, min e={min(r['emb_deg'] for r in pm_po)}")
    print(f"  Rand min emb_log_ratio={min(r['emb_log_ratio'] for r in rand_po):.4f}, median={sorted(r['emb_log_ratio'] for r in rand_po)[17]:.4f}, min e={min(r['emb_deg'] for r in rand_po)}")
    print()
    print(f"--- True Mersenne p=2^31-1 Cubic-Character Edge Case (2 is cube: True) ---")
    for tw in m31_twists:
        print(f"  twist g^{tw['twist_exp']}: N={tw['N']} (prime={tw['is_prime_order']}), psi3={tw['psi3']}, psi5={tw['psi5']}, psi7={tw['psi7']}")

    # Check if any algebraic metric (excluding p_hw_ratio / p_naf_ratio) has perm_p < 0.01 in either cohort
    alg_keys = ["psi3_factors", "psi5_factors", "psi7_factors", "t_hw_ratio", "t_naf_ratio", "t_trans_rate", "abs_t_over_2sqrtp", "emb_ratio", "emb_log_ratio"]
    po_min_alg_p = min(stats_po[k]["perm_p"] for k in alg_keys)
    unc_min_alg_p = min(stats_unc[k]["perm_p"] for k in alg_keys)

    result = {
        "ok": True,
        "cohort_a_pm_count": len(pm_po),
        "cohort_a_rand_count": len(rand_po),
        "cohort_b_pm_count": len(pm_unc),
        "cohort_b_rand_count": len(rand_unc),
        "bit_length_range": [20, 36],
        "positive_control_p_hw_detected": (stats_po["p_hw_ratio"]["perm_p"] < 0.001 and stats_unc["p_hw_ratio"]["perm_p"] < 0.001),
        "cohort_a_psi3_mean_pm": stats_po["psi3_factors"]["mean_pm"],
        "cohort_a_psi3_mean_rand": stats_po["psi3_factors"]["mean_rand"],
        "cohort_a_psi5_mean_pm": stats_po["psi5_factors"]["mean_pm"],
        "cohort_a_psi5_mean_rand": stats_po["psi5_factors"]["mean_rand"],
        "cohort_a_psi7_mean_pm": stats_po["psi7_factors"]["mean_pm"],
        "cohort_a_psi7_mean_rand": stats_po["psi7_factors"]["mean_rand"],
        "cohort_a_emb_log_ratio_mean_pm": stats_po["emb_log_ratio"]["mean_pm"],
        "cohort_a_emb_log_ratio_mean_rand": stats_po["emb_log_ratio"]["mean_rand"],
        "cohort_a_min_algebraic_perm_p": po_min_alg_p,
        "cohort_b_min_algebraic_perm_p": unc_min_alg_p,
        "no_significant_anomaly_at_alpha_001": (po_min_alg_p >= 0.01 and unc_min_alg_p >= 0.01),
        "mersenne_2_31_minus_1_two_is_cube_verified": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    run_audit()
