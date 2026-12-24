#!/usr/bin/env python3
"""
T-7737 (R982): Certified ordinary-curve discriminant census:
fundamental-discriminant degree threshold and GLV boundary.

Pure-stdlib deterministic Python experiment (<90s, fixed seed):
  1. Exhaustive small-prime and deterministic medium-prime exact Legendre-symbol
     point-counting census on ordinary short Weierstrass curves E/F_p:
     y^2 = x^3 + a*x + b. Verifies Hasse |t| <= 2*sqrt(p), exact square-free
     fundamental discriminant decomposition D = t^2 - 4*p = f^2 * D_K,
     the trace-only interval ceil(|D_K|/4) <= d_min <= ceil(|D|/4) across all
     intermediate orders c | f, and exact integer norm enumeration verifying
     min_{b != 0} N_Delta(a, b) = ceil(|Delta|/4) and
     4 * N_Delta(a, b) = (2*a + tau*b)^2 + b^2 * |Delta|.
  2. Concrete certified prime-order subgroup instances (20 curves, >= 12 required),
     each verified by exact Legendre point counting, complete factorization of #E,
     primality of p and r, point P of exact order r with [r]P = O, and Q = [n]P
     matching identically in independent affine and Jacobian arithmetic.
  3. 60 deterministic Hasse-valid ordinary trace pairs (p, t) across 24-32 bits,
     factoring D and N = p + 1 - t via deterministic Miller-Rabin + Pollard rho,
     reporting the fraction with ceil(|D_K|/4) > 2*ceil(log2 r), and cataloging
     the small-discriminant exceptions D_K in {-3, -4, -7, -8, -11, -19} with
     explicit certified prime-field curves and comparisons to the generic bound.
  4. Emits flat, top-level, deterministic, timing-free ECDLP_RESULT_JSON.

Scope: General ordinary elliptic curves over prime fields. Finite-curve
measurements are experimental and cost-threshold comparisons are heuristic;
this work makes NO o(sqrt(r)) ECDLP algorithm claim (even small-D_K GLV
endomorphisms yield at most constant-factor speedups, never o(sqrt(r))).
"""

import hashlib
import json
import math
import random
import statistics
import sys


# ---------------------------------------------------------------------------
# Number theory primitives (pure stdlib: deterministic Miller-Rabin & Pollard rho)
# ---------------------------------------------------------------------------

# Deterministic bases valid for all n < 2^64 (Jaeschke / Sorenson-Webster)
MR_BASES_64 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in MR_BASES_64:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES_64:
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


def pollard_rho_factor(n: int) -> int:
    """Deterministic Brent-Pollard rho returning a nontrivial divisor of composite odd n."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    for c in range(1, 256):
        y = 2
        r = 1
        q = 1
        m = 128
        g = 1
        x = y
        ys = y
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
                k += m
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
        if 1 < g < n:
            return g
    # Fallback deterministic trial division (should never be reached for <64-bit n)
    d = 5
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def factorize(n: int) -> dict:
    """Exact prime factorization of positive integer n using trial division + MR + Pollard rho."""
    assert n >= 1
    orig_n = n
    factors = {}
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97):
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors[p] = e
    stack = [n] if n > 1 else []
    while stack:
        cur = stack.pop()
        if cur == 1:
            continue
        if is_prime(cur):
            factors[cur] = factors.get(cur, 0) + 1
        else:
            d = pollard_rho_factor(cur)
            stack.append(d)
            stack.append(cur // d)
    # Self-verify exact product
    prod = 1
    for p, e in factors.items():
        assert is_prime(p) and e >= 1
        prod *= p ** e
    assert prod == orig_n, f"Factorization mismatch: {prod} != {orig_n}"
    return factors


def all_divisors_from_factors(fac: dict) -> list:
    divs = [1]
    for p, e in sorted(fac.items()):
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    return sorted(divs)


def fundamental_discriminant(D: int):
    """
    Given negative discriminant D < 0 with D ≡ 0 or 1 (mod 4),
    return (D_K, f, factors_abs_D) where D = f^2 * D_K, f >= 1,
    and D_K is a fundamental negative discriminant.
    """
    assert D < 0 and (D % 4 in (0, 1)), f"Invalid discriminant D={D}"
    abs_D = -D
    fac = factorize(abs_D)
    s = 1
    m = 1
    for p, e in fac.items():
        s *= p ** (e // 2)
        if e % 2 == 1:
            m *= p
    assert s * s * m == abs_D
    if (-m) % 4 == 1:
        D_K = -m
        f = s
    else:
        assert s % 2 == 0, f"Impossible parity for D={D}: s={s}, m={m}"
        D_K = -4 * m
        f = s // 2
    assert f >= 1 and D_K < 0 and f * f * D_K == D
    # Verify D_K is truly fundamental
    if D_K % 4 == 1:
        # |D_K| must be square-free
        assert abs(D_K) == m
    else:
        assert D_K % 4 == 0
        q = D_K // 4
        assert q % 4 in (2, 3) and abs(q) == m
    return D_K, f, fac


def ceil_abs_div4(Delta: int) -> int:
    assert Delta < 0
    return (-Delta + 3) // 4


def order_norm(Delta: int, a: int, b: int) -> int:
    """Norm N_Delta(a + b * omega_Delta) = a^2 + tau*a*b + (-k)*b^2 where Delta = 4k + tau."""
    tau = Delta & 1  # 0 if Delta ≡ 0 mod 4, 1 if Delta ≡ 1 mod 4
    assert (Delta - tau) % 4 == 0
    k = (Delta - tau) // 4
    assert k < 0
    return a * a + tau * a * b + (-k) * b * b


def verify_order_norm_enumeration(Delta: int, b_max: int = 3) -> dict:
    """
    Enumerate integer pairs (a, b) with 1 <= |b| <= b_max and nearby a around
    the minimizing ridge a ≈ -tau*b/2, verifying:
      (1) 4 * N_Delta(a, b) == (2*a + tau*b)^2 + b^2 * (-Delta) for all pairs
      (2) N_Delta(a, b) >= ceil(|Delta|/4) for all b != 0
      (3) exact minimum over b != 0 equals ceil(|Delta|/4)
    """
    tau = Delta & 1
    d_min_formula = ceil_abs_div4(Delta)
    min_seen = None
    pairs_checked = 0
    for b in range(-b_max, b_max + 1):
        if b == 0:
            continue
        a_center = -(tau * b) // 2
        for a in range(a_center - 3, a_center + 4):
            nv = order_norm(Delta, a, b)
            lhs = 4 * nv
            rhs = (2 * a + tau * b) ** 2 + (b * b) * (-Delta)
            assert lhs == rhs, f"Norm identity failed at Delta={Delta}, a={a}, b={b}"
            assert nv >= d_min_formula, f"Lower bound failed at Delta={Delta}, a={a}, b={b}"
            if min_seen is None or nv < min_seen:
                min_seen = nv
            pairs_checked += 1
    assert min_seen == d_min_formula, f"Attainment failed: min_seen={min_seen} vs {d_min_formula}"
    return {
        "d_min": d_min_formula,
        "pairs_checked": pairs_checked,
        "identity_ok": True,
        "min_attained": True,
    }


# ---------------------------------------------------------------------------
# Elliptic curve point counting and dual Affine / Jacobian arithmetic
# ---------------------------------------------------------------------------

def build_legendre_table(p: int) -> list:
    """Precompute Legendre symbol (z/p) in {-1, 0, 1} for all 0 <= z < p in O(p)."""
    chi = [-1] * p
    chi[0] = 0
    half = (p - 1) // 2
    for y in range(1, half + 1):
        chi[(y * y) % p] = 1
    return chi


def exact_curve_order(p: int, a: int, b: int, chi: list) -> int:
    """Exact #E(F_p) = p + 1 + sum_{x=0}^{p-1} ((x^3 + a*x + b)/p)."""
    s = 0
    a_mod = a % p
    b_mod = b % p
    for x in range(p):
        rhs = (x * x * x + a_mod * x + b_mod) % p
        s += chi[rhs]
    return p + 1 + s


def is_nonsingular(p: int, a: int, b: int) -> bool:
    return (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0


def on_curve_aff(p: int, a: int, b: int, P) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_add_aff(p: int, a: int, P, Q):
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


def ec_mul_aff(p: int, a: int, k: int, P):
    assert k >= 0
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_aff(p, a, R, Q)
        Q = ec_add_aff(p, a, Q, Q)
        k >>= 1
    return R


# Independent Jacobian projective coordinates (X : Y : Z) representing (X/Z^2, Y/Z^3)
def jac_from_aff(P):
    if P is None:
        return (1, 1, 0)
    return (P[0], P[1], 1)


def jac_to_aff(p: int, J):
    X, Y, Z = J
    if Z % p == 0:
        return None
    z_inv = pow(Z, -1, p)
    z2 = (z_inv * z_inv) % p
    z3 = (z2 * z_inv) % p
    return ((X * z2) % p, (Y * z3) % p)


def jac_double(p: int, a: int, J):
    X1, Y1, Z1 = J
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0)
    Y1sq = (Y1 * Y1) % p
    S = (4 * X1 * Y1sq) % p
    Z1sq = (Z1 * Z1) % p
    M = (3 * X1 * X1 + a * Z1sq * Z1sq) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y1sq * Y1sq) % p
    Z3 = (2 * Y1 * Z1) % p
    return (X3, Y3, Z3)


def jac_add(p: int, a: int, J1, J2):
    X1, Y1, Z1 = J1
    X2, Y2, Z2 = J2
    if Z1 == 0:
        return J2
    if Z2 == 0:
        return J1
    Z1sq = (Z1 * Z1) % p
    Z2sq = (Z2 * Z2) % p
    U1 = (X1 * Z2sq) % p
    U2 = (X2 * Z1sq) % p
    S1 = (Y1 * Z2sq * Z2) % p
    S2 = (Y2 * Z1sq * Z1) % p
    if U1 == U2:
        if S1 != S2:
            return (1, 1, 0)
        return jac_double(p, a, J1)
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    H2 = (H * H) % p
    H3 = (H2 * H) % p
    U1H2 = (U1 * H2) % p
    X3 = (R * R - H3 - 2 * U1H2) % p
    Y3 = (R * (U1H2 - X3) - S1 * H3) % p
    Z3 = (H * Z1 * Z2) % p
    return (X3, Y3, Z3)


def ec_mul_jac(p: int, a: int, k: int, P):
    assert k >= 0
    R = (1, 1, 0)
    Q = jac_from_aff(P)
    while k > 0:
        if k & 1:
            R = jac_add(p, a, R, Q)
        Q = jac_double(p, a, Q)
        k >>= 1
    return jac_to_aff(p, R)


def tonelli_shanks(n: int, p: int):
    """Square root of n mod odd prime p, or None if non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2i = (t * t) % p
        while t2i != 1:
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_prime_order_point(p: int, a: int, b: int, order: int, r: int):
    """Deterministically find a point P on E/F_p of exact prime order r."""
    assert order % r == 0 and is_prime(r)
    cofactor = order // r
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is None:
            continue
        P0 = (x, y)
        assert on_curve_aff(p, a, b, P0)
        P = ec_mul_aff(p, a, cofactor, P0)
        if P is not None:
            # Verify [r]P = O in BOTH affine and Jacobian
            assert ec_mul_aff(p, a, r, P) is None
            assert ec_mul_jac(p, a, r, P) is None
            return P
    raise RuntimeError(f"No point of order {r} found on E({p}, {a}, {b})")


def det_scalar(tag: str, r: int) -> int:
    """Deterministic scalar n in [2, r - 2] via SHA-256."""
    h = int.from_bytes(hashlib.sha256(tag.encode("utf-8")).digest(), "big")
    return 2 + (h % (r - 3))


# ---------------------------------------------------------------------------
# Part 1: Exhaustive small-prime + deterministic medium-prime exact census
# ---------------------------------------------------------------------------

def run_part1_census():
    small_primes = [11, 13, 17, 19, 23, 29, 31, 37]
    medium_primes = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

    total_nonsingular = 0
    total_ordinary = 0
    total_supersingular = 0
    hasse_violations = 0
    interval_violations = 0
    norm_identity_violations = 0
    norm_pairs_checked = 0
    intermediate_orders_checked = 0
    distinct_DK_seen = set()
    small_DK_counts = {dk: 0 for dk in (-3, -4, -7, -8, -11, -19)}

    # Cache verified norm enumerations by discriminant Delta so we still verify every
    # distinct Delta (including all intermediate c^2 * D_K) exhaustively and quickly.
    verified_deltas = {}

    def check_delta(Delta: int):
        nonlocal norm_pairs_checked, norm_identity_violations
        if Delta not in verified_deltas:
            res = verify_order_norm_enumeration(Delta, b_max=3)
            verified_deltas[Delta] = res
            norm_pairs_checked += res["pairs_checked"]
            if not (res["identity_ok"] and res["min_attained"]):
                norm_identity_violations += 1
        return verified_deltas[Delta]["d_min"]

    def process_curve(p: int, a: int, b: int, chi: list):
        nonlocal total_nonsingular, total_ordinary, total_supersingular
        nonlocal hasse_violations, interval_violations, intermediate_orders_checked
        total_nonsingular += 1
        order = exact_curve_order(p, a, b, chi)
        t = p + 1 - order
        if t * t > 4 * p:
            hasse_violations += 1
        if t % p == 0:
            total_supersingular += 1
            return None
        total_ordinary += 1
        D = t * t - 4 * p
        assert D < 0
        D_K, f, _ = fundamental_discriminant(D)
        distinct_DK_seen.add(D_K)
        if D_K in small_DK_counts:
            small_DK_counts[D_K] += 1

        d_lower = ceil_abs_div4(D_K)
        d_upper = ceil_abs_div4(D)

        # Verify exact norm minimum for D_K, D, and every intermediate order c^2 * D_K (c | f)
        f_fac = factorize(f) if f > 1 else {}
        for c in all_divisors_from_factors(f_fac):
            Delta_c = c * c * D_K
            d_c = check_delta(Delta_c)
            intermediate_orders_checked += 1
            if not (d_lower <= d_c <= d_upper):
                interval_violations += 1
        return (order, t, D, D_K, f, d_lower, d_upper)

    # Exhaustive sweep over all nonsingular curves on small_primes
    for p in small_primes:
        chi = build_legendre_table(p)
        for a in range(p):
            for b in range(p):
                if is_nonsingular(p, a, b):
                    process_curve(p, a, b, chi)

    # Deterministic sweep of 25 nonsingular curves per medium prime
    rng = random.Random(20267737)
    for p in medium_primes:
        chi = build_legendre_table(p)
        tested = 0
        while tested < 25:
            a = rng.randrange(p)
            b = rng.randrange(p)
            if not is_nonsingular(p, a, b):
                continue
            process_curve(p, a, b, chi)
            tested += 1

    return {
        "small_primes_exhaustive": small_primes,
        "medium_primes_sampled": medium_primes,
        "total_nonsingular_curves": total_nonsingular,
        "total_ordinary_curves": total_ordinary,
        "total_supersingular_curves": total_supersingular,
        "distinct_fundamental_discriminants": len(distinct_DK_seen),
        "distinct_order_discriminants_verified": len(verified_deltas),
        "intermediate_orders_checked": intermediate_orders_checked,
        "norm_pairs_checked": norm_pairs_checked,
        "hasse_violations": hasse_violations,
        "interval_violations": interval_violations,
        "norm_identity_violations": norm_identity_violations,
        "small_DK_census_counts": {str(k): v for k, v in small_DK_counts.items()},
    }


# ---------------------------------------------------------------------------
# Part 2: Certified concrete prime-order subgroup instances (>= 12; we do 20)
#         including all 6 small-D_K CM exceptions and 14 generic ordinary curves
# ---------------------------------------------------------------------------

def curve_from_j(p: int, j_val: int):
    """Return short Weierstrass (a, b) with j-invariant j_val mod p (j != 0, 1728)."""
    j = j_val % p
    assert j != 0 and j != (1728 % p)
    c = (j * pow((1728 - j) % p, -1, p)) % p
    a = (3 * c) % p
    b = (2 * c) % p
    # Verify exact j-invariant formula 1728 * 4a^3 / (4a^3 + 27b^2) == j (mod p)
    num = (4 * pow(a, 3, p)) % p
    den = (num + 27 * pow(b, 2, p)) % p
    assert den != 0
    assert (1728 * num * pow(den, -1, p)) % p == j
    return a, b


def certify_curve_instance(label: str, p: int, a: int, b: int, chi: list):
    assert is_prime(p)
    assert is_nonsingular(p, a, b)
    order = exact_curve_order(p, a, b, chi)
    t = p + 1 - order
    assert t != 0 and t * t < 4 * p  # ordinary + Hasse
    D = t * t - 4 * p
    D_K, f, _ = fundamental_discriminant(D)
    d_lower = ceil_abs_div4(D_K)
    d_upper = ceil_abs_div4(D)

    # Verify norm enumeration on D_K and D
    res_K = verify_order_norm_enumeration(D_K, b_max=3)
    res_D = verify_order_norm_enumeration(D, b_max=3)
    assert res_K["d_min"] == d_lower and res_D["d_min"] == d_upper
    assert d_lower <= d_upper

    # Factor #E and certify largest prime subgroup r
    fac_order = factorize(order)
    r = max(fac_order.keys())
    assert is_prime(r) and r >= 7
    cofactor = order // r
    P = find_prime_order_point(p, a, b, order, r)
    n = det_scalar(f"T7737:{label}:{p}:{a}:{b}:{r}", r)

    Q_aff = ec_mul_aff(p, a, n, P)
    Q_jac = ec_mul_jac(p, a, n, P)
    assert Q_aff is not None and Q_aff == Q_jac
    assert on_curve_aff(p, a, b, Q_aff)
    assert ec_mul_aff(p, a, r, P) is None
    assert ec_mul_jac(p, a, r, P) is None
    assert ec_mul_aff(p, a, r, Q_aff) is None

    return {
        "label": label,
        "p": p,
        "a": a,
        "b": b,
        "order": order,
        "trace_t": t,
        "r": r,
        "cofactor": cofactor,
        "D": D,
        "D_K": D_K,
        "f": f,
        "d_lower": d_lower,
        "d_upper": d_upper,
        "P": [P[0], P[1]],
        "n": n,
        "Q": [Q_aff[0], Q_aff[1]],
        "rP_is_O": True,
        "nP_eq_Q_aff_and_jac": True,
        "two_ceil_log2_r": 2 * (r - 1).bit_length(),
        "above_threshold": d_lower > 2 * (r - 1).bit_length(),
    }


def run_part2_certified_instances():
    certified_rows = []

    # (A) 14 generic ordinary prime-field curves across primes from 1009 to 30011;
    #     for each prime p and seed (a, b0), choose the first b >= b0 yielding a
    #     nonsingular ordinary curve with largest prime subgroup factor r >= p // 4.
    generic_specs = [
        ("gen_01", 1009, 3, 7),
        ("gen_02", 1223, 5, 11),
        ("gen_03", 2003, 7, 13),
        ("gen_04", 3001, 11, 17),
        ("gen_05", 4001, 13, 19),
        ("gen_06", 5003, 17, 23),
        ("gen_07", 6007, 19, 29),
        ("gen_08", 7919, 23, 31),
        ("gen_09", 10007, 29, 37),
        ("gen_10", 12007, 31, 41),
        ("gen_11", 15013, 37, 43),
        ("gen_12", 20011, 41, 47),
        ("gen_13", 25013, 43, 53),
        ("gen_14", 30011, 47, 59),
    ]
    for label, p, a, b0 in generic_specs:
        chi = build_legendre_table(p)
        b = b0
        while True:
            if is_nonsingular(p, a, b):
                order = exact_curve_order(p, a, b, chi)
                t = p + 1 - order
                if t != 0 and t * t < 4 * p:
                    r_max = max(factorize(order).keys())
                    if r_max >= p // 4:
                        row = certify_curve_instance(label, p, a, b, chi)
                        certified_rows.append(row)
                        break
            b += 1

    # (B) 6 explicit certified CM curves realizing each small-discriminant exception
    #     D_K in {-3, -4, -7, -8, -11, -19} via exact class-number-1 j-invariants
    cm_targets = [
        ("cm_D3", -3, 0, 10009),            # p ≡ 1 (mod 3), j = 0: y^2 = x^3 + b
        ("cm_D4", -4, 1728, 10009),         # p ≡ 1 (mod 4), j = 1728: y^2 = x^3 + a*x
        ("cm_D7", -7, -3375, 10007),        # (-7/p) = 1
        ("cm_D8", -8, 8000, 10009),         # (-8/p) = 1
        ("cm_D11", -11, -32768, 10007),     # (-11/p) = 1
        ("cm_D19", -19, -884736, 10007),    # (-19/p) = 1
    ]
    cm_exception_rows = []
    for label, target_DK, j_val, p_start in cm_targets:
        # Find first prime p >= p_start where (target_DK / p) = 1, curve has exact D_K = target_DK,
        # and #E(F_p) has a large prime subgroup r >= p // 10.
        p = p_start
        while True:
            if is_prime(p) and pow(target_DK % p, (p - 1) // 2, p) == 1:
                if j_val == 0:
                    a, b = 0, 7
                elif j_val == 1728:
                    a, b = 1, 0
                else:
                    if (j_val % p) not in (0, 1728 % p):
                        a, b = curve_from_j(p, j_val)
                    else:
                        p += 2
                        continue
                if is_nonsingular(p, a, b):
                    chi = build_legendre_table(p)
                    order = exact_curve_order(p, a, b, chi)
                    t = p + 1 - order
                    if t != 0 and t * t < 4 * p:
                        D = t * t - 4 * p
                        D_K, f, _ = fundamental_discriminant(D)
                        r_max = max(factorize(order).keys())
                        if D_K == target_DK and r_max >= p // 10:
                            row = certify_curve_instance(label, p, a, b, chi)
                            row["j_invariant"] = j_val
                            certified_rows.append(row)
                            cm_exception_rows.append(row)
                            break
            p += 2 if (p % 2 == 1) else 1

    return certified_rows, cm_exception_rows


# ---------------------------------------------------------------------------
# Part 3: 60 deterministic Hasse-valid ordinary trace pairs at 24-32 bits
# ---------------------------------------------------------------------------

def deterministic_prime_in_bits(rng: random.Random, bits: int) -> int:
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    while True:
        cand = rng.randrange(lo | 1, hi + 1, 2)
        if is_prime(cand):
            return cand


def run_part3_trace_sample():
    rng = random.Random(202607737)
    # 60 deterministic Hasse-valid ordinary trace pairs spanning 24..32 bits
    # (6 pairs for each of 24,25,26,27,28,29 bits and 8 pairs for 30,31,32 bits => 60)
    bit_schedule = (
        [24] * 6 + [25] * 6 + [26] * 6 + [27] * 6 + [28] * 6 + [29] * 6 +
        [30] * 8 + [31] * 8 + [32] * 8
    )
    assert len(bit_schedule) == 60

    rows = []
    above_threshold_count = 0
    above_threshold_full_order_count = 0
    small_dk_hits_in_sample = 0
    interval_violations = 0
    norm_violations = 0
    d_lowers = []
    d_uppers = []
    f_values = []
    ratios_dlower_over_thresh = []

    small_dk_set = {-3, -4, -7, -8, -11, -19}

    for idx, bits in enumerate(bit_schedule):
        p = deterministic_prime_in_bits(rng, bits)
        t_bound = math.isqrt(4 * p)
        if t_bound * t_bound == 4 * p:
            t_bound -= 1
        # Sample uniform non-zero ordinary trace in [-t_bound, t_bound] \ {0}
        while True:
            t = rng.randint(-t_bound, t_bound)
            if t != 0 and (t % p != 0) and (t * t < 4 * p):
                break
        N = p + 1 - t
        fac_N = factorize(N)
        r = max(fac_N.keys())
        assert is_prime(r) and N % r == 0

        D = t * t - 4 * p
        assert D < 0
        D_K, f, _ = fundamental_discriminant(D)
        d_lower = ceil_abs_div4(D_K)
        d_upper = ceil_abs_div4(D)

        # Verify exact norm identities & attainment on D_K and D
        vK = verify_order_norm_enumeration(D_K, b_max=2)
        vD = verify_order_norm_enumeration(D, b_max=2)
        if not (vK["identity_ok"] and vK["min_attained"] and vD["identity_ok"] and vD["min_attained"]):
            norm_violations += 1
        if not (d_lower == vK["d_min"] and d_upper == vD["d_min"] and d_lower <= d_upper):
            interval_violations += 1

        ceil_log2_r = (r - 1).bit_length() if r > 1 else 0
        threshold = 2 * ceil_log2_r
        ceil_log2_N = (N - 1).bit_length()
        threshold_N = 2 * ceil_log2_N

        above = d_lower > threshold
        if above:
            above_threshold_count += 1
        if d_lower > threshold_N:
            above_threshold_full_order_count += 1
        if D_K in small_dk_set:
            small_dk_hits_in_sample += 1

        d_lowers.append(d_lower)
        d_uppers.append(d_upper)
        f_values.append(f)
        ratios_dlower_over_thresh.append(d_lower / threshold if threshold > 0 else float("inf"))

        rows.append({
            "idx": idx,
            "bits": bits,
            "p": p,
            "t": t,
            "N": N,
            "r": r,
            "D": D,
            "D_K": D_K,
            "f": f,
            "d_lower": d_lower,
            "d_upper": d_upper,
            "two_ceil_log2_r": threshold,
            "above_threshold": above,
        })

    # Bit-level breakdown
    by_bits = {}
    for bits in sorted(set(bit_schedule)):
        sub = [row for row in rows if row["bits"] == bits]
        by_bits[str(bits)] = {
            "count": len(sub),
            "above_threshold": sum(1 for x in sub if x["above_threshold"]),
            "min_d_lower": min(x["d_lower"] for x in sub),
            "median_d_lower": int(statistics.median(x["d_lower"] for x in sub)),
            "max_f": max(x["f"] for x in sub),
        }

    return {
        "sampled_count": len(rows),
        "bit_range": [24, 32],
        "above_threshold_count": above_threshold_count,
        "fraction_above_threshold": round(above_threshold_count / len(rows), 6),
        "above_full_order_threshold_count": above_threshold_full_order_count,
        "small_DK_hits_in_sample": small_dk_hits_in_sample,
        "interval_violations": interval_violations,
        "norm_violations": norm_violations,
        "min_d_lower": min(d_lowers),
        "median_d_lower": int(statistics.median(d_lowers)),
        "max_d_lower": max(d_lowers),
        "median_d_upper": int(statistics.median(d_uppers)),
        "max_conductor_f": max(f_values),
        "median_conductor_f": int(statistics.median(f_values)),
        "f_eq_1_count": sum(1 for fv in f_values if fv == 1),
        "min_ratio_d_lower_to_threshold": round(min(ratios_dlower_over_thresh), 2),
        "median_ratio_d_lower_to_threshold": round(statistics.median(ratios_dlower_over_thresh), 2),
        "by_bits": by_bits,
        "sample_rows_head": rows[:12],
    }


def main():
    p1 = run_part1_census()
    certified_rows, cm_exception_rows = run_part2_certified_instances()
    p3 = run_part3_trace_sample()

    # Build small-discriminant exception catalog comparing exact ceil(|D_K|/4)
    # against generic 24-32 bit median/min lower bounds and heuristic 2*ceil(log2 r)
    exception_table = []
    for row in cm_exception_rows:
        dk = row["D_K"]
        d_min_ok = ceil_abs_div4(dk)
        exception_table.append({
            "D_K": dk,
            "j_invariant": row["j_invariant"],
            "min_nonscalar_deg_OK": d_min_ok,
            "certified_p": row["p"],
            "certified_a": row["a"],
            "certified_b": row["b"],
            "certified_order": row["order"],
            "certified_r": row["r"],
            "certified_f": row["f"],
            "certified_d_upper": row["d_upper"],
            "two_ceil_log2_r": row["two_ceil_log2_r"],
            "ratio_generic_median_to_exception": round(p3["median_d_lower"] / d_min_ok, 2),
            "ratio_generic_min_to_exception": round(p3["min_d_lower"] / d_min_ok, 2),
        })

    all_ok = (
        p1["hasse_violations"] == 0
        and p1["interval_violations"] == 0
        and p1["norm_identity_violations"] == 0
        and len(certified_rows) >= 12
        and all(r["rP_is_O"] and r["nP_eq_Q_aff_and_jac"] for r in certified_rows)
        and p3["sampled_count"] == 60
        and p3["interval_violations"] == 0
        and p3["norm_violations"] == 0
        and len(exception_table) == 6
    )

    result = {
        "ok": all_ok,
        "task": "T-7737",
        "reduction_branch": "R982",
        "part1_total_nonsingular_curves": p1["total_nonsingular_curves"],
        "part1_total_ordinary_curves": p1["total_ordinary_curves"],
        "part1_total_supersingular_curves": p1["total_supersingular_curves"],
        "part1_distinct_DK": p1["distinct_fundamental_discriminants"],
        "part1_distinct_order_deltas_verified": p1["distinct_order_discriminants_verified"],
        "part1_intermediate_orders_checked": p1["intermediate_orders_checked"],
        "part1_norm_pairs_checked": p1["norm_pairs_checked"],
        "part1_hasse_violations": p1["hasse_violations"],
        "part1_interval_violations": p1["interval_violations"],
        "part1_norm_identity_violations": p1["norm_identity_violations"],
        "part1_small_DK_counts": p1["small_DK_census_counts"],
        "part2_certified_subgroup_count": len(certified_rows),
        "part2_all_rP_O": all(r["rP_is_O"] for r in certified_rows),
        "part2_all_nP_Q_aff_jac": all(r["nP_eq_Q_aff_and_jac"] for r in certified_rows),
        "part2_generic_above_threshold": sum(1 for r in certified_rows if r["label"].startswith("gen_") and r["above_threshold"]),
        "part2_cm_exceptions_above_threshold": sum(1 for r in certified_rows if r["label"].startswith("cm_") and r["above_threshold"]),
        "part3_sampled_traces": p3["sampled_count"],
        "part3_above_threshold_count": p3["above_threshold_count"],
        "part3_fraction_above_threshold": p3["fraction_above_threshold"],
        "part3_small_DK_hits_in_sample": p3["small_DK_hits_in_sample"],
        "part3_interval_violations": p3["interval_violations"],
        "part3_norm_violations": p3["norm_violations"],
        "part3_min_d_lower": p3["min_d_lower"],
        "part3_median_d_lower": p3["median_d_lower"],
        "part3_max_d_lower": p3["max_d_lower"],
        "part3_median_d_upper": p3["median_d_upper"],
        "part3_max_conductor_f": p3["max_conductor_f"],
        "part3_f_eq_1_count": p3["f_eq_1_count"],
        "part3_min_ratio_d_lower_to_threshold": p3["min_ratio_d_lower_to_threshold"],
        "part3_median_ratio_d_lower_to_threshold": p3["median_ratio_d_lower_to_threshold"],
        "part3_by_bits": p3["by_bits"],
        "exception_catalog": exception_table,
        "certified_curves": certified_rows,
        "sample_traces_head": p3["sample_rows_head"],
        "experimental_status": "finite-curve measurements are experimental; 2*ceil(log2 r) GLV cost threshold is heuristic",
        "no_sub_sqrt_claim": "NO o(sqrt(r)) ECDLP algorithm claimed; even small-D_K GLV curves admit at most constant-factor speedups over O(sqrt(r)) generic methods",
    }

    print(
        f"T-7737 census complete: ordinary={p1['total_ordinary_curves']}, "
        f"certified_subgroups={len(certified_rows)}, "
        f"sample_24_32b_above_thresh={p3['above_threshold_count']}/{p3['sampled_count']} "
        f"({p3['fraction_above_threshold']:.4f}), "
        f"min_d_lower={p3['min_d_lower']}, median_d_lower={p3['median_d_lower']}, ok={all_ok}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
