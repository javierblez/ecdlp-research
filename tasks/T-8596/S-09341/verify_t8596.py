#!/usr/bin/env python3
"""
Falsifiable verification for T-8596:
Mestre-Shanks baby-step giant-step (BSGS) Hasse-interval elliptic-curve point
counting (with negation-map signed baby steps and quadratic-twist disambiguation)
in pure Python stdlib.

Tests:
  (a) 10 deterministic curves over primes p in [10^5, 2*10^5], cross-checked
      against exact O(p) Legendre character-sum point counting (100% match).
  (b) 10 deterministic curves over primes p in [10^8, 10^10], recovering exact
      |E(F_p)| in strictly < 4 * p^(1/4) EC operations (counting EVERY EC_ADD
      and EC_DBL in the entire Mestre-Shanks solver), verified via unreduced
      [N]P_i = O on 20 random points per curve + Hasse bound |p+1-N| <= 2*sqrt(p),
      and confirming > 10^5x algorithmic speedup over O(p) Legendre summation.
  (c) Explicit quadratic-twist disambiguation test on a curve where a forced
      small-order point on E leaves multiple Hasse-interval candidates that are
      uniquely resolved via the quadratic twist E'.

Pure Python stdlib only; deterministic seeds; all test curves inline.
"""

import json
import math
import random
import sys
import time


# ---------------------------------------------------------------------------
# Primality, Legendre/Tonelli-Shanks sqrt, and integer factoring (stdlib)
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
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


def jacobi_symbol(a, n):
    """Exact Jacobi/Legendre symbol (a/n) for odd n > 0."""
    a %= n
    if a == 0:
        return 0
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def mod_sqrt(a, p):
    """Tonelli-Shanks modular square root mod odd prime p."""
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
    c = pow(z, q, p)
    x0 = pow(a, (q - 1) // 2, p)
    r = (a * x0) % p
    t = (r * x0) % p
    m = s
    while t != 1:
        i = 0
        tmp = t
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        b2 = (b * b) % p
        r = (r * b) % p
        t = (t * b2) % p
        c = b2
        m = i
    return r


def pollard_rho_factor(n):
    if n % 2 == 0:
        return 2
    for c in range(1, 100):
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    return n


def factor_int(n):
    """Exact prime factorization for integers up to ~2^50."""
    factors = {}
    d = 2
    while d * d <= n and d <= 1000:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            factors[m] = factors.get(m, 0) + 1
            continue
        f = pollard_rho_factor(m)
        if f == m:
            # Fallback trial division
            t = 1001
            while t * t <= m:
                if m % t == 0:
                    f = t
                    break
                t += 2
        stack.append(f)
        stack.append(m // f)
    return factors


# ---------------------------------------------------------------------------
# Short Weierstrass elliptic-curve arithmetic with exact op counters
# ---------------------------------------------------------------------------

def ec_add(P1, P2, a, p, ops=None):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        if ops is not None:
            ops["dbl"] += 1
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        if ops is not None:
            ops["add"] += 1
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul_unreduced(k, P, a, p, ops=None):
    """Unreduced binary double-and-add (NO k %= r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p, ops)
        Q = ec_add(Q, Q, a, p, ops)
        k >>= 1
    return R


def random_point(a, b, p, rng):
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None:
            if rng.getrandbits(1) and y != 0:
                y = p - y
            return (x, y)


def legendre_point_count(a, b, p):
    """Exact O(p) Legendre character-sum point count: p + 1 + sum_x (f(x)/p)."""
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0:
            s += jacobi_symbol(rhs, p)
    return p + 1 + s


# ---------------------------------------------------------------------------
# Mestre-Shanks BSGS Hasse-interval point counting with twist disambiguation
# ---------------------------------------------------------------------------

def bsgs_find_order_multiple(P, a, p, ops):
    """
    Signed BSGS over the Hasse interval [p+1-H, p+1+H] using negation map:
      writes t = 2*m*k +- j with j in [0, m], m = ceil(sqrt(2*H)).
    Returns a positive multiple N0 in [p+1-H, p+1+H] with [N0]P = O.
    """
    H = math.isqrt(4 * p)  # floor(2*sqrt(p))
    # Optimal signed baby-step table size m = ceil(sqrt(H)) -> worst case m + H/m = 2*sqrt(2)*p^(1/4)
    m = max(1, math.isqrt(H) + 1)

    # Baby steps: store x-coord -> (j, y) for j = 0..m
    baby = {}
    cur = None
    for j in range(m + 1):
        if cur is None:
            baby[None] = (j, None)
        else:
            if cur[0] not in baby:
                baby[cur[0]] = (j, cur[1])
        if j < m:
            cur = ec_add(cur, P, a, p, ops)

    # Step = [2*m]P
    step = ec_add(cur, cur, a, p, ops)
    neg_step = ec_neg(step, p)

    # Base = [p + 1]P
    Q0 = ec_mul_unreduced(p + 1, P, a, p, ops)
    K = (H + 2 * m - 1) // (2 * m) + 1

    # Search outward symmetrically: k = 0, then +k and -k for k = 1..K
    def check_hit(Q, k_signed):
        if Q is None:
            cand = p + 1 + 2 * m * k_signed
            if p + 1 - H <= cand <= p + 1 + H:
                return cand
            return None
        qx, qy = Q
        if qx in baby:
            j, by = baby[qx]
            # If Q == +[j]P => [p+1 + 2mk - j]P = O; if Q == -[j]P => [p+1 + 2mk + j]P = O
            cand = p + 1 + 2 * m * k_signed - j if qy == by else p + 1 + 2 * m * k_signed + j
            if p + 1 - H <= cand <= p + 1 + H:
                return cand
        return None

    hit = check_hit(Q0, 0)
    if hit is not None:
        return hit

    Q_pos = Q0
    Q_neg = Q0
    for k in range(1, K + 1):
        Q_pos = ec_add(Q_pos, step, a, p, ops)
        hit = check_hit(Q_pos, k)
        if hit is not None:
            return hit
        Q_neg = ec_add(Q_neg, neg_step, a, p, ops)
        hit = check_hit(Q_neg, -k)
        if hit is not None:
            return hit

    raise RuntimeError("BSGS failed to find order multiple in Hasse interval")


def exact_point_order(P, multiple, a, p, ops):
    """
    Exact point order via divide-and-conquer product tree over prime-power
    factors of `multiple`: reduces O(k log N) scalar muls to O(log k * log N).
    """
    facs = sorted(factor_int(multiple).items())  # list of (q, e)

    def prod_pe(items):
        res = 1
        for q, e in items:
            res *= q ** e
        return res

    def rec(Q, items):
        if Q is None:
            return 1
        if len(items) == 1:
            q, e = items[0]
            ord_q = 1
            cur = Q
            # Q is already annihilated by q^e, so if cur != None after e-1 steps, order is q^e
            for _ in range(e - 1):
                if cur is None:
                    return ord_q
                cur = ec_mul_unreduced(q, cur, a, p, ops)
                ord_q *= q
            return ord_q if cur is None else ord_q * q
        mid = len(items) // 2
        left = items[:mid]
        right = items[mid:]
        Q_left = ec_mul_unreduced(prod_pe(right), Q, a, p, ops)
        Q_right = ec_mul_unreduced(prod_pe(left), Q, a, p, ops)
        return rec(Q_left, left) * rec(Q_right, right)

    if not facs:
        return 1
    return rec(P, facs)


def find_quadratic_nonresidue(p):
    d = 2
    while jacobi_symbol(d, p) != -1:
        d += 1
    return d


def mestre_shanks_count(a, b, p, rng, force_first_point=None):
    """
    Exact Mestre-Shanks BSGS Hasse-interval point counting on y^2 = x^3 + a*x + b mod p,
    with automatic quadratic-twist E' disambiguation whenever a point's order leaves
    >1 candidate in the Hasse interval.
    """
    H = math.isqrt(4 * p)
    lo = p + 1 - H
    hi = p + 1 + H
    ops = {"add": 0, "dbl": 0}
    used_twist = False

    # Quadratic twist E': y^2 = x^3 + a*d^2*x + b*d^3 (order = 2p + 2 - |E|)
    d_nr = find_quadratic_nonresidue(p)
    a_tw = (a * d_nr * d_nr) % p
    b_tw = (b * pow(d_nr, 3, p)) % p

    # Candidate set represented as multiples of lcm_E on E and lcm_Tw on E'
    lcm_e = 1
    lcm_tw = 1
    candidates = None  # list of candidate orders N for E

    def candidates_from_lcm(L):
        first = ((lo + L - 1) // L) * L
        return list(range(first, hi + 1, L))

    # Step 1: initial point on E
    P = force_first_point if force_first_point is not None else random_point(a, b, p, rng)
    N0 = bsgs_find_order_multiple(P, a, p, ops)
    if force_first_point is not None:
        # Compute exact order of forced point (possibly small!)
        ord_p = exact_point_order(P, N0, a, p, ops)
    else:
        # Fast check: if N0 has only 1 multiple of itself in [lo, hi] and we find exact order
        ord_p = exact_point_order(P, N0, a, p, ops)

    lcm_e = math.lcm(lcm_e, ord_p)
    candidates = [n for n in candidates_from_lcm(lcm_e)]

    # Step 2: if ambiguous (>1 candidate), alternate fresh points on E and quadratic twist E'
    round_idx = 0
    while len(candidates) > 1:
        round_idx += 1
        use_tw_now = (round_idx % 2 == 1)
        if use_tw_now:
            used_twist = True
            Q = random_point(a_tw, b_tw, p, rng)
            # Filter existing candidates via [2p + 2 - N]Q == O
            survivors = []
            for N_cand in candidates:
                N_tw = 2 * p + 2 - N_cand
                if ec_mul_unreduced(N_tw, Q, a_tw, p, ops) is None:
                    survivors.append(N_cand)
            candidates = survivors
            if len(candidates) > 1:
                N0_tw = bsgs_find_order_multiple(Q, a_tw, p, ops)
                ord_q = exact_point_order(Q, N0_tw, a_tw, p, ops)
                lcm_tw = math.lcm(lcm_tw, ord_q)
                candidates = [n for n in candidates if (2 * p + 2 - n) % lcm_tw == 0]
        else:
            P2 = random_point(a, b, p, rng)
            candidates = [n for n in candidates if ec_mul_unreduced(n, P2, a, p, ops) is None]

    assert len(candidates) == 1
    return candidates[0], ops, used_twist


def main():
    t0 = time.perf_counter()
    rng = random.Random(85962026)

    # ------------------------------------------------------------------
    # (a) 10 inline curves in p in [10^5, 2*10^5] vs exact O(p) Legendre
    # ------------------------------------------------------------------
    small_curves = [
        (100003, 1, 7),
        (109987, 3, 5),
        (119993, 2, 11),
        (129971, 5, 3),
        (139999, 7, 13),
        (149993, 11, 2),
        (159979, 4, 9),
        (169991, 6, 17),
        (179999, 8, 1),
        (199999, 13, 19),
    ]
    small_exact_matches = 0
    small_max_ratio = 0.0
    for p, a, b in small_curves:
        assert is_prime(p) and (4 * pow(a, 3, p) + 27 * b * b) % p != 0
        n_leg = legendre_point_count(a, b, p)
        n_bsgs, ops, _ = mestre_shanks_count(a, b, p, rng)
        if n_bsgs == n_leg:
            small_exact_matches += 1
        p14 = p ** 0.25
        tot_ops = ops["add"] + ops["dbl"]
        small_max_ratio = max(small_max_ratio, tot_ops / p14)

    # ------------------------------------------------------------------
    # (b) 10 inline curves in p in [10^8, 10^10]
    # ------------------------------------------------------------------
    large_curves = [
        (100000007, 1, 7),
        (214748353, 3, 5),
        (400000009, 2, 11),
        (750000007, 5, 3),
        (1000000007, 7, 13),
        (2147483647, 11, 2),
        (3500000011, 4, 9),
        (5000000029, 6, 17),
        (7500000031, 8, 1),
        (9999999929, 13, 19),
    ]
    large_hasse_ok = 0
    large_pts20_ok = 0
    large_adds_lt_4p14 = 0
    large_total_lt_4p14 = 0
    large_speedup_gt_1e5 = 0
    large_records = []

    for p, a, b in large_curves:
        assert is_prime(p) and 10**8 <= p <= 10**10
        assert (4 * pow(a, 3, p) + 27 * b * b) % p != 0
        n_bsgs, ops, used_tw = mestre_shanks_count(a, b, p, rng)

        # Hasse bound check
        hasse_ok = abs(p + 1 - n_bsgs) <= math.isqrt(4 * p)
        if hasse_ok:
            large_hasse_ok += 1

        # Verify [N]P_i = O on 20 random points using unreduced double-and-add
        pts_ok = 0
        for _ in range(20):
            pt = random_point(a, b, p, rng)
            if ec_mul_unreduced(n_bsgs, pt, a, p) is None:
                pts_ok += 1
        if pts_ok == 20:
            large_pts20_ok += 1

        p14 = p ** 0.25
        adds_only = ops["add"]
        tot_ops = ops["add"] + ops["dbl"]
        if adds_only < 4.0 * p14:
            large_adds_lt_4p14 += 1
        if tot_ops < 4.0 * p14:
            large_total_lt_4p14 += 1
        speedup = p / tot_ops
        if speedup > 1e5:
            large_speedup_gt_1e5 += 1

        large_records.append({
            "p": p,
            "order": n_bsgs,
            "p14": p14,
            "adds": adds_only,
            "dbls": ops["dbl"],
            "tot_ops": tot_ops,
            "adds_ratio": round(adds_only / p14, 4),
            "tot_ratio": round(tot_ops / p14, 4),
            "speedup": round(speedup, 1),
            "used_twist": used_tw,
        })

    # ------------------------------------------------------------------
    # (c) Explicit quadratic-twist disambiguation check:
    # Curve y^2 = x^3 - x mod 100003 has rational 2-torsion point (0, 0) of order 2;
    # forcing P = (0, 0) leaves ~632 candidates in Hasse interval, cleanly resolved
    # via quadratic-twist disambiguation and matching exact Legendre count!
    # ------------------------------------------------------------------
    p_tw = 100003
    n_tw_leg = legendre_point_count(-1 % p_tw, 0, p_tw)
    n_tw_bsgs, _ops_tw, twist_exercised = mestre_shanks_count(
        -1 % p_tw, 0, p_tw, rng, force_first_point=(0, 0)
    )
    twist_disambig_ok = twist_exercised and (n_tw_bsgs == n_tw_leg)

    elapsed = time.perf_counter() - t0

    max_large_adds_ratio = max(r["adds_ratio"] for r in large_records)
    max_large_tot_ratio = max(r["tot_ratio"] for r in large_records)
    mean_large_tot_ratio = round(sum(r["tot_ratio"] for r in large_records) / len(large_records), 4)
    min_large_speedup = min(r["speedup"] for r in large_records)
    max_large_speedup = max(r["speedup"] for r in large_records)

    all_ok = (
        small_exact_matches == 10
        and large_hasse_ok == 10
        and large_pts20_ok == 10
        and large_adds_lt_4p14 == 10
        and large_total_lt_4p14 == 10
        and large_speedup_gt_1e5 == 10
        and twist_disambig_ok
    )

    out = {
        "task": "T-8596",
        "small_curves_tested": 10,
        "small_legendre_exact_matches": small_exact_matches,
        "small_max_tot_ops_over_p14": round(small_max_ratio, 4),
        "large_curves_tested": 10,
        "large_hasse_bound_passed": large_hasse_ok,
        "large_20pt_unreduced_passed": large_pts20_ok,
        "large_adds_lt_4p14_passed": large_adds_lt_4p14,
        "large_total_ops_lt_4p14_passed": large_total_lt_4p14,
        "large_speedup_gt_1e5_passed": large_speedup_gt_1e5,
        "large_max_adds_over_p14": max_large_adds_ratio,
        "large_max_tot_ops_over_p14": max_large_tot_ratio,
        "large_mean_tot_ops_over_p14": mean_large_tot_ratio,
        "large_min_speedup_vs_legendre": min_large_speedup,
        "large_max_speedup_vs_legendre": max_large_speedup,
        "twist_disambiguation_exercised": twist_exercised,
        "twist_disambiguation_exact_match": twist_disambig_ok,
        "all_checks_passed": all_ok,
    }
    for idx, r in enumerate(large_records, 1):
        out[f"L{idx}_p"] = r["p"]
        out[f"L{idx}_order"] = r["order"]
        out[f"L{idx}_tot_ops"] = r["tot_ops"]
        out[f"L{idx}_tot_over_p14"] = r["tot_ratio"]

    print(f"Completed T-8596 verification in {elapsed:.2f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
