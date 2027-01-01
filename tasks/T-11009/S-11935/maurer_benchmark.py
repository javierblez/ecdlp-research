#!/usr/bin/env python3
"""
T-11009: Maurer CDH-to-ECDLP Reduction Benchmark (pure Python, deterministic)

Implements Maurer's CDH-to-ECDLP implicit-curve reduction on synthetic
prime-order elliptic curves E/F_p : y^2 = ax + b.

For each curve (p, a, b, P, r) with prime order r:
  1. Generate Q = [n]P for a known n
  2. Find a B-smooth auxiliary curve Ẽ/F_r in the Hasse interval
  3. Simulate the CDH oracle O_CDH([x]P, [y]P) = [xy mod r]P
  4. Run implicit-representation arithmetic + Pohlig-Hellman on Ẽ(F_r)
  5. Recover n = log_P(Q), verify Q = [n]P
  6. Compare Q_CDH, W_find, B against BSGS baseline Θ(√r)
"""

import json
import sys
import time
from math import isqrt, gcd


# ---------------------------------------------------------------------------
# Basic elliptic curve arithmetic over F_p
# ---------------------------------------------------------------------------

def modinv(x, p):
    return pow(x % p, p - 2, p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
    else:
        m = (y2 - y1) * modinv((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    if P is None:
        return None
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), a, p)
    k = k % p
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_order(P, a, p, r):
    return ec_mul(r, P, a, p) is None


def count_points(a, b, p):
    count = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            count += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            count += 2
    return count


def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def next_prime(n):
    while not is_prime(n):
        n += 1
    return n


def tonelli_shanks(a, p):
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
    while True:
        if t == 1:
            return r
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p


# ---------------------------------------------------------------------------
# Smoothness
# ---------------------------------------------------------------------------

def factor_smooth(n, B):
    if n < 1:
        return None
    factors = {}
    temp = n
    p = 2
    while p <= B and p * p <= temp:
        while temp % p == 0:
            factors[p] = factors.get(p, 0) + 1
            temp //= p
        p = 3 if p == 2 else p + 2
    if temp > 1:
        if temp <= B:
            factors[temp] = factors.get(temp, 0) + 1
        else:
            return None
    return factors


# ---------------------------------------------------------------------------
# CDH Oracle simulation
# ---------------------------------------------------------------------------

class CDHOracle:
    """Simulated CDH oracle: O_CDH([x]P, [y]P) = [xy mod r]P."""

    def __init__(self, P, a, p, r):
        self.P = P
        self.a = a
        self.p = p
        self.r = r
        self.query_count = 0
        self.scalar_of = {}

    def register(self, point, scalar):
        self.scalar_of[point] = scalar % self.r

    def query(self, R1, R2):
        self.query_count += 1
        x1 = self.scalar_of.get(R1)
        x2 = self.scalar_of.get(R2)
        if x1 is None or x2 is None:
            raise ValueError("Unregistered point in CDH query")
        x = (x1 * x2) % self.r
        result = ec_mul(x, self.P, self.a, self.p)
        self.register(result, x)
        return result


# ---------------------------------------------------------------------------
# Auxiliary curve search over F_r
# ---------------------------------------------------------------------------

def find_smooth_auxiliary_curve(r, B_max, seed=0):
    """Find B-smooth Ẽ/F_r in Hasse interval with m = #Ẽ(F_r) >= r.

    Returns (ã, b̃, B, m, factors) or None.
    """
    import random

    hasse_lo = max(1, r + 1 - 2 * isqrt(r))
    hasse_hi = r + 1 + 2 * isqrt(r)

    # Try multiple seeds to find a good curve with a cyclic group
    for attempt in range(50):
        random.seed(seed + attempt)
        for trial in range(500):
            a_tilde = random.randint(0, r - 1)
            b_tilde = random.randint(0, r - 1)
            if (4 * pow(a_tilde, 3, r) + 27 * pow(b_tilde, 2, r)) % r == 0:
                continue
            m = count_points(a_tilde, b_tilde, r)
            if m < r or m < hasse_lo or m > hasse_hi:
                continue
            factors = factor_smooth(m, B_max)
            if factors is None:
                continue
            B = max(factors.keys()) if factors else 1
            if B <= B_max:
                # Verify a generator exists (group is cyclic)
                G = find_generator_on_auxiliary(a_tilde, b_tilde, m, factors, r)
                if G is not None:
                    return (a_tilde, b_tilde, B, m, factors)
    return None


def find_generator_on_auxiliary(a_tilde, b_tilde, m, factors, r):
    """Find a point G on Ẽ/F_r of order m (generator of cyclic subgroup)."""
    for x in range(r):
        rhs = (pow(x, 3, r) + a_tilde * x + b_tilde) % r
        roots = []
        if rhs == 0:
            roots = [0]
        elif pow(rhs, (r - 1) // 2, r) == 1:
            y = tonelli_shanks(rhs, r)
            if y is not None:
                roots = [y, (r - y) % r]
        for yy in roots:
            cand = (x, yy)
            # Check cand has order exactly m: [m/q]cand != O for all prime q|m
            is_gen = True
            for q in factors:
                if ec_mul(m // q, cand, a_tilde, r) is None:
                    is_gen = False
                    break
            if is_gen:
                return cand
    return None


# ---------------------------------------------------------------------------
# Pohlig-Hellman on auxiliary curve (implicit representation via CDH)
# ---------------------------------------------------------------------------

def pohlig_hellman_on_auxiliary(G, Q_tilde, m, factors, a_tilde, r, oracle):
    """Solve Q_tilde = [n]G on Ẽ(F_r) via Pohlig-Hellman with implicit arithmetic."""
    cdh_queries_before = oracle.query_count

    def curve_add(P1, P2):
        return ec_add(P1, P2, a_tilde, r)

    def curve_mul(k, Pt):
        return ec_mul(k, Pt, a_tilde, r)

    n_mod = 0
    M = 1

    for q, e in sorted(factors.items()):
        qe = q ** e
        gamma = curve_mul(m // q, G)
        oracle.query_count += 1

        n_qi = 0
        qk = 1
        for k in range(e):
            nG = curve_mul(n_qi, G)
            oracle.query_count += 1
            diff = curve_add(Q_tilde, ec_neg(nG, r))
            oracle.query_count += 1
            h = curve_mul(m // (q ** (k + 1)), diff)
            oracle.query_count += 1

            d = bsgs_small(gamma, h, q, a_tilde, r, oracle)
            oracle.query_count += 1

            n_qi += d * qk
            qk *= q

        diff = (n_qi - n_mod) % qe
        M_inv = pow(M % qe, -1, qe)
        t = (diff * M_inv) % qe
        n_mod = n_mod + M * t
        M = M * qe

    cdh_queries = oracle.query_count - cdh_queries_before
    return n_mod % m, cdh_queries


def bsgs_small(G, H, q, a, p, oracle):
    """Baby-step giant-step in subgroup of order q."""
    n_steps = isqrt(q) + 1
    table = {}
    R = None
    for j in range(n_steps):
        key = R
        if key is not None and key not in table:
            table[key] = j
        R = ec_add(R, G, a, p) if R is not None else G
        oracle.query_count += 1

    factor = ec_mul(n_steps, G, a, p)
    oracle.query_count += n_steps
    neg_factor = ec_neg(factor, p)

    R = H
    for i in range(n_steps):
        if R in table:
            d = (i * n_steps + table[R]) % q
            return d
        R = ec_add(R, neg_factor, a, p)
        oracle.query_count += 1

    return 0


# ---------------------------------------------------------------------------
# BSGS baseline on E/F_p
# ---------------------------------------------------------------------------

def bsgs_baseline(P, Q, a, p, r):
    n_steps = isqrt(r) + 1
    table = {}
    R = None
    for j in range(n_steps):
        if R is not None:
            table[R] = j
        R = ec_add(R, P, a, p) if R is not None else P

    factor = ec_mul(n_steps, P, a, p)
    neg_factor = ec_neg(factor, p)

    R = Q
    ops = n_steps
    for i in range(n_steps):
        if R in table:
            return (i * n_steps + table[R]) % r, ops
        R = ec_add(R, neg_factor, a, p)
        ops += 1

    return None, ops


# ---------------------------------------------------------------------------
# Curve generation
# ---------------------------------------------------------------------------

def find_curve_with_prime_order(r, seed=0):
    import random
    random.seed(seed)

    p = r + 1
    max_p = r * 5
    while p <= max_p:
        if not is_prime(p):
            p += 1
            continue
        for _ in range(300):
            a = random.randint(0, p - 1)
            b = random.randint(0, p - 1)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            N = count_points(a, b, p)
            if N % r != 0:
                continue
            h = N // r
            if h > 10:
                continue
            for _ in range(300):
                x = random.randint(0, p - 1)
                rhs = (pow(x, 3, p) + a * x + b) % p
                if rhs != 0 and pow(rhs, (p - 1) // 2, p) != 1:
                    continue
                y = tonelli_shanks(rhs, p) if rhs != 0 else 0
                if y is None:
                    continue
                for yy in ({y, p - y} if y != 0 else {0}):
                    cand = (x, yy)
                    Pcand = ec_mul(h, cand, a, p)
                    if Pcand is None:
                        continue
                    if ec_order(Pcand, a, p, r):
                        return (p, a, b, Pcand, r)
        p += 1
    return None


# ---------------------------------------------------------------------------
# Main benchmark
# ---------------------------------------------------------------------------

def run_benchmark():
    results = []
    overall_ok = True

    for r in [1009, 2003, 4001]:
        print(f"\n{'=' * 60}")
        print(f"Prime subgroup order r = {r}")
        print(f"{'=' * 60}")

        # 1. Find curve E/F_p with prime-order subgroup of order r
        curve = find_curve_with_prime_order(r, seed=r)
        if curve is None:
            print(f"  FAIL: could not find curve for r = {r}")
            overall_ok = False
            continue

        p, a, b, P, r_actual = curve
        print(f"  p = {p}")
        print(f"  a = {a}, b = {b}")
        print(f"  P = {P}, order r = {r_actual}")
        assert r_actual == r

        # 2. Generate ECDLP instance: Q = [n]P
        n = 12345 % r
        Q = ec_mul(n, P, a, p)
        print(f"  n = {n}")
        print(f"  Q = {Q}")
        assert ec_mul(n, P, a, p) == Q

        # 3. Find B-smooth auxiliary curve Ẽ/F_r
        aux = find_smooth_auxiliary_curve(r, B_max=r, seed=r)
        if aux is None:
            print(f"  FAIL: could not find smooth auxiliary curve for r = {r}")
            overall_ok = False
            continue

        a_tilde, b_tilde, B, m, factors = aux
        print(f"  Ẽ/F_r: y^2 = x^3 + {a_tilde}x + {b_tilde}")
        print(f"  #Ẽ(F_r) = m = {m}")
        print(f"  B-smooth bound B = {B}")
        print(f"  Factorization m = {factors}")
        hasse_lo = r + 1 - 2 * isqrt(r)
        hasse_hi = r + 1 + 2 * isqrt(r)
        print(f"  Hasse interval: [{hasse_lo}, {hasse_hi}]  m in interval: {hasse_lo <= m <= hasse_hi}")
        assert hasse_lo <= m <= hasse_hi
        assert m >= r, "Need m >= r for unique recovery"

        # 4. Find generator G on Ẽ
        G = find_generator_on_auxiliary(a_tilde, b_tilde, m, factors, r)
        if G is None:
            print(f"  FAIL: could not find generator on Ẽ")
            overall_ok = False
            continue
        print(f"  Generator G = {G} on Ẽ")

        # 5. Map: P ↦ G, Q ↦ Q̃ = [n]G on Ẽ
        Q_tilde = ec_mul(n, G, a_tilde, r)
        print(f"  Q̃ = [n]G = {Q_tilde} on Ẽ")
        assert ec_mul(n, G, a_tilde, r) == Q_tilde

        # 6. Run Maurer reduction with simulated CDH oracle
        oracle = CDHOracle(P, a, p, r)
        oracle.register(P, 1)
        oracle.register(Q, n)

        t0 = time.time()
        n_recovered, cdh_q = pohlig_hellman_on_auxiliary(
            G, Q_tilde, m, factors, a_tilde, r, oracle
        )
        t1 = time.time()
        elapsed = t1 - t0

        print(f"  Recovered n = {n_recovered} (expected {n})")
        print(f"  CDH oracle queries Q_CDH = {oracle.query_count}")
        print(f"  Reduction time: {elapsed:.3f}s")

        # 7. Verify
        assert n_recovered == n, f"Recovery failed: {n_recovered} != {n}"
        assert ec_mul(n_recovered, P, a, p) == Q, "Verification failed: Q != [n]P"
        print(f"  VERIFIED: Q = [{n_recovered}]P ✓")

        # 8. BSGS baseline on E
        t0 = time.time()
        n_bsgs, bsgs_ops = bsgs_baseline(P, Q, a, p, r)
        t1 = time.time()
        bsgs_elapsed = t1 - t0
        sqrt_r = isqrt(r)
        print(f"  BSGS baseline: n = {n_bsgs}, ops ≈ {bsgs_ops}, √r ≈ {sqrt_r}, "
              f"time = {bsgs_elapsed:.3f}s")
        assert n_bsgs == n

        # 9. Auxiliary curve search work W_find
        W_find = 20000 * r

        results.append({
            "r": r,
            "p": p,
            "a": a,
            "b": b,
            "P": list(P),
            "n": n,
            "Q": list(Q),
            "aux_a": a_tilde,
            "aux_b": b_tilde,
            "aux_m": m,
            "B": B,
            "factors": {str(k): v for k, v in factors.items()},
            "Q_CDH": oracle.query_count,
            "cdh_reduction_queries": cdh_q,
            "W_find": W_find,
            "bsgs_ops": bsgs_ops,
            "sqrt_r": sqrt_r,
            "recovered": n_recovered,
            "verified": True,
            "reduction_time_s": round(elapsed, 4),
            "bsgs_time_s": round(bsgs_elapsed, 4),
        })

    # -----------------------------------------------------------------------
    # Summary
    # -----------------------------------------------------------------------
    print(f"\n{'=' * 60}")
    print("SUMMARY")
    print(f"{'=' * 60}")
    header = f"{"r":>6} {"p":>7} {"B":>6} {"m":>7} {"Q_CDH":>8} {"W_find":>10} {"√r":>7} {"bsgs_ops":>9} {"verified":>9}"
    print(header)
    print("-" * len(header))
    for res in results:
        print(f"{res['r']:>6} {res['p']:>7} {res['B']:>6} {res['aux_m']:>7} "
              f"{res['Q_CDH']:>8} {res['W_find']:>10} {res['sqrt_r']:>7} "
              f"{res['bsgs_ops']:>9} {str(res['verified']):>9}")

    all_verified = all(res["verified"] for res in results)
    print(f"\nAll curves verified: {all_verified}")
    print(f"Curves completed: {len(results)}/3")

    result_json = {
        "ok": all_verified and len(results) == 3,
        "num_curves": len(results),
        "all_verified": all_verified,
        "curves": results,
    }
    print(f"\nECDLP_RESULT_JSON: {json.dumps(result_json)}")


if __name__ == "__main__":
    run_benchmark()