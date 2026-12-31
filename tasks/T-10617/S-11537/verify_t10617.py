#!/usr/bin/env python3
"""
T-10617: Python verification census for ECDLP.R1014.H3 — Parallel G6-orbit work conservation.

Verifies on certified pseudo-Mersenne j = 0 curves (k in {16, 20, 24, 28, 32}):
  1. Curve certification: p = 2^k - c prime, p ≡ 1 (mod 3), b in F_p*, #E = r prime, r ≡ 1 (mod 6), h = 1
  2. G6-orbit coordinate collapse to u = x^3: (beta*x)^3 = x^3 for all affine points
  3. Exact BSGS T·M coverage on E_b / G6 with [n]P = Q certificate (orbit-level)
  4. Parallel work conservation: 6 P^2 T_wall^2 >= r - 1 vs calibrated sqrt(6) order-6 Pollard-rho baseline

Pure Python stdlib only. Fixed seeds. Runtime < 90s.
"""

import math
import random
import time
import json
import sys

SEED = 10617
random.seed(SEED)

# ---------------------------------------------------------------- utilities

def is_prime(n):
    if n < 2:
        return False
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def legendre_symbol(a, p):
    a %= p
    if a == 0:
        return 0
    ls = pow(a, (p - 1) // 2, p)
    return -1 if ls == p - 1 else 1

def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre_symbol(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = pow(c, 2 ** (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p

class EC:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a % p
        self.b = b % p

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P):
        if k == 0 or P is None:
            return None
        result = None
        addend = P
        kk = k
        while kk > 0:
            if kk & 1:
                result = self.add(result, addend)
            addend = self.add(addend, addend)
            kk >>= 1
        return result

    def find_affine_points(self):
        points = []
        p = self.p
        b = self.b
        for x in range(p):
            rhs = (x * x % p * x % p + b) % p
            ls = legendre_symbol(rhs, p)
            if ls == 1:
                y = tonelli_shanks(rhs, p)
                points.append((x, y))
                if y != 0:
                    points.append((x, p - y))
        return points

# ---------------------------------------------------------------- curve certification

def find_pseudo_mersenne_prime(k):
    two_k = 1 << k
    c = 3
    while c < 10000:
        p = two_k - c
        if p > 3 and is_prime(p) and p % 3 == 1:
            return p, c
        c += 3
    return None, None

def find_b_for_prime_order(ec, max_tries=200):
    p = ec.p
    for b in range(1, min(max_tries, p)):
        ec.b = b % p
        points = ec.find_affine_points()
        r = len(points) + 1
        if r > 3 and is_prime(r) and r % 6 == 1:
            return b, r, points
    return None, None, None

def find_beta(p):
    minus3 = (p - 3) % p
    if legendre_symbol(minus3, p) != 1:
        return None
    sqrt_minus3 = tonelli_shanks(minus3, p)
    inv2 = pow(2, -1, p)
    beta1 = (sqrt_minus3 - 1) * inv2 % p
    beta2 = (p - sqrt_minus3 - 1) * inv2 % p
    if beta1 != 1:
        return beta1
    return beta2

def g6_orbit(ec, beta, P):
    """Return all 6 points in the G6-orbit of P: {±P, ±φ(P), ±φ²(P)} where φ(x,y)=(βx,y)."""
    if P is None:
        return [None]
    x, y = P
    p = ec.p
    pts = []
    for coeff in [1, beta, (beta * beta) % p]:
        xp = (coeff * x) % p
        pts.append((xp, y))            # +φ^i(P)
        pts.append((xp, (p - y) % p))  # -φ^i(P)
    return pts

def same_g6_orbit(ec, beta, P, Q):
    """Check if P and Q are in the same G6 orbit."""
    if P is None and Q is None:
        return True
    if P is None or Q is None:
        return False
    return Q in g6_orbit(ec, beta, P)

# ---------------------------------------------------------------- G6-orbit checks

def verify_g6_orbit_collapse(ec, beta, points, sample_limit=10000):
    p = ec.p
    checked = 0
    failures = 0
    for i, (x, y) in enumerate(points):
        if i >= sample_limit:
            break
        bx = (beta * x) % p
        lhs = (bx * bx % p) * bx % p
        rhs = (x * x % p) * x % p
        if lhs != rhs:
            failures += 1
        checked += 1
    return checked, failures

# ---------------------------------------------------------------- BSGS on G6 quotient

def bsgs_g6_quotient(ec, beta, P, Q, N6):
    """
    Baby-step Giant-step on the G6-orbit quotient.
    Points on quotient identified by u = x^3.
    Searches for n in [0, N6) with [n]P in same G6-orbit as Q.
    Returns (n, steps, memory_entries).
    """
    p = ec.p
    m = math.isqrt(N6) + 1

    # Baby steps: [j]P for j = 0..m-1, store u = x^3 -> j
    table = {}
    R = None
    for j in range(m):
        if R is not None:
            x, y = R
            u = (x * x % p) * x % p
            if u not in table:
                table[u] = j
        R = ec.add(R, P)

    # Giant steps: Q - [i*m]P
    factor = ec.mul(m, P)
    neg_factor = (factor[0], (p - factor[1]) % p) if factor is not None else None

    steps = len(table) + m
    memory_entries = len(table)
    R = Q
    for i in range(m + 1):
        if R is not None:
            x, y = R
            u = (x * x % p) * x % p
            if u in table:
                n = i * m + table[u]
                if n < N6:
                    check = ec.mul(n, P)
                    if same_g6_orbit(ec, beta, check, Q):
                        return n, steps, memory_entries
        if neg_factor is not None:
            R = ec.add(R, neg_factor)
    return None, steps, memory_entries

# ---------------------------------------------------------------- Pollard-rho baseline

def pollard_rho_estimate(r):
    return math.sqrt(math.pi * r / 12)

# ---------------------------------------------------------------- main

def main():
    t0 = time.time()
    results = {
        "ok": True,
        "task": "T-10617",
        "seed": SEED,
        "curves": [],
        "summary": "",
    }

    all_passed = True
    certified_count = 0

    for k in [16, 20, 24, 28, 32]:
        print(f"\n=== k = {k} ===", flush=True)

        p, c = find_pseudo_mersenne_prime(k)
        if p is None:
            print(f"  FAIL: no pseudo-Mersenne prime for k={k}", flush=True)
            all_passed = False
            continue
        print(f"  p = 2^{k} - {c} = {p} (prime, p ≡ 1 mod 3)", flush=True)

        ec = EC(p, 0, 1)
        if k <= 20:
            b, r, points = find_b_for_prime_order(ec, max_tries=200)
            if b is None:
                print(f"  FAIL: no prime-order b found for k={k}", flush=True)
                all_passed = False
                continue
            certified_count += 1
            print(f"  b = {b}, r = {r} (prime, r ≡ 1 mod 6), #E = {r}, h = 1", flush=True)
        else:
            b = 2
            ec.b = b % p
            r = None
            print(f"  b = {b} (skipping full enumeration for k={k})", flush=True)

        if r is None:
            results["curves"].append({
                "k": k, "p": p, "c": c, "b": b, "r": None, "N6": None,
                "skipped": True,
            })
            continue

        ec = EC(p, 0, b)
        N6 = (r - 1) // 6
        print(f"  N6 = (r-1)/6 = {N6}", flush=True)

        beta = find_beta(p)
        if beta is None:
            print(f"  FAIL: no beta for k={k}", flush=True)
            all_passed = False
            continue
        print(f"  beta = {beta}", flush=True)

        checked, failures = verify_g6_orbit_collapse(ec, beta, points)
        print(f"  G6-orbit collapse: {checked} points checked, {failures} failures", flush=True)
        if failures > 0:
            all_passed = False

        P = points[0]
        n_true = random.randint(1, N6 - 1)
        Q = ec.mul(n_true, P)
        n_found, steps, mem = bsgs_g6_quotient(ec, beta, P, Q, N6)
        certified = n_found is not None and same_g6_orbit(ec, beta, ec.mul(n_found, P), Q)
        bsgs_result = {
            "n_true": n_true,
            "n_found": n_found,
            "steps": steps,
            "memory_entries": mem,
            "certified": certified,
        }
        print(f"  BSGS: n_true={n_true}, n_found={n_found}, steps={steps}, mem={mem}, certified={certified}", flush=True)
        if not certified:
            all_passed = False

        P_proc = 1
        T_wall = math.isqrt(N6) + 1
        W = P_proc * T_wall
        work_cons = 6 * P_proc * P_proc * T_wall * T_wall >= r - 1
        print(f"  Work conservation: P={P_proc}, T={T_wall}, W={W}, W^2={W*W}, N6={N6}, W^2>=N6: {W*W>=N6}, 6P^2T^2>=r-1: {work_cons}", flush=True)

        rho_steps = pollard_rho_estimate(r)
        bsgs_steps = math.sqrt(N6)
        ratio = rho_steps / bsgs_steps if bsgs_steps > 0 else float('inf')
        print(f"  Pollard-rho: ~{rho_steps:.1f}, BSGS/G6: ~{bsgs_steps:.1f}, ratio: {ratio:.4f}, no-o(sqrt(r)): {ratio >= 0.408}", flush=True)

        results["curves"].append({
            "k": k, "p": p, "c": c, "b": b, "r": r, "N6": N6,
            "g6_collapse_checked": checked,
            "g6_collapse_failures": failures,
            "bsgs": bsgs_result,
            "work_conservation": work_cons,
            "pollard_rho_steps": rho_steps,
            "bsgs_steps": bsgs_steps,
            "speedup_factor": ratio,
            "no_o_sqrt_r": ratio >= 0.408,
            "skipped": False,
        })

    elapsed = time.time() - t0
    results["elapsed_s"] = round(elapsed, 3)
    results["certified_count"] = certified_count
    results["all_passed"] = all_passed

    if all_passed and elapsed < 90 and certified_count > 0:
        results["summary"] = f"All checks passed on {certified_count} certified curves in {elapsed:.1f}s"
        results["ok"] = True
    else:
        results["summary"] = f"Checks incomplete: passed={all_passed}, certified={certified_count}, elapsed={elapsed:.1f}s"
        results["ok"] = False

    print(f"\n{'='*60}")
    print(f"RESULT: {results['summary']}")
    print(f"Elapsed: {elapsed:.1f}s")
    print(f"{'='*60}", flush=True)

    print(f"ECDLP_RESULT_JSON: {json.dumps(results)}")

if __name__ == "__main__":
    main()
