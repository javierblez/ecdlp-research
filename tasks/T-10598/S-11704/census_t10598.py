#!/usr/bin/env python3
"""Deterministic Maurer-Wolf smoothness census for T-10598.

For each prime r in {47, 17, 5, 101, 257}, draws 50 deterministic short
Weierstrass curves y^2 = x^3 + a*x + b over F_r using SHA-256-derived
coefficients (redrawing deterministically on discriminant zero), computes
#E_aux(F_r) by the Legendre-symbol sum, independently cross-checks by brute
force point enumeration and [N]P = O for every affine point, factors N by
trial division to get the largest prime factor q, and counts seeds with
q^2 < r.  Uses only the Python standard library; final stdout line is
ECDLP_RESULT_JSON: <json> with scalar-only top-level values.
"""
import hashlib
import json

PRIMES = (47, 17, 5, 101, 257)
SEEDS = 50


def sha_coeffs(r: int, seed_index: int, attempt: int):
    msg = ("T-10598|r=%d|seed=%d|attempt=%d" % (r, seed_index, attempt)).encode()
    h = hashlib.sha256(msg).digest()
    val = int.from_bytes(h, "big")
    a = val % r
    b = (val // r) % r
    return a, b


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def point_count_legendre(r: int, a: int, b: int) -> int:
    s = 0
    for x in range(r):
        rhs = (x * x % r * x + a * x + b) % r
        s += legendre(rhs, r)
    return r + 1 + s


def point_count_bruteforce(r: int, a: int, b: int):
    pts = []
    for x in range(r):
        rhs = (x * x % r * x + a * x + b) % r
        for y in range(r):
            if (y * y - rhs) % r == 0:
                pts.append((x, y))
    return len(pts) + 1, pts


def add_point(P, Q, a: int, r: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % r == 0:
            return None
        lam = ((3 * x1 * x1 + a) % r) * pow((2 * y1) % r, -1, r) % r
    else:
        lam = ((y2 - y1) % r) * pow((x2 - x1) % r, -1, r) % r
    x3 = (lam * lam - x1 - x2) % r
    y3 = (lam * (x1 - x3) - y1) % r
    return (x3, y3)


def mul_point(k: int, P, a: int, r: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = add_point(R, Q, a, r)
        Q = add_point(Q, Q, a, r)
        k >>= 1
    return R


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def largest_prime_factor(n: int) -> int:
    m = n
    q = 1
    d = 2
    while d * d <= m:
        while m % d == 0:
            q = max(q, d)
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        q = max(q, m)
    return q


def main() -> int:
    result = {
        "ok": False,
        "task": "T-10598",
        "seeds_per_prime": SEEDS,
        "primes": ",".join(str(r) for r in PRIMES),
        "discriminant_redraws_total": 0,
        "point_order_checks": 0,
        "violations": 0,
    }
    all_ok = True
    for r in PRIMES:
        q_values = []
        smooth = 0
        redraws = 0
        point_counts = []
        for seed in range(SEEDS):
            attempt = 0
            while True:
                a, b = sha_coeffs(r, seed, attempt)
                disc = (4 * pow(a, 3, r) + 27 * pow(b, 2, r)) % r
                if disc != 0:
                    break
                attempt += 1
                redraws += 1
            N_leg = point_count_legendre(r, a, b)
            N_bf, pts = point_count_bruteforce(r, a, b)
            if N_leg != N_bf:
                result["violations"] += 1
                all_ok = False
            # Lagrange check: every affine point is annihilated by N.
            for P in pts:
                result["point_order_checks"] += 1
                if mul_point(N_leg, P, a, r) is not None:
                    result["violations"] += 1
                    all_ok = False
            q = largest_prime_factor(N_leg)
            if N_leg % q != 0 or not is_prime(q):
                result["violations"] += 1
                all_ok = False
            if q * q < r:
                smooth += 1
            q_values.append(q)
            point_counts.append(N_leg)
        result["discriminant_redraws_total"] += redraws
        key = "r%d" % r
        result["q_values_%s" % key] = ",".join(str(q) for q in q_values)
        result["point_counts_%s" % key] = ",".join(str(n) for n in point_counts)
        result["smooth_count_%s" % key] = smooth
        result["total_seeds_%s" % key] = SEEDS
        result["redraws_%s" % key] = redraws
        result["smooth_fraction_%s" % key] = smooth / SEEDS
        result["min_q_%s" % key] = min(q_values)
        result["max_q_%s" % key] = max(q_values)
        if smooth < 0 or smooth > SEEDS:
            result["violations"] += 1
            all_ok = False
    result["ok"] = all_ok and result["violations"] == 0
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
