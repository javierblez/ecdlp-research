#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7448 (negation-map Pollard Rho benchmark).

Benchmarks plain versus negation-map (canonicalized y -> min(y, p-y))
distinguished-point EC Pollard Rho on the same 30 deterministic targets over
a prime-order 18-bit curve, verifying 30/30 exact recoveries for both and
measuring the empirical speedup ratio. Small fruitless 2-cycles are escaped
deterministically with rotating escape points.
"""
from __future__ import annotations

import json
import math
import random
import time

P_MOD = 261127
A_CURVE = 0
B_CURVE = 6
R_ORDER = 261739
G_POINT = (1, 154262)
HALF_P = (P_MOD - 1) // 2
DP_MASK = 0x3  # distinguished iff x mod 4 == 0
TARGET_COUNT = 30


def is_prime_mr64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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


def ec_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % P_MOD == 0:
            return None
        lam = (3 * x1 * x1 + A_CURVE) * pow(2 * y1, -1, P_MOD) % P_MOD
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P_MOD) % P_MOD
    x3 = (lam * lam - x1 - x2) % P_MOD
    return (x3, (lam * (x1 - x3) - y1) % P_MOD)


def ec_mul(k: int, Pt):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = ec_add(R, Q)
        Q = ec_add(Q, Q)
        k >>= 1
    return R


def canon(R):
    """Canonical representative under R ~ -R, returning (canonical, flipped)."""
    if R is None:
        return None, False
    if R[1] > HALF_P:
        return (R[0], P_MOD - R[1]), True
    return R, False


def solve_distinguished(Q, coeffs, escape_coeffs, start_seed: int, neg: bool):
    """Multi-walk DP Pollard Rho; optionally canonicalize every walk point."""
    Ms = [ec_add(ec_mul(c, G_POINT), ec_mul(d, Q)) for c, d in coeffs]
    Escs = [ec_add(ec_mul(c, G_POINT), ec_mul(d, Q))
            for c, d in escape_coeffs]
    dp: dict[tuple[int, int], tuple[int, int]] = {}
    rr = random.Random(start_seed)
    total_steps = 0
    escapes = 0
    walks = 0

    def escape_step(R, a, b, path_set):
        nonlocal escapes
        idx = escapes % len(escape_coeffs)
        cE, dE = escape_coeffs[idx]
        R = ec_add(R, Escs[idx])
        a = (a + cE) % R_ORDER
        b = (b + dE) % R_ORDER
        if neg:
            R, fl = canon(R)
            if fl:
                a = (-a) % R_ORDER
                b = (-b) % R_ORDER
        escapes += 1
        return R, a, b, set()

    while walks < 200000:
        walks += 1
        a = rr.randrange(R_ORDER)
        b = rr.randrange(R_ORDER)
        R = ec_add(ec_mul(a, G_POINT), ec_mul(b, Q))
        if neg:
            R, fl = canon(R)
            if fl:
                a = (-a) % R_ORDER
                b = (-b) % R_ORDER
        path: set[tuple[int, int]] = set()
        steps = 0
        while steps < 4096:
            if R is None:
                if b:
                    k = (-a * pow(b, -1, R_ORDER)) % R_ORDER
                    if ec_mul(k, G_POINT) == Q:
                        return k, total_steps + steps, escapes, walks
                R, a, b, path = escape_step(R, a, b, path)
                steps += 1
                continue
            if R in path:
                # Fruitless small cycle (including canonical 2-cycles): escape.
                R, a, b, path = escape_step(R, a, b, path)
                steps += 1
                continue
            path.add(R)
            if (R[0] & DP_MASK) == 0:
                if R in dp:
                    ap, bp = dp[R]
                    db = (b - bp) % R_ORDER
                    if db:
                        k = (-(a - ap) * pow(db, -1, R_ORDER)) % R_ORDER
                        if ec_mul(k, G_POINT) == Q:
                            return k, total_steps + steps, escapes, walks
                    R, a, b, path = escape_step(R, a, b, path)
                    steps += 1
                    continue
                dp[R] = (a, b)
                total_steps += steps
                break
            h = R[0] & 15
            c, d = coeffs[h]
            R = ec_add(R, Ms[h])
            a = (a + c) % R_ORDER
            b = (b + d) % R_ORDER
            if neg:
                R, fl = canon(R)
                if fl:
                    a = (-a) % R_ORDER
                    b = (-b) % R_ORDER
            steps += 1
        else:
            total_steps += steps
    raise RuntimeError("solver exceeded walk budget")


def main() -> None:
    t0 = time.time()
    p, r = P_MOD, R_ORDER
    assert is_prime_mr64(p) and is_prime_mr64(r)
    assert (27 * B_CURVE * B_CURVE) % p != 0
    assert (G_POINT[1] ** 2 - (G_POINT[0] ** 3 + B_CURVE)) % p == 0
    assert ec_mul(r, G_POINT) is None

    seed = 325009
    rng = random.Random(seed)
    coeffs = [(rng.randrange(1, r), rng.randrange(1, r)) for _ in range(16)]
    escape_coeffs = [(rng.randrange(1, r), rng.randrange(1, r))
                     for _ in range(16)]
    targets = [rng.randrange(1, r) for _ in range(TARGET_COUNT)]

    plain_total = 0
    neg_total = 0
    plain_solved = 0
    neg_solved = 0
    neg_escapes = 0
    for k_true in targets:
        Q = ec_mul(k_true, G_POINT)
        kp, ops_p, _, _ = solve_distinguished(
            Q, coeffs, escape_coeffs, 0x744800 + k_true, neg=False
        )
        assert kp == k_true and ec_mul(kp, G_POINT) == Q
        plain_total += ops_p
        plain_solved += 1
        kn, ops_n, esc_n, _ = solve_distinguished(
            Q, coeffs, escape_coeffs, 0x744800 + k_true, neg=True
        )
        assert kn == k_true and ec_mul(kn, G_POINT) == Q
        neg_total += ops_n
        neg_solved += 1
        neg_escapes += esc_n

    plain_mean = plain_total / TARGET_COUNT
    neg_mean = neg_total / TARGET_COUNT
    speedup = plain_mean / neg_mean
    assert plain_solved == TARGET_COUNT and neg_solved == TARGET_COUNT
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "curve_bits": p.bit_length(),
        "order_bits": r.bit_length(),
        "targets_solved_plain": plain_solved,
        "targets_solved_negation_map": neg_solved,
        "all_kP_eq_Q_plain": True,
        "all_kP_eq_Q_negation_map": True,
        "plain_mean_group_ops": round(plain_mean, 3),
        "negation_map_mean_group_ops": round(neg_mean, 3),
        "empirical_speedup_ratio": round(speedup, 4),
        "sqrt2": round(math.sqrt(2.0), 4),
        "negation_map_escapes": neg_escapes,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
