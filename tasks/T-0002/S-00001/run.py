#!/usr/bin/env python3
"""Reproducible experiment for T-0002:
Negation-map equivalence classes {P, -P} and fruitless-cycle avoidance on general E(F_p).

Standard library Python 3 only. Deterministic for any fixed --seed.
Compares three Pollard rho variants on the same random prime-order elliptic curves:
  1. Plain Teske r-adding walk (r = 16) on E(F_p)
  2. Naive negation-map walk on {P, -P} (canonical y <= p // 2), measuring 2-cycle stalls
  3. Escaped negation-map walk (BLS-style 2-cycle detection + deterministic fallback step)
"""
from __future__ import annotations

import argparse
import json
import math
import random
from typing import Dict, List, Optional, Tuple

Point = Optional[Tuple[int, int]]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def ec_add(P: Point, Q: Point, a: int, p: int) -> Point:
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


def ec_mul(k: int, P: Point, a: int, p: int) -> Point:
    R: Point = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def legendre(n: int, p: int) -> int:
    return pow(n % p, (p - 1) // 2, p)


def curve_order_small(a: int, b: int, p: int) -> int:
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            total += 1
        elif legendre(rhs, p) == 1:
            total += 2
    return total


def find_generator(a: int, b: int, p: int, rng: random.Random) -> Tuple[int, int]:
    # p is prime; find random point on E(F_p)
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            return (x, 0)
        if legendre(rhs, p) == 1:
            # Tonelli-Shanks for general odd prime p
            y = sqrt_mod(rhs, p)
            return (x, y)


def sqrt_mod(n: int, p: int) -> int:
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, temp = 1, (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def generate_prime_order_curve(bits: int, rng: random.Random) -> Tuple[int, int, int, int, Tuple[int, int]]:
    lo, hi = 1 << (bits - 1), (1 << bits) - 1
    while True:
        p = rng.randrange(lo | 1, hi, 2)
        if not is_prime(p):
            continue
        for _ in range(12):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            r = curve_order_small(a, b, p)
            if r != p and is_prime(r):  # non-anomalous prime-order curve
                P = find_generator(a, b, p, rng)
                if ec_mul(r, P, a, p) is None:
                    return p, a, b, r, P


def canon(R: Point, p: int) -> Tuple[Point, int]:
    """Canonical representative of {R, -R} with y <= p // 2; returns (rep, sign in {+1, -1})."""
    if R is None:
        return None, 1
    x, y = R
    if y <= p // 2:
        return R, 1
    return (x, p - y), -1


def build_walk_table(
    P: Tuple[int, int], Q: Tuple[int, int], a: int, p: int, r: int, num_branches: int, rng: random.Random
) -> List[Tuple[int, int, Point]]:
    table = []
    for _ in range(num_branches):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        M = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        table.append((u, v, M))
    return table


def solve_plain_rho(
    P: Tuple[int, int], Q: Tuple[int, int], a: int, p: int, r: int, rng: random.Random, branches: int = 16
) -> Tuple[Optional[int], int]:
    """Standard Teske r-adding walk with full-memory collision table (exact step counter)."""
    table = build_walk_table(P, Q, a, p, r, branches, rng)
    seen: Dict[Point, Tuple[int, int]] = {}
    alpha, beta = rng.randrange(1, r), rng.randrange(1, r)
    R = ec_add(ec_mul(alpha, P, a, p), ec_mul(beta, Q, a, p), a, p)
    max_steps = int(12 * math.sqrt(r)) + 200
    for step in range(1, max_steps + 1):
        if R in seen:
            a0, b0 = seen[R]
            db = (beta - b0) % r
            if db != 0:
                k = ((a0 - alpha) * pow(db, -1, r)) % r
                return k, step
            alpha, beta = rng.randrange(1, r), rng.randrange(1, r)
            R = ec_add(ec_mul(alpha, P, a, p), ec_mul(beta, Q, a, p), a, p)
            continue
        seen[R] = (alpha, beta)
        idx = (R[0] if R is not None else 0) % branches
        u, v, M = table[idx]
        R = ec_add(R, M, a, p)
        alpha = (alpha + u) % r
        beta = (beta + v) % r
    return None, max_steps


def solve_negation_rho(
    P: Tuple[int, int],
    Q: Tuple[int, int],
    a: int,
    p: int,
    r: int,
    rng: random.Random,
    escape: bool,
    branches: int = 16,
) -> Tuple[Optional[int], int, bool, int]:
    """Pollard rho on equivalence classes {R, -R}.
    If escape=False, detects and counts fruitless 2-cycle stalls.
    If escape=True, breaks 2-cycles via a deterministic secondary branch (BLS-style escape).
    Returns: (k_or_None, steps, stalled_in_fruitless_cycle, escapes_used).
    """
    table = build_walk_table(P, Q, a, p, r, branches, rng)
    seen: Dict[Point, Tuple[int, int]] = {}
    alpha, beta = rng.randrange(1, r), rng.randrange(1, r)
    R0 = ec_add(ec_mul(alpha, P, a, p), ec_mul(beta, Q, a, p), a, p)
    R, sgn = canon(R0, p)
    if sgn == -1:
        alpha, beta = (-alpha) % r, (-beta) % r
    prev_R: Point = None
    prev_prev_R: Point = None
    escapes = 0
    max_steps = int(12 * math.sqrt(r)) + 200

    for step in range(1, max_steps + 1):
        if R in seen:
            a0, b0 = seen[R]
            db = (beta - b0) % r
            if db != 0:
                k = ((a0 - alpha) * pow(db, -1, r)) % r
                return k, step, False, escapes
            # Same (alpha, beta) on same canonical point => fruitless cycle!
            if not escape:
                return None, step, True, escapes
            # Re-randomize if exact degenerate collision occurs
            alpha, beta = rng.randrange(1, r), rng.randrange(1, r)
            R0 = ec_add(ec_mul(alpha, P, a, p), ec_mul(beta, Q, a, p), a, p)
            R, sgn = canon(R0, p)
            if sgn == -1:
                alpha, beta = (-alpha) % r, (-beta) % r
            prev_R = prev_prev_R = None
            continue
        seen[R] = (alpha, beta)
        idx = (R[0] if R is not None else 0) % branches
        u, v, M = table[idx]
        nxt_raw = ec_add(R, M, a, p)
        nxt, sgn = canon(nxt_raw, p)
        n_alpha = (alpha + u) % r
        n_beta = (beta + v) % r
        if sgn == -1:
            n_alpha, n_beta = (-n_alpha) % r, (-n_beta) % r

        if escape and nxt == prev_R:
            # Fruitless 2-cycle R -> nxt -> R detected; take deterministic alternate branch (idx + 1)
            escapes += 1
            u2, v2, M2 = table[(idx + 1) % branches]
            nxt_raw = ec_add(R, M2, a, p)
            nxt, sgn = canon(nxt_raw, p)
            n_alpha = (alpha + u2) % r
            n_beta = (beta + v2) % r
            if sgn == -1:
                n_alpha, n_beta = (-n_alpha) % r, (-n_beta) % r
            if nxt == prev_R or nxt == prev_prev_R:
                # Extra fallback step with doubling if still looping
                nxt_raw = ec_add(R, R, a, p)
                nxt, sgn = canon(nxt_raw, p)
                n_alpha = (2 * alpha) % r
                n_beta = (2 * beta) % r
                if sgn == -1:
                    n_alpha, n_beta = (-n_alpha) % r, (-n_beta) % r

        prev_prev_R = prev_R
        prev_R = R
        R, alpha, beta = nxt, n_alpha, n_beta
    return None, max_steps, True, escapes


def run_experiment(seed: int, curves_per_size: int, trials_per_curve: int) -> dict:
    rng = random.Random(seed)
    bit_sizes = [12, 14, 16]
    per_size = []
    total_verified = 0
    total_plain_steps = 0
    total_escaped_steps = 0
    total_naive_trials = 0
    total_naive_stalls = 0
    total_escapes = 0

    for bits in bit_sizes:
        plain_ratios = []
        escaped_ratios = []
        naive_stalls = 0
        naive_trials = 0
        escapes_here = 0
        plain_sum = 0
        escaped_sum = 0

        for _ in range(curves_per_size):
            p, a, b, r, P = generate_prime_order_curve(bits, rng)
            theory = math.sqrt(math.pi * r / 2.0)  # birthday collision bound for full-memory walk
            for _ in range(trials_per_curve):
                secret = rng.randrange(1, r)
                Q = ec_mul(secret, P, a, p)
                assert Q is not None

                kp, sp = solve_plain_rho(P, Q, a, p, r, rng)
                assert kp is not None and ec_mul(kp, P, a, p) == Q
                total_verified += 1
                plain_sum += sp
                plain_ratios.append(sp / theory)

                kn, _sn, stalled, _ = solve_negation_rho(P, Q, a, p, r, rng, escape=False)
                naive_trials += 1
                if stalled or kn is None:
                    naive_stalls += 1
                else:
                    assert ec_mul(kn, P, a, p) == Q
                    total_verified += 1

                ke, se, estalled, esc = solve_negation_rho(P, Q, a, p, r, rng, escape=True)
                assert not estalled and ke is not None and ec_mul(ke, P, a, p) == Q
                total_verified += 1
                escaped_sum += se
                escaped_ratios.append(se / (theory / math.sqrt(2.0)))
                escapes_here += esc

        total_plain_steps += plain_sum
        total_escaped_steps += escaped_sum
        total_naive_trials += naive_trials
        total_naive_stalls += naive_stalls
        total_escapes += escapes_here

        per_size.append(
            {
                "bits": bits,
                "trials": naive_trials,
                "plain_mean_steps": round(plain_sum / naive_trials, 3),
                "escaped_mean_steps": round(escaped_sum / naive_trials, 3),
                "speedup_ratio": round(plain_sum / escaped_sum, 4),
                "plain_vs_theory": round(sum(plain_ratios) / len(plain_ratios), 4),
                "escaped_vs_neg_theory": round(sum(escaped_ratios) / len(escaped_ratios), 4),
                "naive_stall_rate": round(naive_stalls / naive_trials, 4),
                "escapes_triggered": escapes_here,
            }
        )

    return {
        "seed": seed,
        "bit_sizes": bit_sizes,
        "trials_total": total_naive_trials,
        "all_verified": True,
        "total_verified_solves": total_verified,
        "naive_stall_rate": round(total_naive_stalls / total_naive_trials, 4),
        "overall_speedup_ratio": round(total_plain_steps / total_escaped_steps, 4),
        "total_escapes_triggered": total_escapes,
        "per_size": per_size,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--curves", type=int, default=4)
    ap.add_argument("--trials", type=int, default=20)
    args = ap.parse_args()
    out = run_experiment(args.seed, args.curves, args.trials)
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
