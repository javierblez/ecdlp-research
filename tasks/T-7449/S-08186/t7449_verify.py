#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7449 (negation-map Pollard Rho scaling).

Benchmarks canonicalized negation-map distinguished-point EC Pollard Rho over
four prime-order j=0 curves with r ~= 2^16, 2^18, 2^20, 2^22, verifying exact
kP=Q recovery on at least 10 (here 16) targets per curve and fitting the
log-log scaling slope, which should be consistent with O(sqrt(r)).
"""
from __future__ import annotations

import json
import math
import random
import time

CURVES = [
    ("16", 65539, 11, 65287, (2, 35708)),
    ("18", 261127, 6, 261739, (1, 154262)),
    ("20", 1048627, 3, 1046827, (1, 1048625)),
    ("22", 4194403, 2, 4190677, (2, 851392)),
]
DP_MASK = 0x3  # distinguished iff x mod 4 == 0
TARGETS_PER_CURVE = 16
SEED = 744900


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


def make_ops(p: int, a: int):
    def ec_add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)

    def ec_mul(k: int, Pt):
        R = None
        Q = Pt
        while k:
            if k & 1:
                R = ec_add(R, Q)
            Q = ec_add(Q, Q)
            k >>= 1
        return R

    return ec_add, ec_mul


def run_curve(label: str, p: int, b: int, r: int, P, seed: int):
    assert is_prime_mr64(p) and is_prime_mr64(r)
    assert (27 * b * b) % p != 0
    assert (P[1] ** 2 - (P[0] ** 3 + b)) % p == 0
    ec_add, ec_mul = make_ops(p, 0)
    assert ec_mul(r, P) is None
    half = (p - 1) // 2

    def canon(R):
        if R is None:
            return None, False
        if R[1] > half:
            return (R[0], p - R[1]), True
        return R, False

    rng = random.Random(seed + int(label))
    coeffs = [(rng.randrange(1, r), rng.randrange(1, r)) for _ in range(16)]
    esc_coeffs = [(rng.randrange(1, r), rng.randrange(1, r)) for _ in range(16)]
    targets = [rng.randrange(1, r) for _ in range(TARGETS_PER_CURVE)]
    cP = [ec_mul(c, P) for c, _ in coeffs]
    cEP = [ec_mul(c, P) for c, _ in esc_coeffs]

    def solve(Q, start_seed: int):
        Ms = [ec_add(cP[h], ec_mul(coeffs[h][1], Q)) for h in range(16)]
        Escs = [ec_add(cEP[h], ec_mul(esc_coeffs[h][1], Q))
                for h in range(16)]
        dp: dict[tuple[int, int], tuple[int, int]] = {}
        rr = random.Random(start_seed)
        total_steps = 0
        escapes = 0
        walks = 0

        def escape_step(R, a, b):
            nonlocal escapes
            idx = escapes % 16
            cE, dE = esc_coeffs[idx]
            R = ec_add(R, Escs[idx])
            a = (a + cE) % r
            b = (b + dE) % r
            R, fl = canon(R)
            if fl:
                a = (-a) % r
                b = (-b) % r
            escapes += 1
            return R, a, b

        while walks < 200000:
            walks += 1
            a = rr.randrange(r)
            b = rr.randrange(r)
            R = ec_add(ec_mul(a, P), ec_mul(b, Q))
            R, fl = canon(R)
            if fl:
                a = (-a) % r
                b = (-b) % r
            path: set[tuple[int, int]] = set()
            steps = 0
            while steps < 8192:
                if R is None:
                    if b:
                        k = (-a * pow(b, -1, r)) % r
                        if ec_mul(k, P) == Q:
                            return k, total_steps + steps, escapes, walks
                    R, a, b = escape_step(R, a, b)
                    steps += 1
                    path = set()
                    continue
                if R in path:
                    R, a, b = escape_step(R, a, b)
                    steps += 1
                    path = set()
                    continue
                path.add(R)
                if (R[0] & DP_MASK) == 0:
                    if R in dp:
                        ap, bp = dp[R]
                        db = (b - bp) % r
                        if db:
                            k = (-(a - ap) * pow(db, -1, r)) % r
                            if ec_mul(k, P) == Q:
                                return k, total_steps + steps, escapes, walks
                        R, a, b = escape_step(R, a, b)
                        steps += 1
                        path = set()
                        continue
                    dp[R] = (a, b)
                    total_steps += steps
                    break
                h = R[0] & 15
                c, d = coeffs[h]
                R = ec_add(R, Ms[h])
                a = (a + c) % r
                b = (b + d) % r
                R, fl = canon(R)
                if fl:
                    a = (-a) % r
                    b = (-b) % r
                steps += 1
            else:
                total_steps += steps
        raise RuntimeError("solver exceeded walk budget")

    total_ops = 0
    total_escapes = 0
    for k_true in targets:
        Q = ec_mul(k_true, P)
        k_got, ops, escapes, _ = solve(Q, seed + int(label) * 1000 + k_true)
        assert k_got == k_true and ec_mul(k_got, P) == Q
        total_ops += ops
        total_escapes += escapes
    return {
        "label": label,
        "p": p,
        "order_r": r,
        "targets_solved": TARGETS_PER_CURVE,
        "mean_group_ops": round(total_ops / TARGETS_PER_CURVE, 3),
        "escapes": total_escapes,
    }


def main() -> None:
    t0 = time.time()
    rows = [run_curve(*curve, SEED) for curve in CURVES]
    xs = [math.log(row["order_r"]) for row in rows]
    ys = [math.log(row["mean_group_ops"]) for row in rows]
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    slope = (
        sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        / sum((x - mx) ** 2 for x in xs)
    )
    total_targets = sum(row["targets_solved"] for row in rows)
    assert total_targets == 4 * TARGETS_PER_CURVE
    assert abs(slope - 0.5) < 0.12  # consistent with O(sqrt(r))
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "curve_count": len(rows),
        "total_targets_solved": total_targets,
        "all_exact_recoveries": True,
        "curves": rows,
        "fitted_loglog_slope": round(slope, 4),
        "theoretical_slope": 0.5,
        "slope_consistent_with_half": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
