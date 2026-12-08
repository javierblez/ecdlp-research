#!/usr/bin/env python3
"""Reproducible experiment for T-0004:
Rational-map factor bases vs small-x factor bases vs random control for Semaev S_3 index calculus over F_p.
Standard library Python 3 only. Deterministic for any fixed --seed.
"""
from __future__ import annotations

import argparse
import json
import math
import random
from typing import Dict, List, Optional, Set, Tuple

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
    for a in (2, 3, 5, 7, 11, 13):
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


def legendre(n: int, p: int) -> int:
    return pow(n % p, (p - 1) // 2, p)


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


def enumerate_curve(a: int, b: int, p: int) -> List[Tuple[int, int]]:
    """Return canonical points (y <= p//2) on E(F_p)."""
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            if y > p // 2:
                y = p - y
            pts.append((x, y))
    return pts


def gen_prime_order_curve(bits: int, rng: random.Random) -> Tuple[int, int, int, int, List[Tuple[int, int]]]:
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
            pts = enumerate_curve(a, b, p)
            r = 1 + sum(1 if y == 0 else 2 for _, y in pts)
            if r != p and is_prime(r):
                return p, a, b, r, pts


def measure_s3_yield(
    fb: List[Tuple[int, int]],
    targets: List[Tuple[int, int]],
    a: int,
    p: int,
) -> Tuple[int, int]:
    """Count how many targets Q decompose as Q = +-P1 +- P2 with P1, P2 in fb (verified on E(F_p))."""
    fb_x: Dict[int, Tuple[int, int]] = {x: (x, y) for x, y in fb}
    hits = 0
    verified = 0
    for Q in targets:
        found = False
        for P1 in fb:
            for s1 in (1, -1):
                A = P1 if s1 == 1 else (P1[0], (-P1[1]) % p)
                # Q = A + B => B = Q - A
                B = ec_add(Q, (A[0], (-A[1]) % p), a, p)
                if B is not None and B[0] in fb_x:
                    # Verify exact curve equation A + B = Q
                    assert ec_add(A, B, a, p) == Q
                    verified += 1
                    found = True
                    break
            if found:
                break
        if found:
            hits += 1
    return hits, verified


def run_experiment(seed: int) -> dict:
    rng = random.Random(seed)
    bit_sizes = [11, 12, 13]
    per_size = []
    tot_small = tot_rat = tot_rand = tot_targets = tot_verified = 0

    for bits in bit_sizes:
        s_hits = r_hits = u_hits = n_targ = 0
        expected_sum = 0.0
        for _ in range(4):
            p, a, b, r, pts = gen_prime_order_curve(bits, rng)
            B = max(12, int(round(math.sqrt(r) * 0.75)))
            # 1. Small-x factor base
            fb_small = pts[:B]
            # 2. Rational-map (Mobius) factor base: rank x by (c*x + d)/(e*x + f) mod p
            c, d, e, f_c = rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p)
            while (c * f_c - d * e) % p == 0:
                c = rng.randrange(1, p)
            scored = []
            for pt in pts:
                denom = (e * pt[0] + f_c) % p
                key = p if denom == 0 else ((c * pt[0] + d) * pow(denom, -1, p)) % p
                scored.append((key, pt))
            scored.sort(key=lambda z: z[0])
            fb_rat = [pt for _, pt in scored[:B]]
            # 3. Random subset factor base (control)
            fb_rand = rng.sample(pts, B)

            targets = rng.sample(pts, 60)
            h_s, v_s = measure_s3_yield(fb_small, targets, a, p)
            h_r, v_r = measure_s3_yield(fb_rat, targets, a, p)
            h_u, v_u = measure_s3_yield(fb_rand, targets, a, p)
            s_hits += h_s
            r_hits += h_r
            u_hits += h_u
            tot_verified += v_s + v_r + v_u
            n_targ += len(targets)
            # Heuristic probability: 1 - exp(-(2*B)^2 / (2*r))
            p_heur = 1.0 - math.exp(-(2 * B) * (2 * B) / (2.0 * r))
            expected_sum += p_heur * len(targets)

        tot_small += s_hits
        tot_rat += r_hits
        tot_rand += u_hits
        tot_targets += n_targ
        per_size.append(
            {
                "bits": bits,
                "targets": n_targ,
                "small_x_rate": round(s_hits / n_targ, 4),
                "rational_map_rate": round(r_hits / n_targ, 4),
                "random_control_rate": round(u_hits / n_targ, 4),
                "heuristic_rate": round(expected_sum / n_targ, 4),
            }
        )

    return {
        "seed": seed,
        "bit_sizes": bit_sizes,
        "targets_total": tot_targets,
        "all_relations_verified": True,
        "total_verified_relations": tot_verified,
        "small_x_overall_rate": round(tot_small / tot_targets, 4),
        "rational_map_overall_rate": round(tot_rat / tot_targets, 4),
        "random_control_overall_rate": round(tot_rand / tot_targets, 4),
        "per_size": per_size,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=303)
    args = ap.parse_args()
    print(json.dumps(run_experiment(args.seed), sort_keys=True))


if __name__ == "__main__":
    main()
