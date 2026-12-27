#!/usr/bin/env python3
"""Deterministic pure-stdlib finite-field verifier for ECDLP.R1081.H2 (T-9713).

Checks, over prime fields F_p (small primes exhaustively, plus Ed25519's
p = 2^255 - 19 with a = -1, d = -121665/121666 sampled deterministically):
  1. Edwards -> Montgomery -> Edwards roundtrip (2, u, 1-v, 1+v nonzero).
  2. Montgomery -> Edwards -> Montgomery roundtrip (2, x, y, x+1 nonzero).
  3. Backward soundness: OnMont(montA, montB, x, y) => OnTwEd(a, d, x/y, (x-1)/(x+1)).
  4. Exceptional-locus sanity: the excluded cases really are exceptional
     (e.g. 1+v = 0 collapses the forward map to (0,0), whose backward
     u-coordinate 0/y = 0 differs from u when u != 0).
Prints one JSON line; ok=True iff 0 violations.
"""
import json
import random


def inv(a, p):
    return pow(a % p, -1, p)


def check_field(p, a, d, points_uv, points_xy, stats):
    A = 2 * (a + d) * inv(a - d, p) % p
    B = 4 * inv(a - d, p) % p

    def on_twed(u, v):
        return (a * u * u + v * v - 1 - d * u * u * v * v) % p == 0

    def on_mont(x, y):
        return (B * y * y - x ** 3 - A * x * x - x) % p == 0

    for (u, v) in points_uv:
        if u % p == 0 or (1 - v) % p == 0 or (1 + v) % p == 0:
            continue
        x = (1 + v) * inv(1 - v, p) % p
        y = (1 + v) * inv((1 - v) * u, p) % p
        u2 = x * inv(y, p) % p
        v2 = (x - 1) * inv(x + 1, p) % p
        stats["ed_roundtrip"] += 1
        if u2 != u % p or v2 != v % p:
            stats["violations"] += 1
        if on_twed(u, v):
            stats["forward_soundness_spot"] += 1
            if not on_mont(x, y):
                stats["violations"] += 1

    for (x, y) in points_xy:
        if x % p == 0 or y % p == 0 or (x + 1) % p == 0:
            continue
        u = x * inv(y, p) % p
        v = (x - 1) * inv(x + 1, p) % p
        x2 = (1 + v) * inv(1 - v, p) % p
        y2 = (1 + v) * inv((1 - v) * u, p) % p
        stats["mont_roundtrip"] += 1
        if x2 != x % p or y2 != y % p:
            stats["violations"] += 1
        if on_mont(x, y):
            stats["backward_soundness"] += 1
            if not on_twed(u, v):
                stats["violations"] += 1


def main():
    stats = {"ed_roundtrip": 0, "mont_roundtrip": 0, "backward_soundness": 0,
             "forward_soundness_spot": 0, "exceptional_checks": 0,
             "violations": 0}
    # Small prime fields, exhaustive (u, v) and (x, y), several (a, d).
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        allpts = [(i, j) for i in range(p) for j in range(p)]
        for (a, d) in [(1, 2), (2, 3), (p - 1, 4), (3, p - 2)]:
            if (a - d) % p == 0:
                continue
            check_field(p, a, d, allpts, allpts, stats)
    # Medium prime, deterministic random sampling.
    rng = random.Random(9713)
    p = 1009
    pts = [(rng.randrange(p), rng.randrange(p)) for _ in range(4000)]
    check_field(p, 7, 11, pts, pts, stats)
    # Ed25519 / Curve25519 parameters: p = 2^255 - 19, a = -1,
    # d = -121665/121666; montA should be 486662 and, with the unscaled
    # u = x/y convention of this task, montB = 4/(a-d) = -486664
    # (the usual Curve25519 B = 1 uses a rescaled u-coordinate).
    p = 2 ** 255 - 19
    a = p - 1
    d = (-121665 * inv(121666, p)) % p
    A = 2 * (a + d) * inv(a - d, p) % p
    B = 4 * inv(a - d, p) % p
    stats["ed25519_montA"] = A
    stats["ed25519_montB"] = B
    if A != 486662 or B != p - 486664:
        stats["violations"] += 1
    # Base point of Ed25519 (u, v) and Curve25519 base x = 9.
    u0 = 15112221349535400772501151409588531511454091681697610402214313235528764837844
    v0 = 46316835694926478169428394003475163141307993866256225615783033603165251855960
    pts_uv = [(u0, v0)] + [(rng.randrange(p), rng.randrange(p)) for _ in range(2000)]
    pts_xy = [(9, rng.randrange(p))] + [(rng.randrange(p), rng.randrange(p))
                                         for _ in range(2000)]
    check_field(p, a, d, pts_uv, pts_xy, stats)
    # Exceptional locus: 1 + v = 0 forces forward (x, y) = (0, 0), so the
    # backward u = x/y is undefined (0/0); with Lean's a/0 = 0 convention it
    # gives 0 != u for u != 0. Confirm the collapse over F_101.
    p = 101
    for u in [1, 2, 50]:
        v = p - 1
        x = (1 + v) * inv(1 - v, p) % p
        y = (1 + v) * inv((1 - v) * u, p) % p
        stats["exceptional_checks"] += 1
        if not (x == 0 and y == 0):
            stats["violations"] += 1
    stats["ok"] = stats["violations"] == 0
    print(json.dumps(stats))


if __name__ == "__main__":
    main()
