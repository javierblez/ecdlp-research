#!/usr/bin/env python3
"""Deterministic finite-field companion verifier for T-9739 (Wave R1082 Step 3).

Certifies exact forward and backward negation-equivariance between twisted Edwards
(-x, y) and Montgomery (u, -v), curve preservation under negation, two-sided
roundtrip compatibility on negated points, quotient invariance (y <-> u), and
the inversion law edwToMontU(-y) = (edwToMontU(y))^-1 across Ed25519 and 6 twisted
Edwards curves over prime fields (p > 3). Pure stdlib, fixed SEED = 9739.
"""
import json
import random
import sys
import time

SEED = 9739

P25519 = (1 << 255) - 19
D25519 = (-121665 * pow(121666, -1, P25519)) % P25519

CURVES = [
    ("Ed25519", P25519, P25519 - 1, D25519),
    ("Ed_1009", 1009, 1008, 37),
    ("Ed_4093", 4093, 2, 19),
    ("Ed_16381", 16381, 3, 29),
    ("Ed_65521", 65521, 65520, 123),
    ("Ed_1048573", 1048573, 5, 41),
    ("Ed_1048583", 1048583, 1048582, 777),
]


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


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def on_edw(a: int, d: int, x: int, y: int, p: int) -> bool:
    return (a * x * x + y * y - (1 + d * x * x * y * y)) % p == 0


def on_mont(A: int, B: int, u: int, v: int, p: int) -> bool:
    return (B * v * v - (pow(u, 3, p) + A * u * u + u)) % p == 0


def edw_to_mont_params(a: int, d: int, p: int):
    inv_ad = pow((a - d) % p, -1, p)
    return (2 * (a + d) * inv_ad) % p, (4 * inv_ad) % p


def edw_to_mont(x: int, y: int, p: int):
    inv_1my = pow((1 - y) % p, -1, p)
    u = ((1 + y) * inv_1my) % p
    v = (u * pow(x, -1, p)) % p
    return (u, v)


def mont_to_edw(u: int, v: int, p: int):
    x = (u * pow(v, -1, p)) % p
    y = ((u - 1) * pow((u + 1) % p, -1, p)) % p
    return (x, y)


def sample_edw_point(rng: random.Random, a: int, d: int, p: int):
    while True:
        y = rng.randrange(2, p - 1)
        denom = (a - d * y * y) % p
        if denom == 0:
            continue
        x2 = ((1 - y * y) * pow(denom, -1, p)) % p
        x = sqrt_mod(x2, p)
        if x is not None and x != 0:
            return (x, y)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    neg_fwd_checks = 0
    neg_bwd_checks = 0
    roundtrip_checks = 0
    inv_u_checks = 0

    for name, p, a, d in CURVES:
        if not (is_prime(p) and p > 3 and a % p != 0 and d % p != 0 and (a - d) % p != 0):
            violations += 1
            continue
        A, B = edw_to_mont_params(a, d, p)

        for _ in range(50):
            x, y = sample_edw_point(rng, a, d, p)
            nx = (-x) % p
            u, v = edw_to_mont(x, y, p)
            nv = (-v) % p

            # Forward negation equivariance + curve membership
            u_neg, v_neg = edw_to_mont(nx, y, p)
            if (u_neg, v_neg) != (u, nv):
                violations += 1
            if not on_edw(a, d, nx, y, p) or not on_mont(A, B, u, nv, p):
                violations += 1
            neg_fwd_checks += 2

            # Backward negation equivariance + roundtrip on negated point
            x_back, y_back = mont_to_edw(u, nv, p)
            if (x_back, y_back) != (nx, y):
                violations += 1
            if mont_to_edw(u, v, p) != (x, y):
                violations += 1
            neg_bwd_checks += 1
            roundtrip_checks += 1

            # Exact inversion law edwToMontU(-y) == (edwToMontU(y))^-1
            u_my = ((1 - y) * pow((1 + y) % p, -1, p)) % p
            if (u * u_my) % p != 1:
                violations += 1
            inv_u_checks += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9739_edw_mont_neg] elapsed={elapsed:.3f}s\n")

    res = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_tested": len(CURVES),
        "neg_fwd_checks": neg_fwd_checks,
        "neg_bwd_checks": neg_bwd_checks,
        "roundtrip_checks": roundtrip_checks,
        "inv_u_checks": inv_u_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()
