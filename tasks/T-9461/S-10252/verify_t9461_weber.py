#!/usr/bin/env python3
"""
T-9461 (`ECDLP.R971J0.H2`): Companion deterministic verifier for phi-equivariance,
x^3/b Weber invariance across sextic scalings and G_6 orbits, faithful G_6-orbit
separation, and exact 1D Weber doubling descent t*(t-8)^3/(64*(t+1)^3).

Pure-stdlib, deterministic (SEED=9461), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time

SEED = 9461

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def weber_t(x: int, b: int, p: int) -> int:
    return (pow(x, 3, p) * pow(b, -1, p)) % p


def weber_dbl(t: int, p: int) -> int:
    num = (t * pow((t - 8) % p, 3, p)) % p
    den = (64 * pow((t + 1) % p, 3, p)) % p
    return (num * pow(den, -1, p)) % p


def mod_sqrt(a: int, p: int):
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
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_cube_root_of_unity(p: int) -> int:
    for g in range(2, p):
        w = pow(g, (p - 1) // 3, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            return w
    raise RuntimeError("no cube root")


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. secp256k1 unreduced certification + Weber invariant & doubling descent checks
    secp_ok = (
        (SECP_G[1] * SECP_G[1] - (pow(SECP_G[0], 3, SECP_P) + SECP_B)) % SECP_P == 0
        and ec_mul_unreduced(SECP_R, SECP_G, SECP_P) is None
        and ec_mul_unreduced(SECP_R - 1, SECP_G, SECP_P) == ec_neg(SECP_G, SECP_P)
        and (SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P == 0
    )
    if not secp_ok:
        violations += 1

    secp_checks = 0
    for _ in range(40):
        P = ec_mul_unreduced(rng.randrange(1, SECP_R), SECP_G, SECP_P)
        x, y = P
        u = rng.randrange(2, SECP_P)
        u2 = (u * u) % SECP_P
        u3 = (u2 * u) % SECP_P
        u6 = (u3 * u3) % SECP_P
        b_u = (u6 * SECP_B) % SECP_P
        t0_val = weber_t(x, SECP_B, SECP_P)
        # H2 checks: phi-equivariance & x^3/b invariance
        if (u2 * ((SECP_BETA * x) % SECP_P)) % SECP_P != (SECP_BETA * ((u2 * x) % SECP_P)) % SECP_P:
            violations += 1
        if weber_t((u2 * x) % SECP_P, b_u, SECP_P) != t0_val:
            violations += 1
        # y^2/b == x^3/b + 1
        if ((y * y * pow(SECP_B, -1, SECP_P)) % SECP_P) != (t0_val + 1) % SECP_P:
            violations += 1
        # G_6 orbit invariance
        for k in (1, 2):
            xk = (pow(SECP_BETA, k, SECP_P) * x) % SECP_P
            if weber_t(xk, SECP_B, SECP_P) != t0_val:
                violations += 1
        # 1D Weber doubling descent
        P2 = ec_add(P, P, SECP_P)
        if weber_t(P2[0], SECP_B, SECP_P) != weber_dbl(t0_val, SECP_P):
            violations += 1
        secp_checks += 1

    # 2. Five small p = 1 (mod 3) primes: exhaustive orbit separation & doubling descent
    small_primes = [103, 199, 307, 601, 1009]
    small_point_checks = 0
    small_orbits_separated = 0
    for cp in small_primes:
        w = find_cube_root_of_unity(cp)
        b = 7 % cp
        u = rng.randrange(2, cp)
        u2 = (u * u) % cp
        b_u = (pow(u, 6, cp) * b) % cp
        by_t = {}
        for x in range(cp):
            y = mod_sqrt((x * x * x + b) % cp, cp)
            if y is None:
                continue
            pts = [(x, 0)] if y == 0 else [(x, y), (x, (-y) % cp)]
            tv = weber_t(x, b, cp)
            by_t.setdefault(tv, set()).add(x)
            for P in pts:
                if weber_t((u2 * P[0]) % cp, b_u, cp) != tv:
                    violations += 1
                if P[1] != 0:
                    P2 = ec_add(P, P, cp)
                    if weber_t(P2[0], b, cp) != weber_dbl(tv, cp):
                        violations += 1
                small_point_checks += 1
        # Faithful orbit separation: each Weber fiber is exactly {x, w*x, w^2*x}
        for tv, xs in by_t.items():
            x0 = next(iter(xs))
            expected_orbit = {x0, (w * x0) % cp, (w * w * x0) % cp}
            if xs != expected_orbit:
                violations += 1
            else:
                small_orbits_separated += 1

    print("=== T-9461 (`ECDLP.R971J0.H2`): Sextic phi-Equivariance & Weber x^3/b Verifier ===")
    print(f"secp256k1 certified (unreduced [r]G=O): {secp_ok}, checks: {secp_checks}/40")
    print(f"Small j=0 curves (5 primes): {small_point_checks} point checks, {small_orbits_separated} faithful G_6 x-orbits")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9461",
        "seed": SEED,
        "secp256k1_certified": secp_ok,
        "secp_checks": secp_checks,
        "small_curves_tested": len(small_primes),
        "small_point_checks": small_point_checks,
        "small_orbits_separated": small_orbits_separated,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
