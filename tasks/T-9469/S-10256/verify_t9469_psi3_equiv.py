#!/usr/bin/env python3
"""
T-9469 (`ECDLP.R972J0.H3`): Companion deterministic verifier for weight-1
beta-equivariance of psi_3(b, x) = 3*x*(x^3 + 4*b), weight-8 sextic scaling,
weight-0 f_4 / weight-1 dblNum equivariance, and explicit G_6-closed 3-torsion
orbits on secp256k1 and 5 prime-field j = 0 curves.

Pure-stdlib, deterministic (SEED=9469), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time

SEED = 9469

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def psi3(b: int, x: int, p: int) -> int:
    return (3 * x * (pow(x, 3, p) + 4 * b)) % p


def f4(b: int, x: int, p: int) -> int:
    x3 = pow(x, 3, p)
    return (2 * (x3 * x3 + 20 * b * x3 - 8 * b * b)) % p


def dbl_num(b: int, x: int, p: int) -> int:
    return (x * (pow(x, 3, p) - 8 * b)) % p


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

    # 1. secp256k1 unreduced certification + 100 random x checks
    secp_ok = (
        (SECP_G[1] * SECP_G[1] - (pow(SECP_G[0], 3, SECP_P) + SECP_B)) % SECP_P == 0
        and ec_mul_unreduced(SECP_R, SECP_G, SECP_P) is None
        and ec_mul_unreduced(SECP_R - 1, SECP_G, SECP_P) == ec_neg(SECP_G, SECP_P)
        and (SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P == 0
    )
    if not secp_ok:
        violations += 1

    secp_checks = 0
    b2 = (SECP_BETA * SECP_BETA) % SECP_P
    for _ in range(100):
        x = rng.randrange(0, SECP_P)
        u = rng.randrange(1, SECP_P)
        p0 = psi3(SECP_B, x, SECP_P)
        p1 = psi3(SECP_B, (SECP_BETA * x) % SECP_P, SECP_P)
        p2 = psi3(SECP_B, (b2 * x) % SECP_P, SECP_P)
        if p1 != (SECP_BETA * p0) % SECP_P or p2 != (b2 * p0) % SECP_P:
            violations += 1
        if (p0 + p1 + p2) % SECP_P != 0:
            violations += 1
        # Weight-8 sextic scaling
        if psi3((pow(u, 6, SECP_P) * SECP_B) % SECP_P, (u * u * x) % SECP_P, SECP_P) != (pow(u, 8, SECP_P) * p0) % SECP_P:
            violations += 1
        # f4 weight-0 and dblNum weight-1
        if f4(SECP_B, (SECP_BETA * x) % SECP_P, SECP_P) != f4(SECP_B, x, SECP_P):
            violations += 1
        if dbl_num(SECP_B, (SECP_BETA * x) % SECP_P, SECP_P) != (SECP_BETA * dbl_num(SECP_B, x, SECP_P)) % SECP_P:
            violations += 1
        secp_checks += 1

    # 2. Five small primes p = 1 (mod 3) with b = 16 (so -4b = (-4)^3 has 3 F_p cube roots!)
    # Certifies full 4-root 3-torsion structure (x = 0 fixed + 3-element phi-orbit)
    small_primes = [103, 199, 307, 601, 1009]
    small_x_checks = 0
    torsion3_points_certified = 0
    for cp in small_primes:
        w = find_cube_root_of_unity(cp)
        w2 = (w * w) % cp
        b = 16 % cp
        roots = []
        for x in range(cp):
            p0 = psi3(b, x, cp)
            p1 = psi3(b, (w * x) % cp, cp)
            p2 = psi3(b, (w2 * x) % cp, cp)
            if p1 != (w * p0) % cp or p2 != (w2 * p0) % cp or (p0 + p1 + p2) % cp != 0:
                violations += 1
            if f4(b, (w * x) % cp, cp) != f4(b, x, cp):
                violations += 1
            if dbl_num(b, (w * x) % cp, cp) != (w * dbl_num(b, x, cp)) % cp:
                violations += 1
            if p0 == 0:
                roots.append(x)
            small_x_checks += 1
        # Exactly 4 roots: 0 and {-4, -4*w, -4*w^2}
        expected_roots = sorted([0, (-4) % cp, (-4 * w) % cp, (-4 * w2) % cp])
        if sorted(roots) != expected_roots:
            violations += 1
        # Verify rational 3-torsion points [3]P == O unreduced (for x=0, y=+-4 always exists;
        # for x=-4*w^k, rhs = -64+16 = -48; when -48 is QR mod p, all 8 nontrivial 3-torsion points are F_p-rational!)
        for xr in roots:
            yr = mod_sqrt((pow(xr, 3, cp) + b) % cp, cp)
            if yr is not None and yr != 0:
                for P in [(xr, yr), (xr, (-yr) % cp)]:
                    if ec_mul_unreduced(3, P, cp) is None and ec_mul_unreduced(2, P, cp) == ec_neg(P, cp):
                        torsion3_points_certified += 1
                    else:
                        violations += 1

    print("=== T-9469 (`ECDLP.R972J0.H3`): Weight-1 beta-Equivariance of psi_3 Verifier ===")
    print(f"secp256k1 certified (unreduced [r]G=O): {secp_ok}, random x checks: {secp_checks}/100")
    print(f"Small j=0 curves (5 primes, b=16): {small_x_checks} exhaustive x checks, {torsion3_points_certified} exact [3]P=O 3-torsion points")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9469",
        "seed": SEED,
        "secp256k1_certified": secp_ok,
        "secp_checks": secp_checks,
        "small_curves_tested": len(small_primes),
        "small_x_checks": small_x_checks,
        "torsion3_points_certified": torsion3_points_certified,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
