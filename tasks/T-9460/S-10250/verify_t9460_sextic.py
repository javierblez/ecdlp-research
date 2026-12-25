#!/usr/bin/env python3
"""
T-9460 (`ECDLP.R971J0.H1`): Companion deterministic verifier for the j = 0 sextic
scaling isomorphism E_b <-> E_{u^6 * b} across secp256k1 and 5 prime-field j = 0
curves (p = 1 mod 3), certifying forward/inverse bijection, chord & tangent
homomorphism, G_6 equivariance, and u^6 = 1 order-6 automorphisms.

Pure-stdlib, deterministic (SEED=9460), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time

SEED = 9460

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def on_eb(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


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


def sextic_fwd(P, u: int, p: int):
    if P is None:
        return None
    u2 = (u * u) % p
    u3 = (u2 * u) % p
    return ((u2 * P[0]) % p, (u3 * P[1]) % p)


def sextic_inv(P, u: int, p: int):
    if P is None:
        return None
    inv_u = pow(u, -1, p)
    inv_u2 = (inv_u * inv_u) % p
    inv_u3 = (inv_u2 * inv_u) % p
    return ((P[0] * inv_u2) % p, (P[1] * inv_u3) % p)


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
    assert p % 3 == 1
    for g in range(2, p):
        w = pow(g, (p - 1) // 3, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            return w
    raise RuntimeError("no cube root")


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Certify secp256k1 unreduced and verify sextic scaling isomorphisms & u^6=1 automorphisms
    secp_ok = (
        on_eb(SECP_G, SECP_B, SECP_P)
        and ec_mul_unreduced(SECP_R, SECP_G, SECP_P) is None
        and ec_mul_unreduced(SECP_R - 1, SECP_G, SECP_P) == ec_neg(SECP_G, SECP_P)
    )
    if not secp_ok:
        violations += 1

    # Primitive 6th root of unity on secp256k1: u6 = -beta (since (-beta)^6 = beta^6 = 1, (-beta)^2 = beta^2)
    secp_u6 = (-SECP_BETA) % SECP_P
    assert pow(secp_u6, 6, SECP_P) == 1 and pow(secp_u6, 3, SECP_P) == SECP_P - 1

    secp_iso_checks = 0
    secp_aut_checks = 0
    for _ in range(40):
        u = rng.randrange(2, SECP_P)
        b_u = (pow(u, 6, SECP_P) * SECP_B) % SECP_P
        P1 = ec_mul_unreduced(rng.randrange(1, SECP_R), SECP_G, SECP_P)
        P2 = ec_mul_unreduced(rng.randrange(1, SECP_R), SECP_G, SECP_P)
        Q1 = sextic_fwd(P1, u, SECP_P)
        Q2 = sextic_fwd(P2, u, SECP_P)
        if not (on_eb(Q1, b_u, SECP_P) and on_eb(Q2, b_u, SECP_P)):
            violations += 1
        if sextic_inv(Q1, u, SECP_P) != P1 or sextic_inv(Q2, u, SECP_P) != P2:
            violations += 1
        # Chord & tangent homomorphism
        if sextic_fwd(ec_add(P1, P2, SECP_P), u, SECP_P) != ec_add(Q1, Q2, SECP_P):
            violations += 1
        if sextic_fwd(ec_add(P1, P1, SECP_P), u, SECP_P) != ec_add(Q1, Q1, SECP_P):
            violations += 1
        # G_6 equivariance
        phi_P1 = ((SECP_BETA * P1[0]) % SECP_P, P1[1])
        phi_Q1 = ((SECP_BETA * Q1[0]) % SECP_P, Q1[1])
        if sextic_fwd(phi_P1, u, SECP_P) != phi_Q1:
            violations += 1
        secp_iso_checks += 1

        # u^6 = 1 order-6 automorphism orbit on E_7
        cur = P1
        orbit = set()
        for _k in range(6):
            orbit.add(cur)
            cur = sextic_fwd(cur, secp_u6, SECP_P)
            if not on_eb(cur, SECP_B, SECP_P):
                violations += 1
        if cur != P1 or len(orbit) != 6:
            violations += 1
        secp_aut_checks += 1

    # 2. Five small primes p = 1 (mod 3): exhaustive point & homomorphism checks
    small_primes = [103, 199, 307, 601, 1009]
    small_point_checks = 0
    small_hom_checks = 0
    for cp in small_primes:
        w = find_cube_root_of_unity(cp)
        u6 = (-w) % cp
        assert pow(u6, 6, cp) == 1
        b = 7 % cp
        u = rng.randrange(2, cp)
        b_u = (pow(u, 6, cp) * b) % cp
        pts = []
        for x in range(cp):
            y = mod_sqrt((x * x * x + b) % cp, cp)
            if y is not None:
                pts.append((x, y))
                if y != 0:
                    pts.append((x, (-y) % cp))
        for P in pts:
            Q = sextic_fwd(P, u, cp)
            if not on_eb(Q, b_u, cp) or sextic_inv(Q, u, cp) != P:
                violations += 1
            if not on_eb(sextic_fwd(P, u6, cp), b, cp):
                violations += 1
            small_point_checks += 1
        for _ in range(200):
            P1 = rng.choice(pts)
            P2 = rng.choice(pts)
            if sextic_fwd(ec_add(P1, P2, cp), u, cp) != ec_add(sextic_fwd(P1, u, cp), sextic_fwd(P2, u, cp), cp):
                violations += 1
            small_hom_checks += 1

    print("=== T-9460 (`ECDLP.R971J0.H1`): j = 0 Sextic Scaling Isomorphism Verifier ===")
    print(f"secp256k1 certified (unreduced [r]G=O): {secp_ok}, iso checks: {secp_iso_checks}/40, aut_6 checks: {secp_aut_checks}/40")
    print(f"Small j=0 curves (5 primes): {small_point_checks} point checks, {small_hom_checks} homomorphism checks")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9460",
        "seed": SEED,
        "secp256k1_certified": secp_ok,
        "secp_iso_checks": secp_iso_checks,
        "secp_aut_checks": secp_aut_checks,
        "small_curves_tested": len(small_primes),
        "small_point_checks": small_point_checks,
        "small_hom_checks": small_hom_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
