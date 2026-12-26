#!/usr/bin/env python3
"""
T-9467 (`ECDLP.R972J0.H1`): Companion deterministic verifier for phi-equivariance
(and full G_6 = <phi, [-1]> equivariance) of affine chord addition on E_b : y^2 = x^3 + b,
plus direct horizontal-chord verification of P + phi(P) = -phi^2(P) (phi^2 + phi + 1 = 0).

Pure-stdlib, deterministic (SEED=9467), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time

SEED = 9467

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


def phi(P, w: int, p: int):
    return None if P is None else ((w * P[0]) % p, P[1])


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


def check_chord_pair(P1, P2, w: int, b: int, p: int) -> int:
    violations = 0
    x1, y1 = P1
    x2, y2 = P2
    assert x1 != x2
    w2 = (w * w) % p
    lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    S = ec_add(P1, P2, p)
    if not on_eb(S, b, p):
        violations += 1
    # Check H1: lam' = w^2 * lam and phi(P1) + phi(P2) == phi(P1 + P2)
    P1_phi = phi(P1, w, p)
    P2_phi = phi(P2, w, p)
    lam_p = ((P2_phi[1] - P1_phi[1]) * pow((P2_phi[0] - P1_phi[0]) % p, -1, p)) % p
    if lam_p != (w2 * lam) % p:
        violations += 1
    if ec_add(P1_phi, P2_phi, p) != phi(S, w, p):
        violations += 1
    # Check phi^2, [-1], and aut6 = [-phi^2] equivariance
    if ec_add(phi(P1_phi, w, p), phi(P2_phi, w, p), p) != phi(phi(S, w, p), w, p):
        violations += 1
    if ec_add(ec_neg(P1, p), ec_neg(P2, p), p) != ec_neg(S, p):
        violations += 1
    aut6_1 = ec_neg(phi(P1_phi, w, p), p)
    aut6_2 = ec_neg(phi(P2_phi, w, p), p)
    if ec_add(aut6_1, aut6_2, p) != ec_neg(phi(phi(S, w, p), w, p), p):
        violations += 1
    return violations


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. secp256k1 unreduced certification + 50 distinct chord pairs & charpoly checks
    secp_ok = (
        on_eb(SECP_G, SECP_B, SECP_P)
        and ec_mul_unreduced(SECP_R, SECP_G, SECP_P) is None
        and ec_mul_unreduced(SECP_R - 1, SECP_G, SECP_P) == ec_neg(SECP_G, SECP_P)
        and (SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P == 0
    )
    if not secp_ok:
        violations += 1

    secp_pairs_checked = 0
    secp_charpoly_checks = 0
    for _ in range(50):
        P1 = ec_mul_unreduced(rng.randrange(1, SECP_R), SECP_G, SECP_P)
        P2 = ec_mul_unreduced(rng.randrange(1, SECP_R), SECP_G, SECP_P)
        while P1[0] == P2[0]:
            P2 = ec_mul_unreduced(rng.randrange(1, SECP_R), SECP_G, SECP_P)
        violations += check_chord_pair(P1, P2, SECP_BETA, SECP_B, SECP_P)
        secp_pairs_checked += 1
        # Horizontal chord P + phi(P) == -phi^2(P)
        phi_P = phi(P1, SECP_BETA, SECP_P)
        phi2_P = phi(phi_P, SECP_BETA, SECP_P)
        if ec_add(P1, phi_P, SECP_P) == ec_neg(phi2_P, SECP_P):
            secp_charpoly_checks += 1
        else:
            violations += 1

    # 2. Five small p = 1 (mod 3) primes: 200 distinct chord pairs + charpoly per curve
    small_primes = [103, 199, 307, 601, 1009]
    small_pairs_checked = 0
    small_charpoly_checks = 0
    for cp in small_primes:
        w = find_cube_root_of_unity(cp)
        b = 7 % cp
        pts = []
        for x in range(cp):
            y = mod_sqrt((x * x * x + b) % cp, cp)
            if y is not None:
                pts.append((x, y))
                if y != 0:
                    pts.append((x, (-y) % cp))
        for _ in range(200):
            P1 = rng.choice(pts)
            P2 = rng.choice(pts)
            while P1[0] == P2[0]:
                P2 = rng.choice(pts)
            violations += check_chord_pair(P1, P2, w, b, cp)
            small_pairs_checked += 1
        for P in pts:
            if P[0] != 0:
                p1 = phi(P, w, cp)
                p2 = phi(p1, w, cp)
                if ec_add(P, p1, cp) == ec_neg(p2, cp):
                    small_charpoly_checks += 1
                else:
                    violations += 1

    print("=== T-9467 (`ECDLP.R972J0.H1`): phi-Equivariance of Affine Chord Addition Verifier ===")
    print(f"secp256k1 certified (unreduced [r]G=O): {secp_ok}, chord pairs: {secp_pairs_checked}/50, charpoly: {secp_charpoly_checks}/50")
    print(f"Small j=0 curves (5 primes): chord pairs: {small_pairs_checked}/1000, charpoly checks: {small_charpoly_checks}")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9467",
        "seed": SEED,
        "secp256k1_certified": secp_ok,
        "secp_pairs_checked": secp_pairs_checked,
        "secp_charpoly_checks": secp_charpoly_checks,
        "small_curves_tested": len(small_primes),
        "small_pairs_checked": small_pairs_checked,
        "small_charpoly_checks": small_charpoly_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
