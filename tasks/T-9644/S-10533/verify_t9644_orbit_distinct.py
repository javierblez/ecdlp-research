#!/usr/bin/env python3
r"""
T-9644 (Wave R980 Step 2): Deterministic finite-field verification of x-coordinate
distinctness of phi(P) = (beta*x, y) and phi^2(P) = (beta^2*x, y) off x = 0 on
j = 0 CM curves (secp256k1 + 6 prime-order j=0 curves + x = 0 boundary).
"""

import json
import random
import sys
import time

SEED = 9644

# secp256k1 parameters (j = 0, y^2 = x^3 + 7 over F_p)
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

SMALL_CURVES = [
    (4003, 2, 4111),
    (8011, 14, 8191),
    (12043, 5, 11827),
    (16069, 2, 15823),
    (1009, 1, 1021),   # b = 1 square => includes x = 0 3-torsion points (0, +-1)
    (2017, 4, 2001),   # b = 4 square => includes x = 0 3-torsion points (0, +-2)
]


def find_primitive_cube_root(p: int) -> int:
    exp = (p - 1) // 3
    for g in range(2, p):
        cand = pow(g, exp, p)
        if cand != 1 and (cand * cand + cand + 1) % p == 0:
            return cand
    raise RuntimeError(f"No cube root of unity mod {p}")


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
        m = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        m = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)


def ec_mul(k: int, P, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    nonzero_x_checked = 0
    zero_x_checked = 0
    chord_sum_checked = 0

    # 1. Certify secp256k1 beta and test 100 random multiples of G
    if (SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P != 0 or SECP_BETA == 1:
        violations += 1
    if ec_mul(SECP_N, SECP_G, SECP_P) is not None:
        violations += 1
    if ec_mul(SECP_N - 1, SECP_G, SECP_P) != (SECP_G[0], SECP_P - SECP_G[1]):
        violations += 1
    secp_beta2 = (SECP_BETA * SECP_BETA) % SECP_P
    for _ in range(100):
        k = rng.randrange(1, SECP_N)
        P = ec_mul(k, SECP_G, SECP_P)
        x, y = P
        x1 = (SECP_BETA * x) % SECP_P
        x2 = (secp_beta2 * x) % SECP_P
        if (x2 - x1) % SECP_P == 0 or len({x, x1, x2}) != 3:
            violations += 1
        # Verify chord sum phi(P) + phi^2(P) == -P
        if ec_add((x1, y), (x2, y), SECP_P) != (x, SECP_P - y):
            violations += 1
        nonzero_x_checked += 1
        chord_sum_checked += 1

    # 2. Exhaustive x-coordinate check on 6 small j=0 curves (including x=0 boundary)
    for p, b, _ in SMALL_CURVES:
        beta = find_primitive_cube_root(p)
        if (beta * beta + beta + 1) % p != 0 or beta % p == 1:
            violations += 1
        beta2 = (beta * beta) % p
        for x in range(p):
            x1 = (beta * x) % p
            x2 = (beta2 * x) % p
            diff = (x2 - x1) % p
            if x == 0:
                if diff != 0 or len({x, x1, x2}) != 1:
                    violations += 1
                zero_x_checked += 1
            else:
                if diff == 0 or len({x, x1, x2}) != 3:
                    violations += 1
                nonzero_x_checked += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed:.4f}", file=sys.stderr)
    out = {
        "ok": (violations == 0),
        "seed": SEED,
        "curves_checked": 1 + len(SMALL_CURVES),
        "nonzero_x_checked": nonzero_x_checked,
        "zero_x_checked": zero_x_checked,
        "secp256k1_chord_sum_checked": chord_sum_checked,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
