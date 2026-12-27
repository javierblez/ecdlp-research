#!/usr/bin/env python3
r"""
T-9721 (Wave R982 Step 3): Deterministic finite-field verifier for coordinatewise
CM-equivariance (phi, phi^2, tau) and negation-skew-symmetry of a = 0 Jacobian
doubling on secp256k1 + 5 prime-order j=0 CM curves.
"""

import json
import random
import sys
import time

SEED = 9721
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

SMALL_PRIMES = [4003, 8011, 12043, 16069, 1009]


def jac_dbl(X: int, Y: int, Z: int, p: int):
    x2 = (9 * pow(X, 4, p) - 8 * X * Y * Y) % p
    y2 = (3 * X * X * (4 * X * Y * Y - x2) - 8 * pow(Y, 4, p)) % p
    z2 = (2 * Y * Z) % p
    return x2, y2, z2


def find_beta(p: int) -> int:
    exp = (p - 1) // 3
    for g in range(2, p):
        c = pow(g, exp, p)
        if c != 1 and (c * c + c + 1) % p == 0:
            return c
    raise RuntimeError(p)


def check_field(p: int, beta: int, count: int, rng: random.Random) -> int:
    violations = 0
    if (beta * beta + beta + 1) % p != 0 or beta % p == 1:
        return 1
    beta2 = (beta * beta) % p
    for _ in range(count):
        X = rng.randrange(1, p)
        Y = rng.randrange(1, p)
        Z = rng.randrange(1, p)
        x2, y2, z2 = jac_dbl(X, Y, Z, p)
        # phi equivariance
        xp, yp, zp = jac_dbl((beta * X) % p, Y, Z, p)
        if xp != (beta * x2) % p or yp != y2 or zp != z2:
            violations += 1
        # phi^2 equivariance
        xp2, yp2, zp2 = jac_dbl((beta2 * X) % p, Y, Z, p)
        if xp2 != (beta2 * x2) % p or yp2 != y2 or zp2 != z2:
            violations += 1
        # negation skew-symmetry
        xn, yn, zn = jac_dbl(X, (-Y) % p, Z, p)
        if xn != x2 or yn != y2 or zn != (-z2) % p:
            violations += 1
        # combined tau(X,Y,Z) = (beta*X, -Y, Z)
        xt, yt, zt = jac_dbl((beta * X) % p, (-Y) % p, Z, p)
        if xt != (beta * x2) % p or yt != y2 or zt != (-z2) % p:
            violations += 1
        # affine projection negation check
        if z2 != 0:
            iz = pow(z2, -1, p)
            izn = pow(zn, -1, p)
            if (xn * izn * izn) % p != (x2 * iz * iz) % p:
                violations += 1
            if (yn * izn * izn * izn) % p != (-(y2 * iz * iz * iz)) % p:
                violations += 1
    return violations


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    triples_checked = 0

    violations += check_field(SECP_P, SECP_BETA, 100, rng)
    triples_checked += 100

    for p in SMALL_PRIMES:
        beta = find_beta(p)
        violations += check_field(p, beta, 200, rng)
        triples_checked += 200

    elapsed = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed:.4f}", file=sys.stderr)
    out = {
        "ok": (violations == 0),
        "seed": SEED,
        "fields_checked": 1 + len(SMALL_PRIMES),
        "triples_checked": triples_checked,
        "assertions_checked": triples_checked * 14,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
