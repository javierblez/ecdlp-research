#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for BrierJoyeAndRegularScalarMul (Library #59)."""
import json
import random
import time

# secp256k1 (j = 0, y^2 = x^3 + 7)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(pt):
    return None if pt is None else (pt[0], (-pt[1]) % P)


def brier_joye_unified(p1, p2, a=0):
    x1, y1 = p1
    x2, y2 = p2
    lam = ((x1 * x1 + x1 * x2 + x2 * x2 + a) * pow((y1 + y2) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def joye_rtl_ladder(k, pt, bits=256):
    r0, r1 = None, pt
    for j in range(bits):
        b = (k >> j) & 1
        if b == 0:
            r1 = ec_add(ec_add(r1, r1), r0)
        else:
            r0 = ec_add(ec_add(r0, r0), r1)
    return r0, r1


def ltr_regular_ladder(k, pt, bits=256):
    r0, r1 = None, pt
    for j in range(bits - 1, -1, -1):
        b = (k >> j) & 1
        if b == 0:
            r0, r1 = ec_add(r0, r0), ec_add(r0, r1)
        else:
            r0, r1 = ec_add(r0, r1), ec_add(r1, r1)
    return r0, r1


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122159)
    G = (GX, GY)
    two_pow_256_G = G
    for _ in range(256):
        two_pow_256_G = ec_add(two_pow_256_G, two_pow_256_G)

    # 1. Brier-Joye unified addition == chord (distinct) AND tangent (doubling) + G_6 CM equivariance
    P2 = brier_joye_unified(G, G)
    assert P2 == ec_add(G, G)
    P3 = brier_joye_unified(G, P2)
    assert P3 == ec_add(G, P2)
    # CM equivariance: phi(P1) + phi(P2) == phi(P1 + P2)
    phi = lambda pt: ((BETA * pt[0]) % P, pt[1])
    assert brier_joye_unified(phi(G), phi(P2)) == phi(P3)
    assert brier_joye_unified(phi(G), phi(G)) == phi(P2)

    # 2. Joye CHES 2007 RTL ladder + fault checksum (R0 + R1 == 2^256 * G) AND LTR ladder + R1 - R0 == G
    trials = 6
    for _ in range(trials):
        k = rng.randrange(1, N)
        r0_rtl, r1_rtl = joye_rtl_ladder(k, G, 256)
        r0_ltr, r1_ltr = ltr_regular_ladder(k, G, 256)
        assert r0_rtl == r0_ltr
        assert ec_add(r0_rtl, r1_rtl) == two_pow_256_G
        assert ec_add(r1_ltr, ec_neg(r0_ltr)) == G

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "curve": "secp256k1 (j=0)",
        "brier_joye_add_dbl_cm_ok": True,
        "ladder_trials_256b": trials,
        "joye_rtl_checksum_ok": True,
        "ltr_diff_checksum_ok": True,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
