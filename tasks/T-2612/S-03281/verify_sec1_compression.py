#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for SEC1PointCompression (Library #67)."""
import json
import random
import time

# secp256k1 (p = 4*k + 3, j = 0, y^2 = x^3 + 7)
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


def ec_mul(k, pt):
    k %= N
    res, cur = None, pt
    while k:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def sec1_compress(pt):
    return (pt[0], pt[1] & 1)


def sec1_decompress(enc, b=7, p=P):
    x, parity = enc
    rhs = (pow(x, 3, p) + b) % p
    r = pow(rhs, (p + 1) // 4, p)
    assert (r * r) % p == rhs
    y = r if (r & 1) == parity else (p - r) % p
    return (x, y)


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122167)
    assert P % 4 == 3
    G = (GX, GY)

    # 1. SEC1 compress/decompress round-trip on 20 random secp256k1 points
    for _ in range(20):
        pt = ec_mul(rng.randrange(1, N), G)
        enc = sec1_compress(pt)
        dec = sec1_decompress(enc)
        assert dec == pt

    # 2. Exhaustive quadratic-twist partition over F_103 (p = 103 = 4*25 + 3, non-square d = 5)
    p2 = 103
    d_ns = 5
    assert pow(d_ns, (p2 - 1) // 2, p2) == p2 - 1
    on_E, on_twist = 0, 0
    for x in range(p2):
        rhs = (pow(x, 3, p2) + 7) % p2
        is_sq_E = (rhs == 0) or (pow(rhs, (p2 - 1) // 2, p2) == 1)
        rhs_tw = (pow(d_ns * x, 3, p2) + 7 * pow(d_ns, 3, p2)) % p2
        is_sq_tw = (rhs_tw == 0) or (pow(rhs_tw, (p2 - 1) // 2, p2) == 1)
        assert is_sq_E or is_sq_tw
        if is_sq_E:
            on_E += 1
        if is_sq_tw:
            on_twist += 1

    # 3. j = 0 complete G_6-orbit cube-invariant check on secp256k1
    assert (BETA * BETA + BETA + 1) % P == 0
    orbit = [((pow(BETA, i, P) * GX) % P, (s * GY) % P) for i in range(3) for s in (1, -1)]
    cubes = {pow(ox, 3, P) for ox, _ in orbit}
    assert len(set(orbit)) == 6 and len(cubes) == 1

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "curve": "secp256k1 (p=3 mod 4, j=0)",
        "sec1_roundtrip_trials": 20,
        "twist_p": p2,
        "on_E_x_count": on_E,
        "on_twist_x_count": on_twist,
        "g6_orbit_size": 6,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
