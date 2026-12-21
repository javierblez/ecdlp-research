#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for KaratsubaToomAndComb (Library #55)."""
import json
import random
import time

# secp256k1 (j = 0, y^2 = x^3 + 7)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8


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


def fp2_mul(a, b, beta, p):
    return ((a[0] * b[0] + beta * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def fp2_karatsuba(a, b, beta, p):
    v0 = (a[0] * b[0]) % p
    v1 = (a[1] * b[1]) % p
    v2 = ((a[0] + a[1]) * (b[0] + b[1])) % p
    return ((v0 + beta * v1) % p, (v2 - v0 - v1) % p)


def fp6_mul(a, b, xi, p):
    c0 = (a[0] * b[0] + xi * (a[1] * b[2] + a[2] * b[1])) % p
    c1 = (a[0] * b[1] + a[1] * b[0] + xi * a[2] * b[2]) % p
    c2 = (a[0] * b[2] + a[1] * b[1] + a[2] * b[0]) % p
    return (c0, c1, c2)


def fp6_karatsuba(a, b, xi, p):
    v0 = (a[0] * b[0]) % p
    v1 = (a[1] * b[1]) % p
    v2 = (a[2] * b[2]) % p
    m01 = ((a[0] + a[1]) * (b[0] + b[1])) % p
    m02 = ((a[0] + a[2]) * (b[0] + b[2])) % p
    m12 = ((a[1] + a[2]) * (b[1] + b[2])) % p
    return (
        (v0 + xi * (m12 - v1 - v2)) % p,
        (m01 - v0 - v1 + xi * v2) % p,
        (m02 - v0 - v2 + v1) % p,
    )


def toom3_mul(a, b, B, p):
    a0, a1, a2 = a
    b0, b1, b2 = b
    inv2, inv6 = pow(2, -1, p), pow(6, -1, p)
    r0 = (a0 * b0) % p
    r1 = ((a0 + a1 + a2) * (b0 + b1 + b2)) % p
    rm1 = ((a0 - a1 + a2) * (b0 - b1 + b2)) % p
    rm2 = ((a0 - 2 * a1 + 4 * a2) * (b0 - 2 * b1 + 4 * b2)) % p
    rinf = (a2 * b2) % p
    c0 = r0
    c4 = rinf
    c2 = ((r1 + rm1) * inv2 - r0 - rinf) % p
    c3 = ((r1 + 3 * rm1 - rm2 - 3 * r0 + 12 * rinf) * inv6) % p
    c1 = ((r1 - rm1) * inv2 - c3) % p
    return (c0 + c1 * B + c2 * pow(B, 2, p) + c3 * pow(B, 3, p) + c4 * pow(B, 4, p)) % p


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122155)

    # 1. Karatsuba F_p2 (beta = -1, BLS12-style) and F_p6 (xi = 11) + 2-mul complex squaring
    for _ in range(20):
        a2 = (rng.randrange(P), rng.randrange(P))
        b2 = (rng.randrange(P), rng.randrange(P))
        assert fp2_karatsuba(a2, b2, -1, P) == fp2_mul(a2, b2, -1, P)
        sq_ref = fp2_mul(a2, a2, -1, P)
        sq_2m = (((a2[0] + a2[1]) * (a2[0] - a2[1])) % P, (2 * a2[0] * a2[1]) % P)
        assert sq_ref == sq_2m

        a6 = tuple(rng.randrange(P) for _ in range(3))
        b6 = tuple(rng.randrange(P) for _ in range(3))
        assert fp6_karatsuba(a6, b6, 11, P) == fp6_mul(a6, b6, 11, P)

    # 2. Toom-3 5-point Bodrato multiplication over secp256k1 F_p
    for _ in range(20):
        a = [rng.randrange(P) for _ in range(3)]
        b = [rng.randrange(P) for _ in range(3)]
        B = 1 << 86
        lhs = ((a[0] + a[1] * B + a[2] * B * B) * (b[0] + b[1] * B + b[2] * B * B)) % P
        rhs = toom3_mul(a, b, B, P)
        assert lhs == rhs

    # 3. Lim-Lee fixed-base comb (w = 4 teeth, d = 64 stride, 256-bit secp256k1)
    G = (GX, GY)
    w, d = 4, 64
    teeth = [ec_mul(1 << (t * d), G) for t in range(w)]
    table = [None] * (1 << w)
    for mask in range(1 << w):
        acc = None
        for t in range(w):
            if (mask >> t) & 1:
                acc = ec_add(acc, teeth[t])
        table[mask] = acc

    comb_trials = 8
    for _ in range(comb_trials):
        s = rng.randrange(0, N)
        acc = None
        for j in range(d - 1, -1, -1):
            acc = ec_add(acc, acc)
            mask = 0
            for t in range(w):
                if (s >> (t * d + j)) & 1:
                    mask |= (1 << t)
            acc = ec_add(acc, table[mask])
        assert acc == ec_mul(s, G)

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "field": "secp256k1 F_p",
        "karatsuba_fp2_fp6_trials": 20,
        "toom3_trials": 20,
        "comb_w": w,
        "comb_d": d,
        "comb_trials": comb_trials,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
