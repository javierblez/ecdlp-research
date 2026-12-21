#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for PippengerMSMAndGLV (Library #50)."""
import json
import random
import time

# secp256k1 (j = 0, y^2 = x^3 + 7)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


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


def ec_mul(k, pt):
    k %= N
    res, cur = None, pt
    while k:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def phi_glv(pt):
    return None if pt is None else ((BETA * pt[0]) % P, pt[1])


def pippenger_unsigned(pts, scalars, c=4, bits=256):
    W = 1 << c
    num_win = (bits + c - 1) // c
    acc = None
    for j in range(num_win - 1, -1, -1):
        for _ in range(c):
            acc = ec_add(acc, acc)
        buckets = [None] * W
        shift = j * c
        mask = W - 1
        for pt, s in zip(pts, scalars):
            d = (s >> shift) & mask
            if d:
                buckets[d] = ec_add(buckets[d], pt)
        # Running-sum triangle loop (zero scalar multiplications)
        running, tri = None, None
        for b in range(W - 1, 0, -1):
            running = ec_add(running, buckets[b])
            tri = ec_add(tri, running)
        acc = ec_add(acc, tri)
    return acc


def pippenger_signed_window(pts, sdigits, H):
    buckets = [None] * (H + 1)
    for pt, sd in zip(pts, sdigits):
        if sd > 0:
            buckets[sd] = ec_add(buckets[sd], pt)
        elif sd < 0:
            buckets[-sd] = ec_add(buckets[-sd], ec_neg(pt))
    running, tri = None, None
    for b in range(H, 0, -1):
        running = ec_add(running, buckets[b])
        tri = ec_add(tri, running)
    return tri


def straus_shamir(pts, scalars, bits=256):
    acc = None
    for bit in range(bits - 1, -1, -1):
        acc = ec_add(acc, acc)
        for pt, s in zip(pts, scalars):
            if (s >> bit) & 1:
                acc = ec_add(acc, pt)
    return acc


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122150)
    G = (GX, GY)
    assert (BETA ** 3) % P == 1 and (LAM * LAM + LAM + 1) % N == 0
    assert phi_glv(G) == ec_mul(LAM, G)

    n = 16
    pts = [ec_mul(rng.randrange(1, N), G) for _ in range(n)]
    scalars = [rng.randrange(0, N) for _ in range(n)]

    # 1. Naive reference MSM
    ref = None
    for pt, s in zip(pts, scalars):
        ref = ec_add(ref, ec_mul(s, pt))

    # 2. Unsigned Pippenger with c = 4 and c = 6
    pip4 = pippenger_unsigned(pts, scalars, c=4, bits=256)
    pip6 = pippenger_unsigned(pts, scalars, c=6, bits=256)
    assert pip4 == ref and pip6 == ref

    # 3. Signed-digit half-bucket single window (H = 8)
    sdigits = [rng.randint(-8, 8) for _ in range(n)]
    signed_ref = None
    for pt, sd in zip(pts, sdigits):
        signed_ref = ec_add(signed_ref, ec_mul(sd % N, pt))
    signed_pip = pippenger_signed_window(pts, sdigits, H=8)
    assert signed_pip == signed_ref

    # 4. Straus-Shamir simultaneous MSM
    ss = straus_shamir(pts, scalars, bits=256)
    assert ss == ref

    # 5. j = 0 GLV 2-split MSM (half-length 128-bit positive + signed k0, k1)
    k0s = [rng.randrange(0, 1 << 127) for _ in range(n)]
    k1s = [rng.randrange(0, 1 << 127) for _ in range(n)]
    ks = [(a + LAM * b) % N for a, b in zip(k0s, k1s)]
    glv_ref = None
    for pt, k in zip(pts, ks):
        glv_ref = ec_add(glv_ref, ec_mul(k, pt))
    glv_pts = pts + [phi_glv(pt) for pt in pts]
    glv_scalars = k0s + k1s
    glv_pip = pippenger_unsigned(glv_pts, glv_scalars, c=4, bits=128)
    assert glv_pip == glv_ref

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "curve": "secp256k1 (j=0)",
        "num_points": n,
        "pippenger_c4_ok": pip4 == ref,
        "pippenger_c6_ok": pip6 == ref,
        "signed_half_bucket_ok": signed_pip == signed_ref,
        "straus_shamir_ok": ss == ref,
        "glv_two_split_128b_ok": glv_pip == glv_ref,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
