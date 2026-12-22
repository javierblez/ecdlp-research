#!/usr/bin/env python3
"""Self-contained verifier for R255.1: Pippenger windowed scalar decomposition + full 16-point secp256k1 MSM."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def ec_add(p1, p2):
    if p1 is None: return p2
    if p2 is None: return p1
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
    res = None
    addend = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, addend)
        addend = ec_add(addend, addend)
        k >>= 1
    return res

def pippenger_msm(scalars, points, w=4):
    B = 1 << w
    max_bits = max((s.bit_length() for s in scalars), default=0)
    num_windows = (max_bits + w - 1) // w
    total = None
    for win in range(num_windows - 1, -1, -1):
        # Multiply accumulator by B = 2^w
        for _ in range(w):
            total = ec_add(total, total)
        buckets = [None] * B
        shift = win * w
        mask = B - 1
        for s, pt in zip(scalars, points):
            d = (s >> shift) & mask
            if d > 0:
                buckets[d] = ec_add(buckets[d], pt)
        # Running-sum triangular accumulation
        running = None
        win_sum = None
        for d in range(B - 1, 0, -1):
            running = ec_add(running, buckets[d])
            win_sum = ec_add(win_sum, running)
        total = ec_add(total, win_sum)
    return total

def main():
    rng = random.Random(20260433)
    # Precompute 16 distinct secp256k1 points
    G = (Gx, Gy)
    pts = []
    cur = G
    for _ in range(16):
        pts.append(cur)
        cur = ec_add(cur, cur)
    # 1. Window decomposition checks
    B = 1 << 4
    for _ in range(30):
        k = rng.randrange(1, 1 << 32)
        k_lo = k % B
        k_hi = k // B
        assert k == k_lo + B * k_hi
        pt = pts[rng.randrange(16)]
        assert ec_mul(k, pt) == ec_add(ec_mul(k_lo, pt), ec_mul(B, ec_mul(k_hi, pt)))
    # 2. Full 16-point Pippenger MSM vs naive scalar multiplication on 15 random 64-bit scalar vectors
    for _ in range(15):
        scalars = [rng.randrange(1, 1 << 64) for _ in range(16)]
        naive = None
        for s, pt in zip(scalars, pts):
            naive = ec_add(naive, ec_mul(s, pt))
        fast = pippenger_msm(scalars, pts, w=4)
        assert fast == naive
    print("WINDOW_DECOMP=30/30 PIPPENGER_16PT_MSM=15/15")
    print("PASS: R255.1 Pippenger windowed decomposition and 16-point secp256k1 MSM verified.")

if __name__ == "__main__":
    main()
