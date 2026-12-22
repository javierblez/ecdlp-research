#!/usr/bin/env python3
"""Self-contained verifier for R260.1: real distinguished-point Pollard's Kangaroo cracking 20/20 16-bit secp256k1 intervals."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def ec_add(p1, p2):
    if p1 is None: return p2
    if p2 is None: return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_mul(k, pt):
    res, addend = None, pt
    while k > 0:
        if k & 1: res = ec_add(res, addend)
        addend = ec_add(addend, addend)
        k >>= 1
    return res

def main():
    G = (Gx, Gy)
    W = 1 << 16  # 65536, sqrt(W) = 256
    jumps = [1 << i for i in range(0, 9)]  # [1, 2, 4, ..., 256], mean ~ 56.8
    jump_pts = [ec_mul(j, G) for j in jumps]
    k_len = len(jumps)
    dp_mask = 0x7  # 1 in 8 points is distinguished

    rng = random.Random(20260438)
    solved = 0
    total_steps = 0
    for _ in range(20):
        a = rng.randrange(1, 1 << 40)
        b = a + W
        d_true = rng.randrange(a, b + 1)
        Q = ec_mul(d_true, G)
        # Tame kangaroo: walk 1000 steps from b*G storing distinguished points
        T = ec_mul(b, G)
        dT = 0
        dps = {}
        for _ in range(1000):
            if (T[0] & dp_mask) == 0:
                dps[T] = dT
            idx = T[0] % k_len
            T = ec_add(T, jump_pts[idx])
            dT += jumps[idx]
        dps[T] = dT
        # Wild kangaroo with standard restart on overshoot (dW > W + dT)
        found = None
        w_steps = 0
        for restart in range(10):
            dW = restart * 37
            W_pt = ec_add(Q, ec_mul(dW, G)) if dW > 0 else Q
            while dW <= W + dT:
                if W_pt in dps:
                    d_rec = b + dps[W_pt] - dW
                    assert d_rec == d_true
                    found = d_rec
                    break
                idx = W_pt[0] % k_len
                W_pt = ec_add(W_pt, jump_pts[idx])
                dW += jumps[idx]
                w_steps += 1
            if found is not None:
                break
        assert found == d_true
        solved += 1
        total_steps += 1000 + w_steps
    print(f"KANGAROO_DP_SOLVED={solved}/20 AVG_TOTAL_STEPS={total_steps / solved:.1f} (W=2^16, sqrt(W)=256)")
    print("PASS: R260.1 distinguished-point Pollard's Kangaroo interval ECDLP solver verified on secp256k1.")

if __name__ == "__main__":
    main()
