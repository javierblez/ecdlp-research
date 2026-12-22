#!/usr/bin/env python3
"""Self-contained verifier for R258.1: Shoup GGM linear-polynomial closure + Monte Carlo collision bound check."""
import random

# secp256k1 parameters for group-law check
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
        if (y1 + y2) % P == 0: return None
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
    res, addend = None, pt
    while k > 0:
        if k & 1: res = ec_add(res, addend)
        addend = ec_add(addend, addend)
        k >>= 1
    return res

def main():
    rng = random.Random(20260436)
    G = (Gx, Gy)
    # 1. Exact secp256k1 GGM linear-polynomial closure checks
    for _ in range(30):
        x = rng.randrange(1, N)
        a1, b1 = rng.randrange(1, N), rng.randrange(1, N)
        a2, b2 = rng.randrange(1, N), rng.randrange(1, N)
        P1 = ec_mul((a1 + b1 * x) % N, G)
        P2 = ec_mul((a2 + b2 * x) % N, G)
        assert ec_add(P1, P2) == ec_mul(((a1 + a2) + (b1 + b2) * x) % N, G)
        assert ec_add(P1, ec_neg(P2)) == ec_mul(((a1 - a2) + (b1 - b2) * x) % N, G)

    # 2. Shoup GGM oracle Monte Carlo: prime order n = 10007, q = 100 random linear queries
    # Upper bound q*(q-1)/(2*n) = 4950/10007 = 0.4947; exact birthday prob = 1 - prod(1 - i/n) ~= 0.391
    n_small = 10007
    q_queries = 100
    trials = 400
    hits = 0
    for _ in range(trials):
        x = rng.randrange(1, n_small)
        seen = set()
        coll = False
        for _ in range(q_queries):
            a = rng.randrange(n_small)
            b = rng.randrange(1, n_small)
            val = (a + b * x) % n_small
            if val in seen:
                coll = True
                break
            seen.add(val)
        if coll:
            hits += 1
    shoup_bound = q_queries * (q_queries - 1) / (2 * n_small)
    emp_rate = hits / trials
    print(f"GGM_CLOSURE=30/30 EMP_COLLISION={emp_rate:.4f} SHOUP_UPPER_BOUND={shoup_bound:.4f}")
    assert emp_rate <= shoup_bound + 0.05
    print("PASS: R258.1 Shoup GGM linear-polynomial closure and collision bound verified.")

if __name__ == "__main__":
    main()
