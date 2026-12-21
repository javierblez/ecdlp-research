#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R109.1 (EC-ElGamal decryption & additive homomorphism)."""
import json
import math
import random


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def main():
    rng = random.Random(1091)
    p = 1009
    for b in range(2, 30):
        cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
        if all(cnt % d != 0 for d in range(2, math.isqrt(cnt) + 1)):
            r = cnt
            G = next((x, next(c for c in range(1, p) if (c * c) % p == (x * x * x + b) % p)) for x in range(1, p) if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1)
            break

    d = rng.randrange(2, r - 1)
    Q = ec_mul(d, G, p)
    for _ in range(100):
        m1, m2 = rng.randrange(1, r), rng.randrange(1, r)
        M1, M2 = ec_mul(m1, G, p), ec_mul(m2, G, p)
        k1, k2 = rng.randrange(1, r), rng.randrange(1, r)
        C1_1, C2_1 = ec_mul(k1, G, p), ec_add(M1, ec_mul(k1, Q, p), p)
        C1_2, C2_2 = ec_mul(k2, G, p), ec_add(M2, ec_mul(k2, Q, p), p)
        assert ec_add(C2_1, ec_neg(ec_mul(d, C1_1, p), p), p) == M1
        C1_sum = ec_add(C1_1, C1_2, p)
        C2_sum = ec_add(C2_1, C2_2, p)
        assert ec_add(C2_sum, ec_neg(ec_mul(d, C1_sum, p), p), p) == ec_add(M1, M2, p)
    print(json.dumps({"step": "R109.1", "p": p, "r": r, "trials": 100, "all_elgamal_ok": True}, indent=2))


if __name__ == "__main__":
    main()
