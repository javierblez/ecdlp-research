#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Proth & Pepin primality certificates, Montgomery ladder, & Shamir's trick."""
import json
import time

t0 = time.perf_counter()

# 1. Proth (1878) primality certificates: n = k * 2^m + 1, odd k < 2^m, a^((n-1)//2) == -1 mod n
proth_cases = [
    (1, 2, 3),     # F_1 = 5
    (1, 4, 3),     # F_2 = 17
    (1, 8, 3),     # F_3 = 257
    (1, 16, 3),    # F_4 = 65537 (Pepin!)
    (3, 2, 2),     # 13
    (5, 3, 3),     # 41
    (3, 5, 5),     # 97
    (7, 4, 3),     # 113
    (3, 6, 5),     # 193
    (5, 7, 3),     # 641
    (9, 7, 5),     # 1153
    (15, 10, 7),   # 15361
]
def is_prime_trial(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True

proth_ok = True
for k, m, a in proth_cases:
    assert (k % 2 == 1) and k < (1 << m) and m >= 1
    n = k * (1 << m) + 1
    if pow(a, (n - 1) // 2, n) != n - 1 or not is_prime_trial(n):
        proth_ok = False

# Pepin Fermat primes F_1..F_4 with base a = 3
pepin_ok = all(
    pow(3, (1 << ((1 << t) - 1)), (1 << (1 << t)) + 1) == (1 << (1 << t))
    for t in (1, 2, 3, 4)
)

# 2. Montgomery ladder & Shamir's trick on E: y^2 = x^3 + 7 mod 1009 (exact affine group ops)
P_EC = 1009

def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P_EC == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P_EC) % P_EC
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P_EC) % P_EC
    x3 = (lam * lam - x1 - x2) % P_EC
    y3 = (lam * (x1 - x3) - y1) % P_EC
    return (x3, y3)

def ec_neg(pt):
    return None if pt is None else (pt[0], (-pt[1]) % P_EC)

def ec_mul_naive(k, pt):
    res = None
    for _ in range(k):
        res = ec_add(res, pt)
    return res

# Find two points on y^2 = x^3 + 7 mod 1009
pts = []
for x in range(P_EC):
    rhs = (x * x * x + 7) % P_EC
    for y in range(1, P_EC):
        if (y * y) % P_EC == rhs:
            pts.append((x, y))
            break
    if len(pts) == 2:
        break
P1, P2 = pts[0], pts[1]

# Montgomery ladder test across 50 scalars
mont_ok = True
for k in range(1, 51):
    bits = [int(c) for c in bin(k)[2:]]
    r0, r1 = None, P1
    for b in bits:
        if b:
            r0, r1 = ec_add(r0, r1), ec_add(r1, r1)
        else:
            r0, r1 = ec_add(r0, r0), ec_add(r0, r1)
        if ec_add(r1, ec_neg(r0)) != P1:
            mont_ok = False
    if r0 != ec_mul_naive(k, P1):
        mont_ok = False

# Shamir's trick test across 25 pairs (k1, k2)
P12 = ec_add(P1, P2)
shamir_ok = True
for k1 in (0, 7, 19, 42, 105):
    for k2 in (0, 5, 23, 61, 99):
        L = max(k1.bit_length(), k2.bit_length(), 1)
        Q = None
        for i in range(L - 1, -1, -1):
            Q = ec_add(Q, Q)
            b1 = (k1 >> i) & 1
            b2 = (k2 >> i) & 1
            if b1 and b2:
                Q = ec_add(Q, P12)
            elif b1:
                Q = ec_add(Q, P1)
            elif b2:
                Q = ec_add(Q, P2)
        exp = ec_add(ec_mul_naive(k1, P1), ec_mul_naive(k2, P2))
        if Q != exp:
            shamir_ok = False

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(proth_ok and pepin_ok and mont_ok and shamir_ok),
    "no_sub_sqrt_claim": True,
    "proth_12_certs_ok": proth_ok,
    "pepin_F1_to_F4_ok": pepin_ok,
    "montgomery_ladder_50_ok": mont_ok,
    "shamir_trick_25_pairs_ok": shamir_ok,
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
