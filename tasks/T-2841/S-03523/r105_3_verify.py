#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2841 (ECDSA-Nonces.3):
End-to-end real-EC ECDSA signing & nonce-reuse / affine-nonce key recovery on 10 certified j=0 curves.
"""
import json
import random


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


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


def ec_mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def ecdsa_sign(z, d, k, G, p, n):
    R = ec_mul(k, G, p)
    r = R[0] % n
    if r == 0:
        return None
    s = (pow(k, -1, n) * (z + r * d)) % n
    if s == 0:
        return None
    return (r, s)


def ecdsa_verify(z, sig, Q, G, p, n):
    r, s = sig
    w = pow(s, -1, n)
    u1 = (z * w) % n
    u2 = (r * w) % n
    P = ec_add(ec_mul(u1, G, p), ec_mul(u2, Q, p), p)
    return P is not None and (P[0] % n) == r


def main():
    rng = random.Random(2841)
    curves = []
    p = 1009
    while len(curves) < 10:
        if p % 6 == 1 and is_prime(p):
            for b in range(2, 30):
                cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
                if is_prime(cnt) and cnt != p:
                    for x in range(1, p):
                        rhs = (x * x * x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else next(c for c in range(1, p) if (c * c) % p == rhs)
                            curves.append((p, b, cnt, (x, y)))
                            break
                    break
        p += 6

    reuse_ok = 0
    affine_ok = 0
    for p, b, n, G in curves:
        for _ in range(10):
            d = rng.randrange(2, n - 1)
            Q = ec_mul(d, G, p)
            # 1. Nonce reuse recovery
            while True:
                k = rng.randrange(2, n - 1)
                z1 = rng.randrange(1, n)
                z2 = rng.randrange(1, n)
                if z1 == z2:
                    continue
                sig1 = ecdsa_sign(z1, d, k, G, p, n)
                sig2 = ecdsa_sign(z2, d, k, G, p, n)
                if sig1 and sig2 and sig1[1] != sig2[1]:
                    assert ecdsa_verify(z1, sig1, Q, G, p, n)
                    assert ecdsa_verify(z2, sig2, Q, G, p, n)
                    r, s1 = sig1
                    _, s2 = sig2
                    d_rec = ((s2 * z1 - s1 * z2) * pow(r * (s1 - s2), -1, n)) % n
                    assert d_rec == d
                    reuse_ok += 1
                    break
            # 2. Affine nonce recovery
            while True:
                k1 = rng.randrange(2, n - 1)
                a = rng.randrange(2, n - 1)
                b_off = rng.randrange(1, n - 1)
                k2 = (a * k1 + b_off) % n
                if k2 < 2:
                    continue
                z1 = rng.randrange(1, n)
                z2 = rng.randrange(1, n)
                sig1 = ecdsa_sign(z1, d, k1, G, p, n)
                sig2 = ecdsa_sign(z2, d, k2, G, p, n)
                if not sig1 or not sig2:
                    continue
                r1, s1 = sig1
                r2, s2 = sig2
                den = (s1 * r2 - a * s2 * r1) % n
                if den == 0:
                    continue
                assert ecdsa_verify(z1, sig1, Q, G, p, n)
                assert ecdsa_verify(z2, sig2, Q, G, p, n)
                num = (a * s2 * z1 - s1 * z2 + s1 * s2 * b_off) % n
                d_rec = (num * pow(den, -1, n)) % n
                assert d_rec == d
                affine_ok += 1
                break

    print(json.dumps({
        "task": "T-2841",
        "curves_tested": len(curves),
        "nonce_reuse_recovered": reuse_ok,
        "affine_nonce_recovered": affine_ok,
        "all_verified_and_recovered": True,
    }, indent=2))


if __name__ == "__main__":
    main()
