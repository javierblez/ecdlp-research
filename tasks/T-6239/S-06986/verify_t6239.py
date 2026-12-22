#!/usr/bin/env python3
"""Recover 25 synthetic secp256k1 discrete logs from representation collisions.

Each instance chooses a synthetic scalar alpha, sets G2 = alpha*G1, and builds
two distinct representations of one public point. The recovered scalar is
checked against alpha and against G2. No external keys are used.
"""

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G1 = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def add(P, Q):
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
    return (x3, (lam * (x1 - x3) - y1) % p)


def mul(k, P):
    k %= n
    R, Q = None, P
    while k:
        if k & 1:
            R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R


def main():
    recovered = 0
    for i in range(1, 26):
        alpha = (i * 7001 + 29) % n
        if alpha == 0:
            raise SystemExit("synthetic scalar was zero")
        G2 = mul(alpha, G1)
        x1 = (i * 1013 + 5) % n
        x2 = (i * 2027 + 9) % n
        y1 = (x1 + i * 17 + 1) % n
        # y1*G1 + y2*G2 = x1*G1 + x2*G2, with G2 = alpha*G1
        y2 = (x2 + (x1 - y1) * pow(alpha, -1, n)) % n
        Y = add(mul(x1, G1), mul(x2, G2))
        Y2 = add(mul(y1, G1), mul(y2, G2))
        if Y != Y2:
            raise SystemExit(f"representations differ on instance {i}")
        if (x1 - y1) % n == 0 or (y2 - x2) % n == 0:
            raise SystemExit(f"degenerate collision on instance {i}")
        dlog = ((x1 - y1) * pow((y2 - x2) % n, -1, n)) % n
        if dlog != alpha or mul(dlog, G1) != G2:
            raise SystemExit(f"recovery failed on instance {i}")
        # The collision relation itself.
        left = mul((x1 - y1) % n, G1)
        right = mul((y2 - x2) % n, G2)
        if left != right:
            raise SystemExit(f"collision relation failed on instance {i}")
        recovered += 1
    if recovered != 25:
        raise SystemExit(f"recovered {recovered}/25")
    print('{"ok": true, "recovered": 25}')


if __name__ == "__main__":
    main()
