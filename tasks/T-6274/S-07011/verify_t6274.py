#!/usr/bin/env python3
"""Check 25 synthetic secp256k1 Bulletproofs IPA 2-to-1 folds.

Each instance uses a challenge u and v = u^{-1} modulo the group order.
The folded commitment is compared with P + u^2*L + v^2*R.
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
    G2 = mul(0x9E3779B97F4A7C15 % n, G1)
    checked = 0
    for i in range(1, 26):
        a1 = (i * 1013 + 5) % n
        a2 = (i * 2027 + 9) % n
        u = (i * 3037 + 13) % n
        if u == 0:
            raise SystemExit("challenge was zero")
        v = pow(u, -1, n)
        P = add(mul(a1, G1), mul(a2, G2))
        L = mul(a1, G2)
        R = mul(a2, G1)
        folded_scalar = (u * a1 + v * a2) % n
        folded_gen = add(mul(v, G1), mul(u, G2))
        lhs = mul(folded_scalar, folded_gen)
        rhs = add(add(P, mul((u * u) % n, L)), mul((v * v) % n, R))
        if lhs != rhs:
            raise SystemExit(f"fold failed on instance {i}")
        checked += 1
    if checked != 25:
        raise SystemExit(f"checked {checked}/25")
    print('{"ok": true, "folds": 25}')


if __name__ == "__main__":
    main()
