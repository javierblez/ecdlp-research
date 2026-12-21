#!/usr/bin/env python3
"""Check Schnorr completeness and two-transcript extraction on 20 secp256k1 instances."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
A = 0
B = 7


def inv(a, m):
    return pow(a % m, -1, m)


def add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and (y1 + y2) % P == 0:
        return None
    if p1 == p2:
        lam = (3 * x1 * x1 + A) * inv(2 * y1, P) % P
    else:
        lam = (y2 - y1) * inv(x2 - x1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def mul(k, pt):
    k %= N
    acc = None
    cur = pt
    while k:
        if k & 1:
            acc = add(acc, cur)
        cur = add(cur, cur)
        k >>= 1
    return acc


def neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


class SplitMix64:
    def __init__(self, seed):
        self.state = seed & ((1 << 64) - 1)

    def next(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & ((1 << 64) - 1)
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & ((1 << 64) - 1)
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & ((1 << 64) - 1)
        return (z ^ (z >> 31)) & ((1 << 64) - 1)

    def scalar(self):
        x = 0
        while x == 0:
            x = ((self.next() << 192) | (self.next() << 128) | (self.next() << 64) | self.next()) % N
        return x


def main():
    G = (GX, GY)
    rng = SplitMix64(35282026)
    for i in range(20):
        x = rng.scalar()
        k = rng.scalar()
        e1 = rng.scalar()
        e2 = rng.scalar()
        while e2 == e1:
            e2 = rng.scalar()
        pub = mul(x, G)
        # completeness: s = k + e*x, R = k*G, and s*G = R + e*pub
        s = (k + e1 * x) % N
        R = mul(k, G)
        left = mul(s, G)
        right = add(R, mul(e1, pub))
        if left != right:
            raise SystemExit(f"completeness failed at {i}")
        s2 = (k + e2 * x) % N
        # forking extraction: x = (s1 - s2) / (e1 - e2)
        x_rec = ((s - s2) * inv(e1 - e2, N)) % N
        if x_rec != x:
            raise SystemExit(f"extraction failed at {i}")
        k_rec = (s - e1 * x_rec) % N
        if k_rec != k or mul(k_rec, G) != R:
            raise SystemExit(f"nonce recovery failed at {i}")
    print("PASS 20/20")


if __name__ == "__main__":
    main()
