#!/usr/bin/env python3
"""Check 25 centered-interval Kangaroo reductions on synthetic secp256k1 instances."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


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
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def mul(pt, scalar):
    result = None
    addend = pt
    k = scalar % N
    while k:
        if k & 1:
            result = add(result, addend)
        addend = add(addend, addend)
        k >>= 1
    return result


def neg(pt):
    if pt is None:
        return None
    x, y = pt
    return (x, (-y) % P)


def main():
    checked = 0
    for i in range(25):
        width = 40 + 3 * i
        a = 1000 + 17 * i
        b = a + width
        secret = a + (11 * i + 5) % (width + 1)
        mid = (a + b) // 2
        radius = max(mid - a, b - mid)
        centered = secret - mid
        if not (-radius <= centered <= radius):
            raise SystemExit("centered scalar left [-M, M]")
        target = mul(G, secret)
        shifted = add(target, neg(mul(G, mid)))
        if mul(G, centered % N) != shifted:
            raise SystemExit("centered relation failed")
        if mul(G, (centered + mid) % N) != target:
            raise SystemExit("unshifted recovery failed")
        checked += 1
    print('{"ok": true, "checked": 25}')


if __name__ == "__main__":
    main()
