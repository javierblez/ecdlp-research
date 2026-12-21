#!/usr/bin/env python3
"""Check size-6 j=0 automorphism orbits on 20 secp256k1 points."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
B = 7


def on_curve(pt):
    x, y = pt
    return (y * y - x * x * x - B) % P == 0


def cube_root():
    # secp256k1 beta with beta^3 = 1 and beta != 1
    beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    if pow(beta, 3, P) != 1 or beta == 1:
        raise SystemExit("bad beta")
    return beta


class SplitMix64:
    def __init__(self, seed):
        self.state = seed & ((1 << 64) - 1)

    def next(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & ((1 << 64) - 1)
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & ((1 << 64) - 1)
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & ((1 << 64) - 1)
        return (z ^ (z >> 31)) & ((1 << 64) - 1)


def mul_g(k):
    # double-and-add on the generator, affine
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
            lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
        x3 = (lam * lam - x1 - x2) % P
        y3 = (lam * (x1 - x3) - y1) % P
        return (x3, y3)

    k %= N
    acc = None
    cur = (GX, GY)
    while k:
        if k & 1:
            acc = add(acc, cur)
        cur = add(cur, cur)
        k >>= 1
    return acc


def orbit(pt, beta):
    x, y = pt
    pts = []
    cx, cy = x, y
    for _ in range(3):
        pts.append((cx, cy))
        pts.append((cx, (-cy) % P))
        cx = (beta * cx) % P
    return pts


def main():
    beta = cube_root()
    rng = SplitMix64(35312026)
    for i in range(20):
        k = 1 + (rng.next() % (N - 1))
        pt = mul_g(k)
        orb = orbit(pt, beta)
        if len(set(orb)) != 6:
            raise SystemExit(f"orbit size {len(set(orb))} at {i}")
        if not all(on_curve(q) for q in orb):
            raise SystemExit(f"curve check failed at {i}")
        # the stated map (x, y) -> (w x, -y) stays on the curve
        x, y = pt
        image = ((beta * x) % P, (-y) % P)
        if not on_curve(image):
            raise SystemExit(f"automorphism image off curve at {i}")
    print("PASS 20/20")


if __name__ == "__main__":
    main()
