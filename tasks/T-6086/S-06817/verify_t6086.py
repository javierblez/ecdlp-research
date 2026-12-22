#!/usr/bin/env python3
"""Pure-Python check of 25 synthetic secp256k1 ECDSA malleable pairs."""
import hashlib
import json

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
A = 0
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)


def inv(x, m):
    return pow(x, -1, m)


def add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    x1, y1 = p
    x2, y2 = q
    if x1 == x2 and (y1 + y2) % P == 0:
        return None
    if p == q:
        lam = (3 * x1 * x1 + A) * inv(2 * y1, P) % P
    else:
        lam = (y2 - y1) * inv(x2 - x1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def mul(k, point):
    k %= N
    result = None
    addend = point
    while k:
        if k & 1:
            result = add(result, addend)
        addend = add(addend, addend)
        k >>= 1
    return result


def on_curve(point):
    if point is None:
        return False
    x, y = point
    return (y * y - (x * x * x + A * x + B)) % P == 0


def sign(d, z, k):
    R = mul(k, G)
    r = R[0] % N
    s = (inv(k, N) * (z + r * d)) % N
    return r, s, R


def verify(Q, z, r, s):
    if not (1 <= r < N and 1 <= s < N):
        return False
    w = inv(s, N)
    u1 = (z * w) % N
    u2 = (r * w) % N
    point = add(mul(u1, G), mul(u2, Q))
    return point is not None and point[0] % N == r


def recover(z, r, s, R):
    # Q = r^{-1} (s R - z G)
    return mul(inv(r, N), add(mul(s, R), mul((-z) % N, G)))


def main():
    seed = 60862026
    ok = 0
    for i in range(25):
        raw = hashlib.sha256(f"{seed}:{i}".encode()).digest()
        d = int.from_bytes(raw, "big") % (N - 1) + 1
        k = int.from_bytes(hashlib.sha256(raw + b"k").digest(), "big") % (N - 1) + 1
        z = int.from_bytes(hashlib.sha256(raw + b"z").digest(), "big") % N
        Q = mul(d, G)
        r, s, R = sign(d, z, k)
        if s == 0 or r == 0:
            raise SystemExit("degenerate signature")
        s2 = (-s) % N
        R2 = (R[0], (-R[1]) % P)
        if not (on_curve(R) and on_curve(R2) and on_curve(Q)):
            raise SystemExit("point off curve")
        if not (verify(Q, z, r, s) and verify(Q, z, r, s2)):
            raise SystemExit("signature failed")
        Q1 = recover(z, r, s, R)
        Q2 = recover(z, r, s2, R2)
        if Q1 != Q or Q2 != Q:
            raise SystemExit("recovery mismatch")
        # The group identity: (-s) * (-R) = z * G + r * Q
        left = mul((-s) % N, R2)
        right = add(mul(z, G), mul(r, Q))
        if left != right:
            raise SystemExit("malleability identity failed")
        ok += 1
    result = {
        "ok": True,
        "pairs": ok,
        "curve": "secp256k1",
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
