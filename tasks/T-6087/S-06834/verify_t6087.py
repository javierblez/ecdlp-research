#!/usr/bin/env python3
"""Recover 25 synthetic secp256k1 scalars from reused nonces. No external keys."""
import hashlib
import json

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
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
        lam = (3 * x1 * x1) * inv(2 * y1, P) % P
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


def sign(d, z, k):
    point = mul(k, G)
    r = point[0] % N
    s = (inv(k, N) * (z + r * d)) % N
    return r, s


def main():
    seed = 60872026
    recovered = 0
    for i in range(25):
        raw = hashlib.sha256(f"{seed}:{i}".encode()).digest()
        d = int.from_bytes(raw, "big") % (N - 1) + 1
        k = int.from_bytes(hashlib.sha256(raw + b"k").digest(), "big") % (N - 1) + 1
        z1 = int.from_bytes(hashlib.sha256(raw + b"z1").digest(), "big") % N
        z2 = int.from_bytes(hashlib.sha256(raw + b"z2").digest(), "big") % N
        if z1 == z2:
            raise SystemExit("messages collided")
        r1, s1 = sign(d, z1, k)
        r2, s2 = sign(d, z2, k)
        if r1 != r2 or s1 == s2 or r1 == 0:
            raise SystemExit("reuse setup failed")
        # d = (s2*z1 - s1*z2) / (r*(s1-s2)) mod n
        num = (s2 * z1 - s1 * z2) % N
        den = (r1 * (s1 - s2)) % N
        d_hat = (num * inv(den, N)) % N
        k_hat = ((z1 - z2) * inv((s1 - s2) % N, N)) % N
        if d_hat != d or k_hat != k:
            raise SystemExit("extraction failed")
        if mul(d_hat, G) != mul(d, G):
            raise SystemExit("public point mismatch")
        recovered += 1
    result = {
        "ok": True,
        "recovered": recovered,
        "curve": "secp256k1",
        "synthetic_keys": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
