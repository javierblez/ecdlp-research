#!/usr/bin/env python3
"""Self-contained verifier for R250_j0.3: exact Eisenstein norm divisibility n | (a^2 - a*b + b^2) for secp256k1 GLV kernel."""
import random

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
A1 = 0x3086D221A7D46BCDE86C90E49284EB15
B1 = -0xE4437ED6010E88286F547FA90ABFE4C3
A2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
B2 = 0x3086D221A7D46BCDE86C90E49284EB15

def main():
    s = (LAM * LAM + LAM + 1) // N
    assert LAM * LAM + LAM + 1 == s * N
    rng = random.Random(202604303)
    # Verify on v1, v2, and 50 random integer combinations u*v1 + w*v2 in the GLV kernel
    vecs = [(A1, B1), (A2, B2)]
    for _ in range(50):
        u = rng.randrange(-1000, 1000)
        w = rng.randrange(-1000, 1000)
        vecs.append((u * A1 + w * A2, u * B1 + w * B2))
    for a, b in vecs:
        assert (a + b * LAM) % N == 0
        c = (a + b * LAM) // N
        norm = a * a - a * b + b * b
        rhs = (c * (a - b - b * LAM) + b * b * s) * N
        assert norm == rhs and norm % N == 0
    # Also note N(v1) == N exactly on secp256k1!
    assert A1 * A1 - A1 * B1 + B1 * B1 == N
    print(f"GLV_EISENSTEIN_NORM_DIV={len(vecs)}/{len(vecs)} (N(v1) == n EXACT)")
    print("PASS: R250_j0.3 Eisenstein norm divisibility for GLV kernel vectors verified.")

if __name__ == "__main__":
    main()
