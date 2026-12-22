#!/usr/bin/env python3
"""Self-contained verifier for R250_j0.1: exact secp256k1 GLV 2D lattice half-size scalar decomposition."""
import random

# Exact secp256k1 order n and GLV endomorphism eigenvalue lambda (lambda^2 + lambda + 1 = 0 mod n)
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

# Exact secp256k1 GLV short basis vectors v1 = (a1, b1), v2 = (a2, b2)
A1 = 0x3086D221A7D46BCDE86C90E49284EB15
B1 = -0xE4437ED6010E88286F547FA90ABFE4C3
A2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
B2 = 0x3086D221A7D46BCDE86C90E49284EB15

def main():
    assert (LAM * LAM + LAM + 1) % N == 0
    assert (A1 + B1 * LAM) % N == 0
    assert (A2 + B2 * LAM) % N == 0
    c1 = (A1 + B1 * LAM) // N
    c2 = (A2 + B2 * LAM) // N
    assert A1 + B1 * LAM == c1 * N
    assert A2 + B2 * LAM == c2 * N
    det = A1 * B2 - A2 * B1
    assert det == N

    rng = random.Random(20260430)
    max_bits = 0
    for _ in range(50):
        k = rng.randrange(1, N)
        # Round (q1, q2) = round(k * (B2, -B1) / N)
        q1 = (k * B2 + N // 2) // N
        q2 = (k * (-B1) + N // 2) // N
        k1 = k - q1 * A1 - q2 * A2
        k2 = -q1 * B1 - q2 * B2
        assert k1 + k2 * LAM - k == -(q1 * c1 + q2 * c2) * N
        assert (k1 + k2 * LAM - k) % N == 0
        max_bits = max(max_bits, abs(k1).bit_length(), abs(k2).bit_length())
    assert max_bits <= 129
    print(f"SECP256K1_GLV_DECOMP=50/50 MAX_HALF_SCALAR_BITS={max_bits} (full=256)")
    print("PASS: R250_j0.1 secp256k1 GLV 2D lattice half-size scalar decomposition verified.")

if __name__ == "__main__":
    main()
