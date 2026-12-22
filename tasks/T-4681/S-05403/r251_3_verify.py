#!/usr/bin/env python3
"""Self-contained verifier for randomized 2/3-signature and single-signer Schnorr batch verification on secp256k1."""
import hashlib, random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

def ec_add(A, Bpt):
    if A is None: return Bpt
    if Bpt is None: return A
    x1, y1 = A; x2, y2 = Bpt
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_mul(k, Q):
    k %= N
    R = None; T = Q
    while k:
        if k & 1: R = ec_add(R, T)
        T = ec_add(T, T)
        k >>= 1
    return R

def sign_schnorr(x, P_pub, msg, rng):
    k = rng.randrange(1, N); R = ec_mul(k, G)
    c = int.from_bytes(hashlib.sha256(R[0].to_bytes(32, "big") + P_pub[0].to_bytes(32, "big") + msg).digest(), "big") % N
    return R, c, (k + c * x) % N

rng = random.Random(251001)
for i in range(20):
    xs = [rng.randrange(1, N) for _ in range(3)]
    Ps = [ec_mul(x, G) for x in xs]
    sigs = [sign_schnorr(xs[j], Ps[j], f"b-{i}-{j}".encode(), rng) for j in range(3)]
    t2, t3 = rng.randrange(1, N), rng.randrange(1, N)
    # 3-sig batch
    lhs = ec_mul((sigs[0][2] + t2 * sigs[1][2] + t3 * sigs[2][2]) % N, G)
    rhsR = ec_add(sigs[0][0], ec_add(ec_mul(t2, sigs[1][0]), ec_mul(t3, sigs[2][0])))
    rhsP = ec_add(ec_mul(sigs[0][1], Ps[0]), ec_add(ec_mul((t2 * sigs[1][1]) % N, Ps[1]), ec_mul((t3 * sigs[2][1]) % N, Ps[2])))
    assert lhs == ec_add(rhsR, rhsP)
    # Single-signer 2-msg batch
    R_a, c_a, s_a = sign_schnorr(xs[0], Ps[0], f"sa-{i}".encode(), rng)
    R_b, c_b, s_b = sign_schnorr(xs[0], Ps[0], f"sb-{i}".encode(), rng)
    assert ec_mul((s_a + t2 * s_b) % N, G) == ec_add(ec_add(R_a, ec_mul(t2, R_b)), ec_mul((c_a + t2 * c_b) % N, Ps[0]))

print("PASS: Randomized 3-signature and single-signer Schnorr batch verification passed on 20/20 secp256k1 batches.")
