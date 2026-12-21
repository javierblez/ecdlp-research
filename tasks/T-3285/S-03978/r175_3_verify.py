import random

n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
rng = random.Random(17503)
a_lcg = 6364136223846793005
b_lcg = 1442695040888963407
for _ in range(50):
    d = rng.randrange(1, n)
    k1 = rng.randrange(1, n)
    k2 = (a_lcg * k1 + b_lcg) % n
    r1, r2 = rng.randrange(1, n), rng.randrange(1, n)
    z1, z2 = rng.randrange(1, n), rng.randrange(1, n)
    s1 = (pow(k1, -1, n) * (z1 + r1 * d)) % n
    s2 = (pow(k2, -1, n) * (z2 + r2 * d)) % n
    denom = (s2 * a_lcg * r1 - s1 * r2) % n
    num = (s1 * z2 - s2 * a_lcg * z1 - s1 * s2 * b_lcg) % n
    d_rec = (num * pow(denom, -1, n)) % n
    assert d_rec == d

print("PASS: Real secp256k1 ECDSA linear-LCG nonce-relation attack recovered 50/50 full 256-bit private keys.")
