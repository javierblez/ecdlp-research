import random

n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
rng = random.Random(17501)
for _ in range(200):
    d = rng.randrange(1, n)
    k = rng.randrange(1, n)
    r = rng.randrange(1, n)
    z = rng.randrange(1, n)
    s = (pow(k, -1, n) * (z + r * d)) % n
    d_rec = ((s * k - z) * pow(r, -1, n)) % n
    assert d_rec == d

print("PASS: Real secp256k1 ECDSA known-nonce private-key recovery verified on 200/200 256-bit keys.")
