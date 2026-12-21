import random

n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
rng = random.Random(18401)
for _ in range(25):
    d = rng.randrange(1, n)
    k = rng.randrange(1, n)
    c1 = rng.randrange(1, n)
    c2 = rng.randrange(1, n)
    if c1 == c2: continue
    s1 = (k + c1 * d) % n
    s2 = (k + c2 * d) % n
    d_rec = ((s1 - s2) * pow((c1 - c2) % n, -1, n)) % n
    assert d_rec == d

print("PASS: Schnorr two-transcript forking key extraction verified on 25/25 256-bit secp256k1 instances.")
