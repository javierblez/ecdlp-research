import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
rng = random.Random(16601)
for _ in range(200):
    a, b = rng.randrange(1, p), rng.randrange(1, p)
    inv_ab = pow((a * b) % p, -1, p)
    inv_a = (b * inv_ab) % p
    inv_b = (a * inv_ab) % p
    assert (a * inv_a) % p == 1
    assert (b * inv_b) % p == 1

print("PASS: Real secp256k1 2-element Montgomery batch-inversion verified on 200/200 pairs.")
