import random

p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = 1 << 512

rng = random.Random(16001)
for m in (p_secp, n_secp):
    mu = B // m
    for _ in range(100):
        a, b = rng.randrange(m), rng.randrange(m)
        x = a * b
        q_hat = (x * mu) // B
        r = x - q_hat * m
        assert r + q_hat * m == x
        assert 0 <= r < 3 * m
        while r >= m: r -= m
        assert r == x % m

print("PASS: Real 256-bit Barrett modular reduction verified on 200 512-bit products mod secp256k1 p and n.")
