import random

p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = 1 << 512

rng = random.Random(16003)
max_subs = 0
for m in (p_secp, n_secp):
    mu = B // m
    assert B - m < mu * m <= B
    for _ in range(250):
        x = rng.randrange(B)
        q = (x * mu) // B
        r = x - q * m
        assert 0 <= r < 3 * m
        subs = 0
        while r >= m:
            r -= m
            subs += 1
        assert subs <= 2
        assert r == x % m
        if subs > max_subs: max_subs = subs

print(f"PASS: Barrett 2-subtraction residual bound x - q*m < 3*m verified across 500 512-bit inputs (max_subs={max_subs}).")
