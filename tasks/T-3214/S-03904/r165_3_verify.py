import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
k = (p - 3) // 4
rng = random.Random(16503)
checked = 0
while checked < 200:
    x = rng.randrange(1, p)
    rhs = (pow(x, 3, p) + 7) % p
    if pow(rhs, 2 * k + 1, p) != 1: continue
    y1 = pow(rhs, k + 1, p)
    y2 = (p - y1) % p
    assert (y1 * y1) % p == (y2 * y2) % p == rhs
    assert ((y1 - y2) * (y1 + y2)) % p == 0
    assert (y1 & 1) != (y2 & 1)  # SEC1 02 (even) vs 03 (odd) uniquely selects root
    checked += 1

print("PASS: Real secp256k1 SEC1 02/03 parity uniqueness & difference-of-squares verified on 200/200 keys.")
