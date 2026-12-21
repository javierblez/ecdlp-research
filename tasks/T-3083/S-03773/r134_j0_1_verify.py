import random

p = 2003
rng = random.Random(13401)
for _ in range(200):
    b = rng.randint(1, p - 1)
    u = rng.randint(1, p - 1)
    disc_b = (-432 * b * b) % p
    b_scaled = (b * pow(u, 6, p)) % p
    disc_scaled = (-432 * b_scaled * b_scaled) % p
    assert disc_scaled == (pow(u, 12, p) * disc_b) % p

print("PASS: Weight-12 modular discriminant sextic scaling Delta(b*u^6) = u^12 * Delta(b) verified on 200 pairs mod 2003.")
