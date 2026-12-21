import random

p = (1 << 255) - 19
assert p % 8 == 5
k = (p - 5) // 8
sqrt_m1 = pow(2, (p - 1) // 4, p)
assert (sqrt_m1 * sqrt_m1) % p == p - 1

rng = random.Random(16502)
b_pos, b_neg = 0, 0
while b_pos + b_neg < 200:
    u = rng.randrange(1, p)
    a = (pow(u, 3, p) + 486662 * u * u + u) % p
    chi = pow(a, 2 * k + 1, p)
    if chi == 1:
        y = pow(a, k + 1, p)
        assert (y * y) % p == a
        b_pos += 1
    elif chi == p - 1:
        y = (sqrt_m1 * pow(a, k + 1, p)) % p
        assert (y * y) % p == a
        b_neg += 1

print(f"PASS: Real Curve25519 (p = 5 mod 8) square-root decompression verified on 200/200 points (+1={b_pos}, -1={b_neg}).")
