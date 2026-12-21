import random

p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
rng = random.Random(14303)
for _ in range(200):
    a, b = rng.randint(1, p - 1), rng.randint(1, p - 1)
    norm = (a*a + b*b) % p
    inv_n = pow(norm, -1, p)
    ia, ib = (a * inv_n) % p, ((-b) * inv_n) % p
    # Verify (a + b*u) * (ia + ib*u) == (1, 0)
    assert (a * ia - b * ib) % p == 1
    assert (a * ib + b * ia) % p == 0

print("PASS: F_{p^2} Frobenius conjugate inversion verified on 200/200 elements mod real BLS12-381 prime p.")
