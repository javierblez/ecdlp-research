import random

p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
rng = random.Random(14302)
for _ in range(200):
    a, b, c, d = [rng.randrange(p) for _ in range(4)]
    ac = (a * c) % p
    bd = (b * d) % p
    ab_cd = ((a + b) * (c + d)) % p
    im_kara = (ab_cd - ac - bd) % p
    assert im_kara == (a * d + b * c) % p

print("PASS: F_{p^2} 3-multiplication Karatsuba identity verified on 200 pairs mod real BLS12-381 prime p.")
