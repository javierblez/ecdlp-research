import random

p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
rng = random.Random(14402)
for _ in range(200):
    a0, a1, a2, b0, b1, b2 = [rng.randrange(p) for _ in range(6)]
    v0, v1, v2 = (a0*b0)%p, (a1*b1)%p, (a2*b2)%p
    assert ((a0 + a1)*(b0 + b1) - v0 - v1) % p == (a0*b1 + a1*b0) % p
    assert ((a0 + a2)*(b0 + b2) - v0 - v2) % p == (a0*b2 + a2*b0) % p
    assert ((a1 + a2)*(b1 + b2) - v1 - v2) % p == (a1*b2 + a2*b1) % p

print("PASS: F_{p^6} 6-multiplication Karatsuba cross-terms verified on 200/200 tuples mod BLS12-381 prime p.")
