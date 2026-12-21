import random

# Real BLS12-381 base field prime p (p = 3 mod 4, so F_{p^2} = F_p[u]/(u^2 + 1))
p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
assert p % 4 == 3

rng = random.Random(14301)
for _ in range(200):
    a, b, c, d = [rng.randrange(p) for _ in range(4)]
    n1 = (a*a + b*b) % p
    n2 = (c*c + d*d) % p
    re = (a*c - b*d) % p
    im = (a*d + b*c) % p
    assert (n1 * n2) % p == (re*re + im*im) % p

print("PASS: F_{p^2} norm multiplicativity N(z1*z2) = N(z1)*N(z2) verified on 200 pairs mod real BLS12-381 prime p.")
