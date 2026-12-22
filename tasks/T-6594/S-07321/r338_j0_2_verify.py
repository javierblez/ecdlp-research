import random

# Verify SWU quadratic-character flip g1 * g2 == Z * (Z * u^3 * g1)^2 on 50 live secp256k1 SSWU pairs
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0x3F8731ABDD661ADCA08A5558F0F5D272E953D363CB6F0E5D405447C01A444533
B = 1771
Z = (-11) % p
def g(x): return (pow(x, 3, p) + A * x + B) % p
def leg(a): return pow(a, (p - 1)//2, p)

rng = random.Random(3382)
for _ in range(50):
    u = rng.randrange(2, p)
    t = (Z * u * u) % p
    x1 = ((-B * (t * t + t + 1)) * pow((A * (t * t + t)) % p, p - 2, p)) % p
    x2 = (t * x1) % p
    g1, g2 = g(x1), g(x2)
    assert (g1 * g2) % p == (Z * pow((Z * pow(u, 3, p) * g1) % p, 2, p)) % p
    assert (leg(g1) * leg(g2)) % p == p - 1  # opposite Legendre symbols!
print("PASS: 50/50 live secp256k1 SSWU pairs verify g1*g2 = Z*(Z*u^3*g1)^2 and opposite Legendre symbols")
