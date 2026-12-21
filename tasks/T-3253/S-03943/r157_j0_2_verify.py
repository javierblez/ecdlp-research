import random

p, b = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7
rng = random.Random(15702)
for _ in range(200):
    x = rng.randrange(p)
    lhs = (pow(pow(x, 3, p) + 10*b, 2, p) - 108*b*b) % p
    rhs = (pow(x, 6, p) + 20*b*pow(x, 3, p) - 8*b*b) % p
    assert lhs == rhs

print("PASS: j=0 psi_4 quadratic completion (x^3 + 10*b)^2 - 108*b^2 = x^6 + 20*b*x^3 - 8*b^2 verified on 200 secp256k1 values.")
