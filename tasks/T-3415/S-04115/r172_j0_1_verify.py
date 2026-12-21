import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
rng = random.Random(17201)
for _ in range(25):
    u, v, w = rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p)
    lhs = (pow(u, 3, p) + pow(v, 3, p) + pow(w, 3, p) - 3 * u * v * w) % p
    rhs = ((u + v + w) * (u*u + v*v + w*w - u*v - v*w - w*u)) % p
    assert lhs == rhs

print("PASS: Hessian cube-sum factorization identity verified on 25/25 triples mod secp256k1 prime p.")
