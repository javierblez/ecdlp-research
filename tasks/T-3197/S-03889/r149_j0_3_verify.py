import random

n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
assert (lam * lam + lam + 1) % n == 0

rng = random.Random(14903)
for _ in range(200):
    u, v = rng.randrange(n), rng.randrange(n)
    lhs = ((u + v * lam) * (u + v * (-1 - lam))) % n
    rhs = (u * u - u * v + v * v) % n
    assert lhs == rhs

print("PASS: Eisenstein CM norm identity (u + v*lam)*(u + v*(-1-lam)) = u^2 - u*v + v^2 verified on 200/200 pairs mod secp256k1 n.")
