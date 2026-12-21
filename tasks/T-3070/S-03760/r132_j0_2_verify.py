import random

n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam_secp = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
lam2 = (lam_secp * lam_secp) % n_secp

rng = random.Random(13202)
for _ in range(200):
    a = rng.randint(-10**18, 10**18)
    b = rng.randint(-10**18, 10**18)
    lhs = ((a + b * lam_secp) * (a + b * lam2)) % n_secp
    rhs = (a * a - a * b + b * b) % n_secp
    assert lhs == rhs

print("PASS: Eisenstein endomorphism norm (a + b*lam)*(a + b*lam^2) = a^2 - a*b + b^2 verified on 200 pairs mod secp256k1 order n.")
