import random

n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
r0, r1, t0, t1 = n, lam, 0, 1
sq = int(n ** 0.5)
while r1 >= sq:
    q = r0 // r1
    r0, r1 = r1, r0 - q * r1
    t0, t1 = t1, t0 - q * t1
v11, v12 = r1, -t1
v21, v22 = r0, -t0

rng = random.Random(13602)
for _ in range(200):
    k = rng.randint(1, n - 1)
    c1 = rng.randint(-10**18, 10**18)
    c2 = rng.randint(-10**18, 10**18)
    lhs = (k - c1 * v11 - c2 * v21) + (-c1 * v12 - c2 * v22) * lam
    rhs = k - c1 * (v11 + v12 * lam) - c2 * (v21 + v22 * lam)
    assert lhs == rhs and lhs % n == k

print("PASS: Exact GLV lattice linear-combination identity verified on 200 random decompositions mod secp256k1 n.")
