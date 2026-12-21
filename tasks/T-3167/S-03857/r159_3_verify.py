import random

R = 1 << 256
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N_prime = (-pow(N, -1, R)) % R
rng = random.Random(15903)
for _ in range(200):
    a, b = rng.randrange(N), rng.randrange(N)
    T = a * b
    assert T < N * R
    m = ((T & (R - 1)) * N_prime) & (R - 1)
    assert m < R
    s = T + m * N
    assert s < 2 * N * R
    t = s >> 256
    assert t < 2 * N

print("PASS: Montgomery REDC single-subtraction output bound t < 2*N verified on 200/200 256-bit products mod secp256k1 p.")
