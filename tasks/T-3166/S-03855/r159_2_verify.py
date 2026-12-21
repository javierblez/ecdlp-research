import random

R = 1 << 256
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N_prime = (-pow(N, -1, R)) % R
assert (N * N_prime + 1) % R == 0

rng = random.Random(15902)
for _ in range(200):
    T = rng.randrange(N * R)
    m = (T * N_prime) % R
    assert (T + m * N) % R == 0

print("PASS: Montgomery REDC exact limb-clearing divisibility R | (T + ((T*N') mod R)*N) verified on 200 512-bit inputs.")
