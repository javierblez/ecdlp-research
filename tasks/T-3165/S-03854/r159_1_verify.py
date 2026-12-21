import random

R = 1 << 256
p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

rng = random.Random(15901)
for N in (p_secp, n_secp):
    N_inv_neg = (-pow(N, -1, R)) % R
    R_inv = pow(R, -1, N)
    for _ in range(100):
        a = rng.randrange(N)
        b = rng.randrange(N)
        T = a * b
        m = ((T & (R - 1)) * N_inv_neg) & (R - 1)
        s = T + m * N
        assert (s & (R - 1)) == 0
        t = s >> 256
        assert t * R - T == m * N
        if t >= N: t -= N
        assert t == (T * R_inv) % N

print("PASS: Real 256-bit Montgomery REDC soundness verified on 200 products mod secp256k1 p and n.")
