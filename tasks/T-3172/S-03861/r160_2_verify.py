import random

m = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 1 << 512
mu = B // m
assert mu * m <= B

rng = random.Random(16002)
for _ in range(200):
    x = rng.randrange(m * m)
    q_hat = (x * mu) // B
    q_true = x // m
    assert q_hat <= q_true
    assert q_true - q_hat <= 1

print("PASS: Barrett quotient non-overshoot (x * mu) // B <= x // m verified on 200 512-bit inputs mod secp256k1 p.")
