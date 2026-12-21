import random

# Verify Floyd meeting index k = ((mu // lam) + 1) * lam satisfies mu <= k and lam | k
# and guarantees tortoise == hare in functional graphs with tail mu and cycle lam
rng = random.Random(14602)
for _ in range(100):
    mu = rng.randint(0, 50)
    lam = rng.randint(1, 50)
    k = ((mu // lam) + 1) * lam
    assert mu <= k and k % lam == 0
    # Simulate functional graph node index after step s: s if s < mu else mu + ((s - mu) % lam)
    node = lambda s: s if s < mu else mu + ((s - mu) % lam)
    assert node(k) == node(2 * k)

print("PASS: Floyd cycle-finding meeting index k = ((mu // lam) + 1) * lam verified on 100 (mu, lam) functional graphs.")
