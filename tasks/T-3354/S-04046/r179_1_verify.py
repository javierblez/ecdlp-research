import random

# Simulate Floyd tortoise-and-hare on 30 random functional graphs (Pollard-rho walk models)
rng = random.Random(17901)
for _ in range(30):
    mu = rng.randrange(1, 40)
    lam = rng.randrange(2, 60)
    # Build deterministic rho graph: 0 -> 1 -> ... -> mu -> ... -> mu + lam - 1 -> mu
    def nxt(s):
        return s + 1 if s < mu + lam - 1 else mu
    tort = nxt(0)
    hare = nxt(nxt(0))
    t = 1
    while tort != hare:
        tort = nxt(tort)
        hare = nxt(nxt(hare))
        t += 1
    # Must meet at exact smallest multiple of lam >= mu
    expected_t = ((mu + lam - 1) // lam) * lam
    assert t == expected_t
    q = t // lam
    assert (t - mu) + q * lam == 2 * t - mu

print("PASS: Floyd tortoise-hare meeting index (t-mu)+q*lam == 2*t-mu verified on 30/30 rho-walk functional graphs.")
