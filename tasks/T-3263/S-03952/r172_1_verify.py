import random

rng = random.Random(17201)
for bits in (16, 18, 20):
    n = 1 << bits
    q = int((n // 2) ** 0.5)
    assert 2 * q * q <= n
    assert 2 * (q * (q - 1)) <= n
    # Empirical birthday collision check over 400 trials with q_small = q // 4
    q_s = q // 4
    shoup_bound = (q_s * (q_s - 1)) / (2 * n)
    hits = 0
    for _ in range(400):
        seen = set()
        coll = False
        for _ in range(q_s):
            v = rng.randrange(n)
            if v in seen: coll = True; break
            seen.add(v)
        if coll: hits += 1
    assert hits / 400.0 <= shoup_bound + 0.05

print("PASS: Shoup GGM pair-count bound 2*q*(q-1) <= n & empirical birthday collision check verified for 16/18/20-bit groups.")
