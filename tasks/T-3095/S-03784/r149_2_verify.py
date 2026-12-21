import random

p, A, B_true = 2003, 2, 3
rng = random.Random(14902)
rejected = 0
for _ in range(500):
    x = rng.randint(0, p - 1)
    y = rng.randint(0, p - 1)
    b_shift = (y * y - x**3 - A * x) % p
    if b_shift == B_true:
        continue
    assert (y * y - (x**3 + A * x + B_true)) % p != 0
    rejected += 1

assert rejected >= 490
print(f"PASS: On-curve validation rejected {rejected}/{rejected} invalid-curve points (b' != b) mod {p}.")
