import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
rng = random.Random(16602)
for _ in range(200):
    a, b, c = rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p)
    ab = (a * b) % p
    inv_abc = pow((ab * c) % p, -1, p)
    inv_c = (ab * inv_abc) % p
    inv_ab = (c * inv_abc) % p
    inv_b = (a * inv_ab) % p
    inv_a = (b * inv_ab) % p
    assert (a * inv_a) % p == 1 and (b * inv_b) % p == 1 and (c * inv_c) % p == 1

# Also verify 64-walk parallel Pollard-rho batch inversion
vals = [rng.randrange(1, p) for _ in range(64)]
pref = [1] * 64
pref[0] = vals[0]
for i in range(1, 64): pref[i] = (pref[i - 1] * vals[i]) % p
inv_all = pow(pref[-1], -1, p)
invs = [0] * 64
for i in range(63, 0, -1):
    invs[i] = (pref[i - 1] * inv_all) % p
    inv_all = (inv_all * vals[i]) % p
invs[0] = inv_all
for v, iv in zip(vals, invs): assert (v * iv) % p == 1

print("PASS: Real secp256k1 3-element & 64-walk Montgomery batch-inversion verified (200 triples + 64-walk batch).")
