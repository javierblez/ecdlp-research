import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
rng = random.Random(16603)
for _ in range(100):
    a, b, c, d = [rng.randrange(1, p) for _ in range(4)]
    inv4 = pow((a * b * c * d) % p, -1, p)
    assert (a * (b * c * d * inv4)) % p == 1
    assert (b * (a * c * d * inv4)) % p == 1
    assert (c * (a * b * d * inv4)) % p == 1
    assert (d * (a * b * c * inv4)) % p == 1

vals = [rng.randrange(1, p) for _ in range(128)]
pref = [vals[0]]
for i in range(1, 128): pref.append((pref[-1] * vals[i]) % p)
inv_all = pow(pref[-1], -1, p)
invs = [0] * 128
for i in range(127, 0, -1):
    invs[i] = (pref[i - 1] * inv_all) % p
    inv_all = (inv_all * vals[i]) % p
invs[0] = inv_all
for v, iv in zip(vals, invs): assert (v * iv) % p == 1

print("PASS: Real secp256k1 4-element & 128-walk parallel Montgomery batch-inversion verified.")
