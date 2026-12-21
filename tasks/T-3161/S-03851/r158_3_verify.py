import random

def to_wnaf(k, w):
    mod = 1 << w
    half = 1 << (w - 1)
    digits = []
    while k > 0:
        if k & 1:
            d = k & (mod - 1)
            if d >= half: d -= mod
            k -= d
        else:
            d = 0
        digits.append(d)
        k >>= 1
    return digits

rng = random.Random(15803)
scalars = [rng.randint(1 << 250, 1 << 255) for _ in range(100)]
for w in (2, 3, 4, 5):
    tot_len, tot_nz = 0, 0
    for k in scalars:
        d = to_wnaf(k, w)
        assert sum(val * (1 << i) for i, val in enumerate(d)) == k
        tot_len += len(d)
        tot_nz += sum(1 for val in d if val != 0)
    dens = tot_nz / tot_len
    target = 1.0 / (w + 1)
    assert abs(dens - target) < 0.02, f"w={w}: {dens} vs {target}"

print("PASS: w-NAF exact reconstruction & empirical density ~ 1/(w + 1) verified for w in {2, 3, 4, 5} across 100 256-bit scalars.")
