import random

def to_naf(k):
    digits = []
    while k > 0:
        if k & 1:
            d = 2 - (k & 3)  # +1 if k=1 mod 4, -1 if k=3 mod 4
            k -= d
        else:
            d = 0
        digits.append(d)
        k >>= 1
    return digits

rng = random.Random(15801)
tot_len, tot_nz = 0, 0
for _ in range(200):
    k = rng.randint(1 << 250, 1 << 255)
    naf = to_naf(k)
    # Verify exact reconstruction & strict non-adjacency
    val = sum(d * (1 << i) for i, d in enumerate(naf))
    assert val == k
    for i in range(len(naf) - 1):
        assert not (naf[i] != 0 and naf[i + 1] != 0)
    tot_len += len(naf)
    tot_nz += sum(1 for d in naf if d != 0)

density = tot_nz / tot_len
assert 0.30 < density < 0.36
print(f"PASS: NAF exact reconstruction & strict non-adjacency verified on 200/200 256-bit scalars (density = {density:.4f} ~ 1/3).")
