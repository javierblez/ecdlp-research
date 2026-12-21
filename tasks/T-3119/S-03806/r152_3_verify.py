import random

# Verify cubic Frobenius reduction pi^3 = (t^2 - p)*pi - t*p on complex Frobenius roots
for p, t in [(101, 2), (211, -11), (307, 17), (409, -5), (503, 0), (601, 23), (701, -14), (809, 9), (907, -19), (1009, 31)]:
    im = (4 * p - t * t) ** 0.5 / 2.0
    pi = complex(t / 2.0, im)
    assert abs(pi**2 - (t * pi - p)) < 1e-8
    assert abs(pi**3 - ((t * t - p) * pi - t * p)) < 1e-6

# Verify TNAF (mu = 1) density ~ 1/3 across 100 random 64-bit scalars
def tnaf(c0, c1, mu=1):
    digits = []
    while c0 != 0 or c1 != 0:
        if c0 & 1:
            u = 2 - ((c0 - 2 * c1) & 3)
            c0 -= u
        else:
            u = 0
        digits.append(u)
        c0, c1 = c1 + mu * (c0 // 2), -(c0 // 2)
    return digits

rng = random.Random(15203)
tot_len, tot_nz = 0, 0
for _ in range(100):
    k = rng.randint(1 << 60, 1 << 64)
    d = tnaf(k, 0, mu=1)
    tot_len += len(d)
    tot_nz += sum(1 for x in d if x != 0)
density = tot_nz / tot_len
assert 0.28 < density < 0.39
print(f"PASS: Cubic Frobenius reduction verified on 10 curves and Koblitz TNAF non-zero density = {density:.4f} (~1/3) across 100 64-bit scalars.")
