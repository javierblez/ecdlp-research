import random

# secp256k1 exact GLV parameters (Gallant-Lambert-Vanstone 2001)
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
assert (lam * lam + lam + 1) % n == 0

# Compute short 2D GLV lattice basis via Extended Euclidean Algorithm stopping at r_i < sqrt(n)
def glv_basis(n, lam):
    r0, r1 = n, lam
    t0, t1 = 0, 1
    sq = int(n ** 0.5)
    while r1 >= sq:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    # v1 = (r1, -t1)
    v1 = (r1, -t1)
    q = r0 // r1
    r2, t2 = r0 - q * r1, t0 - q * t1
    v2_a = (r0, -t0)
    v2_b = (r2, -t2)
    v2 = v2_a if v2_a[0]**2 + v2_a[1]**2 <= v2_b[0]**2 + v2_b[1]**2 else v2_b
    return v1, v2

v1, v2 = glv_basis(n, lam)
assert (v1[0] + v1[1] * lam) % n == 0
assert (v2[0] + v2[1] * lam) % n == 0

det = v1[0] * v2[1] - v1[1] * v2[0]
assert abs(det) == n

rng = random.Random(13601)
max_bits = 0
for _ in range(100):
    k = rng.randint(1, n - 1)
    # Babai rounding: c1 = round(k * v2[1] / det), c2 = round(-k * v1[1] / det)
    def div_round(num, den):
        if den < 0: num, den = -num, -den
        return (num + den // 2) // den if num >= 0 else -((-num + den // 2) // den)
    c1 = div_round(k * v2[1], det)
    c2 = div_round(-k * v1[1], det)
    k1 = k - c1 * v1[0] - c2 * v2[0]
    k2 = -c1 * v1[1] - c2 * v2[1]
    assert (k1 + k2 * lam) % n == k
    bits = max(abs(k1).bit_length(), abs(k2).bit_length())
    assert bits <= 129
    max_bits = max(max_bits, bits)

print(f"PASS: Real secp256k1 2D GLV Babai decomposition verified on 100/100 random 256-bit scalars (max component bit-length = {max_bits} <= 129).")
