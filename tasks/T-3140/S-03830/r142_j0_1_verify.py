import random

# Real secp256k1 prime p = 2^256 - 2^32 - 977
R_base = 1 << 256
c_secp = (1 << 32) + 977
p_secp = R_base - c_secp
assert p_secp == 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

rng = random.Random(14201)
for _ in range(200):
    a = rng.randint(0, p_secp - 1)
    b = rng.randint(0, p_secp - 1)
    prod = a * b
    hi, lo = prod >> 256, prod & (R_base - 1)
    folded = hi * c_secp + lo
    assert (prod - folded) == hi * p_secp
    assert folded % p_secp == prod % p_secp

print("PASS: Exact secp256k1 pseudo-Mersenne fold (hi*2^256 + lo) - (hi*(2^32+977) + lo) = hi*p verified on 200 512-bit products.")
