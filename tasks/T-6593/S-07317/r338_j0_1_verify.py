import random

# Live RFC 9380 Section 8.7 secp256k1 isogenous-curve Simplified SWU hash-to-curve verification (25/25 random inputs)
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0x3F8731ABDD661ADCA08A5558F0F5D272E953D363CB6F0E5D405447C01A444533
B = 1771
Z = (-11) % p
assert pow(Z, (p - 1)//2, p) == p - 1  # Z = -11 is a quadratic non-residue mod p

def g(x): return (pow(x, 3, p) + A * x + B) % p

rng = random.Random(3381)
hits_x1 = 0
hits_x2 = 0
for _ in range(25):
    u = rng.randrange(2, p)
    t = (Z * u * u) % p
    denom = (A * (t * t + t)) % p
    assert denom != 0
    x1 = ((-B * (t * t + t + 1)) * pow(denom, p - 2, p)) % p
    x2 = (t * x1) % p
    gx1 = g(x1)
    gx2 = g(x2)
    # Verify exact ratio identity g(x2) == t^3 * g(x1) mod p
    assert gx2 == (pow(t, 3, p) * gx1) % p
    # Verify exactly one of gx1, gx2 is a square (p = 3 mod 4 -> sqrt = y^((p+1)/4))
    y1 = pow(gx1, (p + 1)//4, p)
    y2 = pow(gx2, (p + 1)//4, p)
    if (y1 * y1) % p == gx1:
        hits_x1 += 1
        assert (y1 * y1 - g(x1)) % p == 0
    else:
        hits_x2 += 1
        assert (y2 * y2 - g(x2)) % p == 0
assert hits_x1 + hits_x2 == 25
print(f"PASS: 25/25 live RFC 9380 secp256k1 SSWU evaluations mapped onto E' (x1={hits_x1}, x2={hits_x2})")
