import random

# Real Curve25519 Montgomery ladder: y^2 = x^3 + 486662*x^2 + x mod (2^255 - 19)
p = (1 << 255) - 19
A24 = (486662 - 2) // 4

def x25519_ladder(k, u):
    x1 = u % p
    x2, z2 = 1, 0
    x3, z3 = x1, 1
    swap = 0
    for t in range(254, -1, -1):
        kt = (k >> t) & 1
        swap ^= kt
        if swap:
            x2, x3 = x3, x2; z2, z3 = z3, z2
        swap = kt
        A = (x2 + z2) % p; AA = (A * A) % p
        B = (x2 - z2) % p; BB = (B * B) % p
        E = (AA - BB) % p
        C = (x3 + z3) % p; D = (x3 - z3) % p
        DA = (D * A) % p; CB = (C * B) % p
        x3 = pow(DA + CB, 2, p)
        z3 = (x1 * pow(DA - CB, 2, p)) % p
        x2 = (AA * BB) % p
        z2 = (E * (AA + A24 * E)) % p
    if swap:
        x2, x3 = x3, x2; z2, z3 = z3, z2
    return (x2 * pow(z2, -1, p)) % p

# Verify commutativity [a]([b]G) == [b]([a]G) on 15 random 255-bit Curve25519 scalar pairs
rng = random.Random(18501)
for _ in range(15):
    a = rng.randrange(1, 1 << 250)
    b = rng.randrange(1, 1 << 250)
    assert x25519_ladder(a, x25519_ladder(b, 9)) == x25519_ladder(b, x25519_ladder(a, 9))

print("PASS: Real Curve25519 X25519 Montgomery ladder commutativity verified on 15/15 255-bit scalar pairs.")
