import random

# Verify exact a=0 Jacobian doubling formula on 25 live 256-bit secp256k1 points against affine doubling
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
b = 7
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def affine_double(P):
    x, y = P
    s = (3 * x * x * pow(2 * y, p - 2, p)) % p
    x3 = (s * s - 2 * x) % p
    y3 = (s * (x - x3) - y) % p
    return (x3, y3)

def jac_double(P):
    X, Y, Z = P
    M = (3 * X * X) % p
    S = (4 * X * Y * Y) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * pow(Y, 4, p)) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)

def jac_to_affine(P):
    X, Y, Z = P
    invZ = pow(Z, p - 2, p)
    invZ2 = (invZ * invZ) % p
    invZ3 = (invZ2 * invZ) % p
    return ((X * invZ2) % p, (Y * invZ3) % p)

rng = random.Random(3361)
P_aff = (Gx, Gy)
P_jac = (Gx, Gy, 1)
for _ in range(25):
    lam = rng.randrange(2, p)
    X, Y, Z = (P_jac[0] * lam * lam % p, P_jac[1] * pow(lam, 3, p) % p, P_jac[2] * lam % p)
    assert (Y * Y - (X**3 + b * pow(Z, 6, p))) % p == 0
    P_jac = jac_double((X, Y, Z))
    assert (P_jac[1]**2 - (P_jac[0]**3 + b * pow(P_jac[2], 6, p))) % p == 0
    P_aff = affine_double(P_aff)
    assert jac_to_affine(P_jac) == P_aff
print("PASS: 25/25 live 256-bit secp256k1 randomized-Z Jacobian doublings match affine doubling & curve equation")
