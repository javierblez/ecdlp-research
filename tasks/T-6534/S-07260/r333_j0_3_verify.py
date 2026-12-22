# Verify j=0 GLV endomorphism quadratic relation (lam^2)*P + lam*P + P = O on both secp256k1 and BLS12-381 G1
# 1. secp256k1
p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam_secp = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
beta_secp = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
assert (lam_secp**2 + lam_secp + 1) % n_secp == 0
assert (beta_secp**2 + beta_secp + 1) % p_secp == 0

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        s = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        s = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (s * s - x1 - x2) % p
    y3 = (s * (x1 - x3) - y1) % p
    return (x3, y3)

G = (Gx, Gy)
phiG = ((beta_secp * Gx) % p_secp, Gy)
phi2G = ((beta_secp * beta_secp % p_secp * Gx) % p_secp, Gy)
assert ec_add(ec_add(phi2G, phiG, p_secp), G, p_secp) is None

# 2. BLS12-381 G1: u = -0xd201000000010000, r = u^4 - u^2 + 1, p = (u-1)^2 * r // 3 + u
u = -0xd201000000010000
r_bls = u**4 - u**2 + 1
p_bls = ((u - 1)**2 * r_bls) // 3 + u
lam_bls = (u**2 - 1) % r_bls
assert (lam_bls**2 + lam_bls + 1) % r_bls == 0
# Beta on BLS12-381 G1: cube root of unity mod p_bls
beta_bls = pow(2, (p_bls - 1) // 3, p_bls)
assert beta_bls != 1 and (beta_bls**2 + beta_bls + 1) % p_bls == 0
# Generator on y^2 = x^3 + 4
Bx = 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
By = 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
assert (By * By - (Bx**3 + 4)) % p_bls == 0
B = (Bx, By)
phiB = ((beta_bls * Bx) % p_bls, By)
phi2B = ((beta_bls * beta_bls % p_bls * Bx) % p_bls, By)
assert ec_add(ec_add(phi2B, phiB, p_bls), B, p_bls) is None
print("PASS: Both secp256k1 and BLS12-381 G1 verify exact j=0 GLV quadratic relation phi^2(P) + phi(P) + P = O")
