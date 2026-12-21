p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

for mod, root in ((p, beta), (n, lam)):
    g = (-root) % mod
    assert pow(g, 3, mod) == mod - 1
    assert pow(g, 6, mod) == 1
    assert len({pow(g, k, mod) for k in range(6)}) == 6

print("PASS: Real secp256k1 G_6 order-6 cyclic closure (-beta)^3 = -1 & (-beta)^6 = 1 verified mod p and mod n.")
