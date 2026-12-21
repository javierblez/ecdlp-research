bn_u = [4965661367192848881] + list(range(-10, 10))
for u in bn_u:
    p = 36*u**4 + 36*u**3 + 24*u**2 + 6*u + 1
    n = 36*u**4 + 36*u**3 + 18*u**2 + 6*u + 1
    # Exact polynomial identity: (6u^2)^4 - (6u^2)^2 + 1 = n(u) * (36u^4 - 36u^3 + 18u^2 - 6u + 1)
    assert (6*u**2)**4 - (6*u**2)**2 + 1 == n * (36*u**4 - 36*u**3 + 18*u**2 - 6*u + 1)
    # Hence Phi_12(p) = p^4 - p^2 + 1 = 0 mod n (embedding degree k = 12!)
    assert (pow(p, 4, n) - pow(p, 2, n) + 1) % n == 0
    assert (pow(p, 12, n) - 1) % n == 0

print("PASS: BN Phi_12(6u^2) exact factorization and embedding degree k=12 verified on BN254 + 20 parameters.")
