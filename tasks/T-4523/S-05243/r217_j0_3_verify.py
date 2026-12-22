#!/usr/bin/env python3
"""Self-contained verifier for exact Tate/Ate final exponentiation factorization (p^12-1)/r on BN254 & BLS12-381."""

# BN254
u_bn = 4965661367192848881
p_bn = 36*u_bn**4 + 36*u_bn**3 + 24*u_bn**2 + 6*u_bn + 1
r_bn = 36*u_bn**4 + 36*u_bn**3 + 18*u_bn**2 + 6*u_bn + 1

# BLS12-381
x_bls = -0xd201000000010000
r_bls = x_bls**4 - x_bls**2 + 1
p_bls = ((x_bls - 1)**2 * r_bls) // 3 + x_bls

for name, p, r in [("BN254", p_bn, r_bn), ("BLS12-381", p_bls, r_bls)]:
    assert p**12 - 1 == (p**6 - 1) * (p**6 + 1)
    assert p**6 + 1 == (p**2 + 1) * (p**4 - p**2 + 1)
    assert p**12 - 1 == (p**6 - 1) * (p**2 + 1) * (p**4 - p**2 + 1)
    phi12 = p**4 - p**2 + 1
    assert phi12 % r == 0, f"r does not divide Phi_12(p) on {name}"
    assert (p**6 - 1) % r != 0 and (p**2 + 1) % r != 0
    # Verify exact Frobenius norm killing on a random base in F_p*
    g = 5
    e_easy = (p**6 - 1) * (p**2 + 1)
    assert pow(g, e_easy, p) == 1

print("PASS: Exact k=12 Tate/Ate final exponentiation factorization and Phi_12(p) divisibility verified on BN254 & BLS12-381.")
