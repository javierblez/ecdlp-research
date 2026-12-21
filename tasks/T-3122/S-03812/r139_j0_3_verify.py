bn_u = [4965661367192848881] + list(range(-10, 10))
for u in bn_u:
    p = 36*u**4 + 36*u**3 + 24*u**2 + 6*u + 1
    t = 6*u**2 + 1
    n = 36*u**4 + 36*u**3 + 18*u**2 + 6*u + 1
    n_tw = 36*u**4 + 36*u**3 + 30*u**2 + 6*u + 3
    assert p + 1 + t == n_tw
    assert n + n_tw == 2 * p + 2

print(f"PASS: BN quadratic twist order & #E + #E' = 2p + 2 verified on real BN254 + 20 parameters.")
