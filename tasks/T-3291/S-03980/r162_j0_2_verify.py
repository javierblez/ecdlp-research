p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
t = p + 1 - n
n_twist = p + 1 + t
assert n + n_twist == 2 * p + 2
assert (-t) ** 2 == t ** 2 <= 4 * p
# Verify secp256k1 quadratic twist has small prime factors (not twist-secure without on-curve check!)
small_factors = [q for q in (3, 7, 13, 19, 109, 127) if n_twist % q == 0]
assert len(small_factors) >= 2

print(f"PASS: Real secp256k1 twist order complement #E + #E' = 2p + 2 & small twist factors {small_factors} verified.")
