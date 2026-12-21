# secp256k1 group order n and GLV endomorphism eigenvalue lambda
n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam_secp = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
assert (lam_secp * lam_secp + lam_secp + 1) % n_secp == 0
assert pow(lam_secp, 3, n_secp) == 1
assert ((1 - lam_secp) * (1 - lam_secp * lam_secp)) % n_secp == 3

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(61, 500) if is_prime(p) and p % 3 == 1][:15]
for p in primes:
    w = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    assert (w * w + w + 1) % p == 0
    assert pow(w, 3, p) == 1
    assert ((1 - w) * (1 - w * w)) % p == 3

print(f"PASS: Endomorphism cube unity and norm(1 - omega) = 3 verified on secp256k1 and {len(primes)} primes p=1 mod 3.")
