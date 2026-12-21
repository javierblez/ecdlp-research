def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(37, 300) if is_prime(p)][:20]
for p in primes:
    a, b = 0, 7
    disc = (-16 * (4 * a**3 + 27 * b**2)) % p
    assert disc == (-432 * b * b) % p and disc != 0
    j_num = (1728 * 4 * a**3) % p
    assert j_num == 0

print(f"PASS: Short Weierstrass j=0 non-singularity (Delta = -432*b^2 != 0, j = 0) verified across {len(primes)} primes.")
