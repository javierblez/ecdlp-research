def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(37, 500) if is_prime(p) and p % 3 == 1][:15]
assert len(primes) == 15
for p in primes:
    w = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    assert (w * w + w + 1) % p == 0
    for x in (1, 2, 5, 11, 23):
        r1, r2, r3 = x % p, (w * x) % p, (w * w * x) % p
        disc = (pow(r1 - r2, 2, p) * pow(r2 - r3, 2, p) * pow(r3 - r1, 2, p)) % p
        assert disc == (-27 * pow(x, 6, p)) % p

print(f"PASS: Eisenstein cubic root discriminant (r1-r2)^2(r2-r3)^2(r3-r1)^2 = -27*x^6 verified across {len(primes)} primes p=1 mod 3.")
