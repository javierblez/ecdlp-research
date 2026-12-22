import random

# Verify direct cube-root j=0 hash-to-curve map x = (u^2 - b)^((2p-1)/3) on 25 primes p = 2 mod 3
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(5, 500) if is_prime(p) and p % 3 == 2][:25]
rng = random.Random(3383)
for p in primes:
    b = 7 % p or 1
    exp = (2 * p - 1) // 3
    for _ in range(20):
        u = rng.randrange(p)
        x = pow((u * u - b) % p, exp, p)
        assert (u * u - (pow(x, 3, p) + b)) % p == 0
print("PASS: 25/25 supersingular j=0 primes (500 points) verify direct cube-root hash-to-curve u^2 = x^3 + b")
