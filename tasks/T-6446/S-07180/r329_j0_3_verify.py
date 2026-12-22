import random

# Verify Brahmagupta-Fibonacci norm multiplicativity in Z[pi] (pi^2 = -p) across 25 primes x 20 random pairs
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(5, 500) if is_prime(p) and p % 3 == 2][:25]
rng = random.Random(3293)
total = 0
for p in primes:
    for _ in range(20):
        a1, b1 = rng.randint(-50, 50), rng.randint(-50, 50)
        a2, b2 = rng.randint(-50, 50), rng.randint(-50, 50)
        lhs = (a1 * a2 - p * b1 * b2) ** 2 + p * (a1 * b2 + b1 * a2) ** 2
        rhs = (a1 ** 2 + p * b1 ** 2) * (a2 ** 2 + p * b2 ** 2)
        assert lhs == rhs
        total += 1
print(f"PASS: {total}/{total} Deuring Z[pi] Brahmagupta-Fibonacci norm identities verified across 25 supersingular primes")
