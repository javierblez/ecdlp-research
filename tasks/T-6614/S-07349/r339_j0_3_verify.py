# Verify extension-field multiplicative-group tower inclusion (p - 1) | (p^k - 1) across 25 primes x k=1..12
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(5, 200) if is_prime(p)][:25]
total = 0
for p in primes:
    for k in range(1, 13):
        assert (p**k - 1) % (p - 1) == 0
        assert (p**k - 1) // (p - 1) == sum(p**j for j in range(k))
        total += 1
print(f"PASS: {total}/{total} prime-field tower inclusions (p-1)|(p^k-1) verified across 25 primes and k=1..12")
