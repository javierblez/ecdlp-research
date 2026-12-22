# Verify Phi_12(p) = p^4 - p^2 + 1 divides p^12 - 1 with exact cofactor (p^6 - 1)*(p^2 + 1) across 50 primes
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(5, 300) if is_prime(p)][:50]
for p in primes:
    phi12 = p**4 - p**2 + 1
    assert (p**12 - 1) % phi12 == 0
    assert (p**12 - 1) // phi12 == (p**6 - 1) * (p**2 + 1)
print("PASS: 50/50 primes verify exact cyclotomic divisibility Phi_12(p) | (p^12 - 1)")
