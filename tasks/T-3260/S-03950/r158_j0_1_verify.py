def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(11, 200) if is_prime(p) and p % 3 == 2][:10]
for p in primes:
    k = (p - 2) // 3
    for x in range(1, p):
        assert pow(pow(x, 2 * k + 1, p), 3, p) == x
    # Verify #E_b(F_p) == p + 1 (supersingular, trace t = 0) for b = 7
    cnt = 1
    for x in range(p):
        rhs = (x**3 + 7) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    assert cnt == p + 1

print(f"PASS: Supersingular j=0 cube-root bijection & #E_b(F_p) = p + 1 verified across {len(primes)} primes p = 2 mod 3.")
