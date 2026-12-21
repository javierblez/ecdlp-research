def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(7, 500) if is_prime(p) and p % 6 == 1][:20]
for p in primes:
    # Find (t, v) with t^2 + 3*v^2 = 4*p
    found = False
    for v in range(1, int((4*p/3)**0.5) + 2):
        rem = 4 * p - 3 * v * v
        if rem > 0:
            t = int(rem**0.5)
            if t * t == rem:
                assert (t + 3 * v)**2 + 3 * (t - v)**2 == 4 * (t*t + 3*v*v) == 16 * p
                found = True
                break
    assert found

print(f"PASS: Cubic-twist CM norm conservation (t+3v)^2 + 3*(t-v)^2 = 4*(t^2+3v^2) verified across {len(primes)} primes p = 1 mod 6.")
