def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_j0(p, b):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

primes = [p for p in range(59, 600) if is_prime(p) and p % 4 == 3 and p % 3 == 2][:10]
assert len(primes) == 10
checked_r = 0
for p in primes:
    N = count_j0(p, 1)
    assert N == p + 1  # supersingular!
    # Every odd prime factor r | (p + 1) has embedding degree k = 2 (r | p^2 - 1 and r !| p - 1)
    tmp = N
    for d in range(2, int(tmp**0.5) + 1):
        if tmp % d == 0:
            if d > 2:
                assert (p * p - 1) % d == 0 and (p - 1) % d != 0
                checked_r += 1
            while tmp % d == 0: tmp //= d
    if tmp > 2:
        assert (p * p - 1) % tmp == 0 and (p - 1) % tmp != 0
        checked_r += 1

print(f"PASS: Supersingular k=2 embedding degree verified on {checked_r} odd prime subgroups across {len(primes)} primes p = 11 mod 12.")
