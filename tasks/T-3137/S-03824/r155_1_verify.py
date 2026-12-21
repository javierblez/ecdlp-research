def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_pts(p, a, b):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + a * x + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

primes = [p for p in range(37, 300) if is_prime(p)][:25]
for p in primes:
    N = count_pts(p, 2, 3)
    t = p + 1 - N
    assert t * t <= 4 * p
    assert (N - (p + 1)) ** 2 <= 4 * p
    assert 4 * p - t * t >= 0

print(f"PASS: Hasse-Weil quadratic interval bounds (N - (p + 1))^2 <= 4*p verified across {len(primes)} prime-field curves.")
