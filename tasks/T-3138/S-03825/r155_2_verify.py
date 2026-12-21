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
    N1 = count_pts(p, 2, 3)
    t = p + 1 - N1
    N2 = p + 1 + t
    assert N1 * N2 == (p + 1) ** 2 - t * t
    assert (p - 1) ** 2 <= N1 * N2 <= (p + 1) ** 2

print(f"PASS: Hasse-Weil extension-order bounds (p - 1)^2 <= #E(F_p)*#E'(F_p) <= (p + 1)^2 verified across {len(primes)} primes.")
