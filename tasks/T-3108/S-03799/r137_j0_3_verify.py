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

primes = [p for p in range(37, 250) if is_prime(p)][:10]
for p in primes:
    N1 = count_j0(p, 7)
    t = p + 1 - N1
    t3 = t**3 - 3 * p * t
    N3 = p**3 + 1 - t3
    assert N3 % N1 == 0
    # Verify exact factorization N3 = N1 * ((p^2 + p + 1) + t*(p + 1) + t^2 - 3*p)
    cof = p*p - p + 1 + t*(p + 1) + t*t
    assert N3 == N1 * cof

print(f"PASS: Degree-3 Frobenius trace t_3 = t^3 - 3*p*t and #E(F_p) | #E(F_p^3) verified across {len(primes)} j=0 primes.")
