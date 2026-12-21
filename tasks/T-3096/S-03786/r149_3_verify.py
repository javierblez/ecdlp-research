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

primes = [p for p in range(53, 250) if is_prime(p)][:10]
for idx, p in enumerate(primes):
    a, b = 2 + idx, 5 + idx
    if (4 * a**3 + 27 * b**2) % p == 0: b += 1
    d = next(v for v in range(2, p) if pow(v, (p - 1) // 2, p) == p - 1)
    a_t = (a * d * d) % p
    b_t = (b * d * d * d) % p
    n1 = count_pts(p, a, b)
    n2 = count_pts(p, a_t, b_t)
    assert n1 + n2 == 2 * p + 2
    for x in range(min(p, 40)):
        rhs = (x**3 + a * x + b) % p
        dy2 = (rhs * pow(d, p - 2, p)) % p
        if pow(dy2, (p - 1) // 2, p) == 1:
            assert (pow(d, 4, p) * dy2) % p == (pow(d * x, 3, p) + a_t * (d * x) + b_t) % p

print(f"PASS: General short-Weierstrass quadratic twist transfer & #E + #E' = 2p + 2 verified across {len(primes)} curves.")
