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

primes = [p for p in range(37, 300) if is_prime(p)][:30]
for idx, p in enumerate(primes):
    a, b = 2 + (idx % 5), 3 + (idx % 7)
    if (4 * a**3 + 27 * b**2) % p == 0: b += 1
    N = count_pts(p, a, b)
    t = p + 1 - N
    assert N % 2 == t % 2
    has_2tors = any((x**3 + a * x + b) % p == 0 for x in range(p))
    assert (N % 2 == 0) == has_2tors

print(f"PASS: Schoof l=2 parity law (#E(F_p) = t mod 2 <=> 2-torsion root exists) verified across {len(primes)} curves.")
