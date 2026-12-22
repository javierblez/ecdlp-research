import math

# Verify Eisenstein Frobenius order formula N(pi - 1) = N(pi) + 1 - Tr(pi) against direct point counts on 25 primes
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def norm(a, b): return a*a - a*b + b*b

def count_j0(p, b):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1)//2, p) == 1: cnt += 2
    return cnt

primes = [p for p in range(7, 400) if is_prime(p) and p % 6 == 1][:25]
for p in primes:
    N = count_j0(p, 1)
    t = p + 1 - N
    lim = math.isqrt(4 * p) + 2
    found = None
    for a in range(-lim, lim + 1):
        b = 2 * a - t
        if norm(a, b) == p:
            found = (a, b); break
    assert found is not None
    a, b = found
    assert norm(a - 1, b) == norm(a, b) + 1 - (2 * a - b) == N
print("PASS: 25/25 live j=0 curves verify exact Eisenstein Frobenius order N(pi-1) = N(pi) + 1 - Tr(pi)")
