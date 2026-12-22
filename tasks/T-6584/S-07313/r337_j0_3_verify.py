import math

# Verify mu_6 unit action (a, b) -> (-b, a - b) preserves Eisenstein norm and generates all 6 sextic-twist orders on 25 primes
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def primitive_root(p):
    phi = p - 1; facs = set(); n = phi; d = 2
    while d * d <= n:
        while n % d == 0: facs.add(d); n //= d
        d += 1
    if n > 1: facs.add(n)
    return next(g for g in range(2, p) if all(pow(g, phi // q, p) != 1 for q in facs))

def norm(a, b): return a*a - a*b + b*b
def mul_w(a, b): return (-b, a - b)

def count_j0(p, b):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1)//2, p) == 1: cnt += 2
    return cnt

primes = [p for p in range(7, 400) if is_prime(p) and p % 6 == 1][:25]
for p in primes:
    g = primitive_root(p)
    actual_orders = sorted(count_j0(p, pow(g, k, p)) for k in range(6))
    lim = math.isqrt(4 * p) + 2
    a0, b0 = next((a, b) for a in range(1, lim) for b in range(1, lim) if norm(a, b) == p)
    # Generate all 6 unit associates (+-1, +-w, +-w^2)
    z = (a0, b0)
    assoc = []
    for _ in range(3):
        assert norm(*z) == p
        assoc.append(z)
        assoc.append((-z[0], -z[1]))
        z = mul_w(*z)
    pred_orders = sorted(norm(a - 1, b) for a, b in assoc)
    assert pred_orders == actual_orders
print("PASS: 25/25 primes verify mu_6 unit action generates the exact 6 sextic-twist orders of j=0 curves")
