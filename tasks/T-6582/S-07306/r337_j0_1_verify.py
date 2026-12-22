import math, random

# Verify Eisenstein Z[w] norm multiplicativity on 250 random pairs + exact prime splitting p = N(a + b*w) for 25 primes p = 1 mod 6
def norm(a, b): return a*a - a*b + b*b
def mul(z1, z2):
    a1, b1 = z1; a2, b2 = z2
    return (a1*a2 - b1*b2, a1*b2 + b1*a2 - b1*b2)

rng = random.Random(3371)
for _ in range(250):
    z1 = (rng.randint(-100, 100), rng.randint(-100, 100))
    z2 = (rng.randint(-100, 100), rng.randint(-100, 100))
    z3 = mul(z1, z2)
    assert norm(*z3) == norm(*z1) * norm(*z2)

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(7, 400) if is_prime(p) and p % 6 == 1][:25]
for p in primes:
    found = None
    lim = math.isqrt(4 * p) + 2
    for a in range(1, lim):
        for b in range(1, lim):
            if norm(a, b) == p:
                found = (a, b); break
        if found: break
    assert found is not None
    # Check norm(pi * pi_bar) = p^2
    a, b = found
    conj = (a - b, -b)
    assert mul(found, conj) == (p, 0)
print("PASS: 250/250 Eisenstein norm products + 25/25 prime splittings p = pi * pi_bar in Z[w] verified")
