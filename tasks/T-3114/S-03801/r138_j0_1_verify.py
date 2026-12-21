import random, math

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

# Real Cornacchia algorithm solving p = a^2 + 3*b^2 for primes p = 1 mod 3
def cornacchia_3(p):
    # Find r0 with r0^2 = -3 mod p
    r0 = next(x for x in range(1, p) if (x * x + 3) % p == 0)
    if r0 < p // 2: r0 = p - r0
    r1 = p
    r2 = r0
    lim = math.isqrt(p)
    while r2 > lim:
        r1, r2 = r2, r1 % r2
    rem = p - r2 * r2
    assert rem % 3 == 0
    b = math.isqrt(rem // 3)
    assert r2 * r2 + 3 * b * b == p
    return r2, b

primes = [p for p in range(37, 400) if is_prime(p) and p % 3 == 1][:20]
reps = [cornacchia_3(p) for p in primes]
assert len(reps) == 20

# Verify Loeschian norm multiplicativity across 200 pairs
rng = random.Random(13801)
for _ in range(200):
    (a, b), (c, d) = rng.choice(reps), rng.choice(reps)
    lhs = (a*a + 3*b*b) * (c*c + 3*d*d)
    rhs = (a*c - 3*b*d)**2 + 3 * (a*d + b*c)**2
    assert lhs == rhs

print(f"PASS: Real Cornacchia algorithm solved p = a^2 + 3*b^2 on {len(primes)}/20 primes p=1 mod 3 and verified Loeschian norm composition on 200 pairs.")
