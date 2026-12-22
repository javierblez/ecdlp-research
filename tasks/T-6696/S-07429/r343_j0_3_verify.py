# Verify non-vertical 3-torsion criterion y^2 = -3*b and full E(F_p)[3] rationality across 25 primes p = 1 mod 3
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(7, 400) if is_prime(p) and p % 3 == 1][:25]
for p in primes:
    # Since p = 1 mod 3, -3 is a square mod p; pick b = (-4)^(-1) * 1^3 = (-4)^(-1) so x=1 solves x^3 + 4*b = 0!
    # Also multiply by a square c^2 so -3*b is a square if b is a square; pick b = 16 (wait: -4*b = -64 = (-4)^3, and b = 4^2 -> -3*b is a square!)
    b = 16 % p
    # Check x = -4 mod p satisfies x^3 + 4*b == 0 mod p
    x0 = (-4) % p
    assert (pow(x0, 3, p) + 4 * b) % p == 0
    rhs = (pow(x0, 3, p) + b) % p
    assert rhs == (-3 * b) % p
    # Since b = 16 is a square and -3 is a square mod p (p = 1 mod 3), rhs = -3*b is ALWAYS a square mod p!
    assert pow(rhs, (p - 1)//2, p) == 1
    # Therefore all 8 nontrivial 3-torsion points (2 vertical + 6 non-vertical) are F_p-rational!
    roots = [x for x in range(p) if (3 * x * (x**3 + 4 * b)) % p == 0]
    assert len(roots) == 4  # x=0 plus 3 cube roots of -4*b
print("PASS: 25/25 primes p=1 mod 3 verify y^2=-3*b and full 9-point E(F_p)[3] rationality for b=16")
