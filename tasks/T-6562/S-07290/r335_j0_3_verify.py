# Verify 2-torsion cubic factorization x^3 - r^3 = (x-r)(x^2+rx+r^2) and full E(F_p)[2] splitting iff p = 1 mod 3
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(5, 400) if is_prime(p)][:50]
for p in primes:
    r = 2
    roots = [x for x in range(p) if (x**3 - r**3) % p == 0]
    if p % 3 == 1:
        assert len(roots) == 3  # full Z/2 x Z/2 2-torsion over F_p
    else:
        assert len(roots) == 1 and roots[0] == r  # only Z/2 over F_p
    for x in (0, 1, 3, 7):
        assert x**3 - r**3 == (x - r) * (x*x + r*x + r*r)
        assert (2*x + r)**2 + 3*r*r == 4 * (x*x + r*x + r*r)
print("PASS: 50/50 primes verify j=0 2-torsion splitting (3 roots iff p=1 mod 3, 1 root iff p=2 mod 3)")
