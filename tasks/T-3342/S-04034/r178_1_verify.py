# Verify prime-field (d=1) and prime-extension vs composite-extension subfield lattice
def proper_divisors(d):
    return [m for m in range(2, d) if d % m == 0]

assert proper_divisors(1) == []
primes = [d for d in range(2, 101) if not proper_divisors(d)]
composites = [d for d in range(2, 101) if proper_divisors(d)]

assert len(primes) == 25
assert len(composites) == 74
for d in primes:
    assert all(m * n != d for m in range(2, d) for n in range(2, d))
for d in composites:
    m = proper_divisors(d)[0]
    assert 2 <= m < d and (d // m) >= 2 and m * (d // m) == d

print(f"PASS: Subfield factorization barrier verified across d in [1, 100]: d=1 and {len(primes)} prime degrees have 0 nontrivial Weil-descent subfields.")
