# Verify exact discriminant -432*r^6 and j = 54000 invariant of Y^2 = X^3 - 15*r^2*X - 22*r^3 across 25 primes
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(11, 400) if is_prime(p)][:25]
for p in primes:
    for r in (1, 2, 3, 5):
        A = -15 * r * r
        B = -22 * r**3
        delta_term = 4 * A**3 + 27 * B**2
        assert delta_term == -432 * r**6
        assert 1728 * (4 * A**3) == 54000 * delta_term
        assert (1728 * 4 * pow(A, 3, p) * pow(delta_term % p, p - 2, p)) % p == 54000 % p
print("PASS: 25/25 primes (100 curves) verify exact discriminant -432*r^6 and j = 54000 invariant")
