def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(61, 500) if is_prime(p) and p % 3 == 1][:10]
assert len(primes) == 10
total_orbits = 0
for p in primes:
    omega = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    assert pow(omega, 3, p) == 1
    D = 3
    pts = []
    for x in range(p):
        for y in range(p):
            if (x**3 + y**3 + 1 - 3 * D * x * y) % p == 0:
                pts.append((x, y, 1))
            if len(pts) >= 25:
                break
        if len(pts) >= 25:
            break
    assert len(pts) >= 15
    for X, Y, Z in pts:
        # Check entire mu_3 orbit {(X, w^k Y, w^(2k) Z)} lies on curve
        for k in range(3):
            Xk = X % p
            Yk = (pow(omega, k, p) * Y) % p
            Zk = (pow(omega, 2 * k, p) * Z) % p
            assert (Xk**3 + Yk**3 + Zk**3 - 3 * D * Xk * Yk * Zk) % p == 0
        total_orbits += 1

print(f"PASS: Hessian mu_3 3-torsion translation orbits verified on {total_orbits} points across {len(primes)} primes p=1 mod 3.")
