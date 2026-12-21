def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(61, 300) if is_prime(p) and p % 4 == 3][:10]
checked = 0
for p in primes:
    r = 3
    b = (-r**3) % p  # so (r, 0) is a 2-torsion point on y^2 = x^3 + b!
    for x in range(p):
        rhs = (x**3 + b) % p
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            xp = (x - r) % p
            assert (y * y - (xp**3 + 3*r*xp*xp + 3*r*r*xp)) % p == 0
            checked += 1
            if checked % 20 == 0: break

assert checked >= 200
print(f"PASS: j=0 2-torsion shift y^2 = x'^3 + 3r*x'^2 + 3r^2*x' verified on {checked} points across {len(primes)} primes.")
