def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_j0(p, b):
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x**3 + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt

primes = [p for p in range(37, 250) if is_prime(p)][:15]
for p in primes:
    b = 5
    d = next(v for v in range(2, p) if pow(v, (p - 1) // 2, p) == p - 1)
    b_twist = (b * pow(d, 3, p)) % p
    n1 = count_j0(p, b)
    n2 = count_j0(p, b_twist)
    assert n1 + n2 == 2 * p + 2, f"Mismatch at p={p}: {n1}+{n2} != {2*p+2}"
    # Verify point transfer d*y^2 = x^3 + b => (d^2*y)^2 = (d*x)^3 + b*d^3
    for x in range(min(p, 40)):
        rhs = (x**3 + b) % p
        dy2 = (rhs * pow(d, p - 2, p)) % p
        if pow(dy2, (p - 1) // 2, p) == 1:
            # y^2 = dy2 => (d^2 y)^2 = d^4 dy2 = (dx)^3 + b d^3
            lhs_t = (pow(d, 4, p) * dy2) % p
            rhs_t = (pow(d * x, 3, p) + b_twist) % p
            assert lhs_t == rhs_t

print(f"PASS: Quadratic twist transfer & #E_b + #E_(b*d^3) = 2p + 2 verified across {len(primes)} primes.")
