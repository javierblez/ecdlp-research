def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_j0(p, b):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

primes = [p for p in range(37, 250) if is_prime(p) and p % 3 == 1][:10]
assert len(primes) == 10
for p in primes:
    # Find generator g of F_p*
    g = next(a for a in range(2, p) if all(pow(a, (p - 1) // q, p) != 1 for q in range(2, p) if is_prime(q) and (p - 1) % q == 0))
    orders = sorted(count_j0(p, pow(g, k, p)) for k in range(6))
    # Find (t, c) with 4*p = t^2 + 3*c^2
    t = p + 1 - count_j0(p, 1)
    rem = 4 * p - t * t
    assert rem > 0 and rem % 3 == 0
    c2 = rem // 3
    c = int(round(c2 ** 0.5))
    assert c * c == c2
    # Check cubic-twist Eisenstein norm identity: 16*p = (-t + 3*c)^2 + 3*(t + c)^2
    assert 16 * p == (-t + 3 * c) ** 2 + 3 * (t + c) ** 2
    expected = sorted([
        p + 1 - t, p + 1 + t,
        p + 1 - (t + 3 * c) // 2, p + 1 + (t + 3 * c) // 2,
        p + 1 - (t - 3 * c) // 2, p + 1 + (t - 3 * c) // 2,
    ])
    assert orders == expected, f"Mismatch at p={p}: {orders} vs {expected}"

print(f"PASS: Cubic-twist Eisenstein norm identity & full 6-twist order spectrum verified across {len(primes)} primes p=1 mod 3.")
