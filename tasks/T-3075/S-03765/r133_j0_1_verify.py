def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

primes = [p for p in range(37, 300) if is_prime(p)][:20]
for p in primes:
    y = 3
    b = (y * y) % p
    P = (0, y)
    P2 = ec_add(P, P, p)
    assert P2 == (0, (-y) % p)  # 2*P = -P
    assert ec_add(P2, P, p) is None  # 3*P = O

print(f"PASS: j=0 inflection points (0, +-sqrt(b)) satisfy 2*P = -P and 3*P = O across {len(primes)} primes.")
