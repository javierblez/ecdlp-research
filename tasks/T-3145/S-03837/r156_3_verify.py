def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def ec_add(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

primes = [p for p in range(101, 500) if is_prime(p) and p % 4 == 3][:10]
checked = 0
for idx, p in enumerate(primes):
    a = 2 + idx
    y0 = 3 + idx
    b = (y0 * y0) % p  # so P1 = (0, y0) is on the curve!
    P1 = (0, y0)
    for x2 in range(1, p):
        rhs = (x2**3 + a * x2 + b) % p
        y2 = pow(rhs, (p + 1) // 4, p)
        if (y2 * y2) % p == rhs:
            P2 = (x2, y2)
            P3 = ec_add(P1, P2, a, p)
            if P3 is not None:
                x3 = P3[0]
                val = (x2*x2*x3*x3 - 2*(a*x2 + 2*b)*x3 + (a*a - 4*b*x2)) % p
                assert val == 0
                checked += 1
                if checked % 10 == 0: break

assert checked >= 100
print(f"PASS: Semaev f_3(0, x2, x3) = 0 specialization verified on {checked} collinear triples across {len(primes)} general Weierstrass curves.")
