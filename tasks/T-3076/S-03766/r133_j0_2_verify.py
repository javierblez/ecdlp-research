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

# Find 15 primes p = 1 mod 3 where x^3 = -4b has roots and y^2 = -3b is a square -> full E[3] = Z/3 x Z/3!
found_curves = 0
for p in range(37, 500):
    if not (is_prime(p) and p % 3 == 1): continue
    # Choose b = -3 * s^2 so -3b = 9*s^2 is always a square, and check if -4b = 12*s^2 is a cube
    for s in range(1, p):
        b = (-3 * s * s) % p
        if b == 0: continue
        # Find roots of x^3 = -4b mod p
        rhs_x = (-4 * b) % p
        x_roots = [x for x in range(1, p) if pow(x, 3, p) == rhs_x]
        if len(x_roots) == 3:
            y = (3 * s) % p
            for x in x_roots:
                P = (x, y)
                assert (y * y - (x**3 + b)) % p == 0
                assert (9 * x**4 - 8 * x * y * y) % p == (4 * y * y * x) % p
                P2 = ec_add(P, P, p)
                assert P2 == (x, (-y) % p)
                assert ec_add(P2, P, p) is None
            found_curves += 1
            break
    if found_curves == 15:
        break

assert found_curves == 15
print(f"PASS: psi_3 cube-branch 3-torsion (x^3 + 4b = 0 => 2P = -P, 3P = O) verified across {found_curves} primes p=1 mod 3.")
