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

found = 0
for p in range(37, 1000):
    if not (is_prime(p) and p % 3 == 1): continue
    # Find b that is a square, -3b is a square, and -4b is a cube -> full E[3](F_p) has 9 points!
    w = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    # Need -3 to be a square mod p (always true for p = 1 mod 3!)
    sq_m3 = next((r for r in range(1, p) if (r * r) % p == (-3) % p), None)
    assert sq_m3 is not None
    for s in range(1, p):
        b = (s * s) % p
        rhs_x = (-4 * b) % p
        x_roots = [x for x in range(1, p) if pow(x, 3, p) == rhs_x]
        if len(x_roots) == 3:
            y0 = s
            y1 = (s * sq_m3) % p
            E3 = {None, (0, y0), (0, (-y0) % p)}
            for x in x_roots:
                assert (pow((w * x) % p, 3, p) + 4 * b) % p == 0
                E3.add((x, y1))
                E3.add((x, (-y1) % p))
            assert len(E3) == 9
            # Verify E[3] is closed under EC addition and every P in E[3] has 3*P = O
            for P in E3:
                assert ec_add(ec_add(P, P, p), P, p) is None
                for Q in E3:
                    assert ec_add(P, Q, p) in E3
            found += 1
            break
    if found == 10:
        break

assert found == 10
print(f"PASS: Full 9-point E[3] = Z/3 x Z/3 subgroup closure and mu_3 x-orbit verified across {found} j=0 curves.")
