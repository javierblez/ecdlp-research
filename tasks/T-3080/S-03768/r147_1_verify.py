import random

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_pts(p, B):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + B) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

p, B, n = 1831, 7, count_pts(1831, 7)
assert is_prime(p) and is_prime(n)

def ec_add(P, Q):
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

def ec_mul(k, P):
    R = None; S = P
    while k > 0:
        if k & 1: R = ec_add(R, S)
        S = ec_add(S, S)
        k >>= 1
    return R

G = next((x, pow((x**3 + B) % p, (p + 1) // 4, p))
         for x in range(1, p) if pow(pow((x**3 + B) % p, (p + 1) // 4, p), 2, p) == (x**3 + B) % p)

def canon(P):
    if P is None: return None, 1
    x, y = P
    if y <= p - y: return (x, y), 1
    return (x, p - y), -1

# Real Pollard-Rho with Negation-Map equivalence-class table (DP / full table on canonical x-coord)
rng = random.Random(14701)
solved = 0
neg_hits = 0
for _ in range(25):
    k_secret = rng.randint(1, n - 1)
    Q = ec_mul(k_secret, G)
    found = None
    for _ in range(10):
        # 16 additive walk steps
        steps = [(rng.randint(1, n - 1), rng.randint(1, n - 1)) for _ in range(16)]
        step_pts = [ec_add(ec_mul(a, G), ec_mul(b, Q)) for a, b in steps]
        seen = {}
        a, b = rng.randint(1, n - 1), rng.randint(1, n - 1)
        X = ec_add(ec_mul(a, G), ec_mul(b, Q))
        for _ in range(600):
            cX, sgn = canon(X)
            ca, cb = (a * sgn) % n, (b * sgn) % n
            if cX in seen:
                a0, b0 = seen[cX]
                # Try both same-sign and negation-map collision
                for num, den, is_neg in [
                    ((a0 - ca) % n, (cb - b0) % n, False),
                    ((a0 + ca) % n, (-(b0 + cb)) % n, True),
                ]:
                    if den != 0:
                        d = (num * pow(den, n - 2, n)) % n
                        if ec_mul(d, G) == Q:
                            found = d
                            if is_neg: neg_hits += 1
                            break
                if found is not None: break
            else:
                seen[cX] = (ca, cb)
            idx = (cX[0] if cX is not None else 0) & 15
            da, db = steps[idx]
            X = ec_add(X, step_pts[idx])
            a, b = (a + da) % n, (b + db) % n
        if found is not None: break
    assert found == k_secret
    solved += 1

print(f"PASS: Pollard-Rho with Negation-Map equivalence classes solved {solved}/25 ECDLP instances on y^2 = x^3 + 7 mod {p} (n={n}).")
