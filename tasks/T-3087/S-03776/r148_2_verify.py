import random

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_pts(p, A, B):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + A * x + B) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

def ec_add(P, Q, A, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + A) * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, A, p):
    R = None; S = P
    while k > 0:
        if k & 1: R = ec_add(R, S, A, p)
        S = ec_add(S, S, A, p)
        k >>= 1
    return R

# Curve with order divisible by h = 8
p, A, B, N, h = None, 2, 3, None, 8
for cand in range(401, 2000):
    if is_prime(cand) and cand % 4 == 3:
        ord_e = count_pts(cand, A, B)
        if ord_e % h == 0:
            p, N = cand, ord_e; break
assert p is not None

# Find a curve point P and an h-torsion point T
P = next((x, pow((x**3 + A * x + B) % p, (p + 1) // 4, p))
         for x in range(1, p) if pow(pow((x**3 + A * x + B) % p, (p + 1) // 4, p), 2, p) == (x**3 + A * x + B) % p)
T = None
for x in range(1, p):
    rhs = (x**3 + A * x + B) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        cand = ec_mul(N // h, (x, y), A, p)
        if cand is not None and ec_mul(h, cand, A, p) is None:
            T = cand; break
assert T is not None

rng = random.Random(14802)
for _ in range(100):
    k = rng.randint(1, N - 1)
    Q_inj = ec_add(ec_mul(k, P, A, p), T, A, p)
    # Cofactor clearing h * Q_inj == k * (h * P) annihilates injected torsion T!
    assert ec_mul(h, Q_inj, A, p) == ec_mul(k, ec_mul(h, P, A, p), A, p)

print(f"PASS: Cofactor clearing h*(k*P + T) = k*(h*P) annihilated 100/100 injected torsion attacks on y^2 = x^3 + 2x + 3 mod {p} (h={h}).")
