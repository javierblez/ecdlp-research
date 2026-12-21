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

curves = []
for p in range(200, 1500):
    if not (is_prime(p) and p % 4 == 3): continue
    N = count_pts(p, 2, 3)
    for h in (2, 4, 6, 8, 12):
        if N % h == 0 and is_prime(N // h):
            curves.append((p, 2, 3, h, N // h))
            break
    if len(curves) == 10:
        break
assert len(curves) == 10

checked = 0
for p, A, B, h, r in curves:
    pts = 0
    for x in range(1, p):
        rhs = (x**3 + A * x + B) % p
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            P = (x, y)
            assert ec_mul(h * r, P, A, p) is None
            hP = ec_mul(h, P, A, p)
            assert ec_mul(r, hP, A, p) is None
            pts += 1; checked += 1
            if pts >= 15: break

print(f"PASS: Cofactor-cleared r-subgroup preservation r*(h*P) = O verified on {checked} points across {len(curves)} composite-order curves.")
