import random

# Prime-order j=0 curve y^2 = x^3 + 7 mod p = 1831 (n = 1753, p = 1 mod 3, n = 1 mod 3)
p, b, n = 1831, 7, 1753
w = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)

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

def ec_neg(P): return None if P is None else (P[0], (-P[1]) % p)

def ec_mul_count(k, P):
    R = None; S = P; dbls = 0
    for bit in bin(k)[2:]:
        if R is not None: R = ec_add(R, R); dbls += 1
        if bit == '1': R = ec_add(R, P)
    return R, dbls

def shamir_mul_count(k1, P1, k2, P2):
    if k1 < 0: k1, P1 = -k1, ec_neg(P1)
    if k2 < 0: k2, P2 = -k2, ec_neg(P2)
    P12 = ec_add(P1, P2)
    L = max(k1.bit_length(), k2.bit_length())
    R = None; dbls = 0
    for i in range(L - 1, -1, -1):
        if R is not None: R = ec_add(R, R); dbls += 1
        b1 = (k1 >> i) & 1; b2 = (k2 >> i) & 1
        if b1 and b2: R = ec_add(R, P12)
        elif b1: R = ec_add(R, P1)
        elif b2: R = ec_add(R, P2)
    return R, dbls

G = next((x, pow((x**3 + b) % p, (p + 1) // 4, p))
         for x in range(1, p) if pow(pow((x**3 + b) % p, (p + 1) // 4, p), 2, p) == (x**3 + b) % p)
phiG = ((w * G[0]) % p, G[1])
# Find eigenvalue lam of phi on <G>
lam = next(l for l in range(2, n) if (l * l + l + 1) % n == 0 and ec_mul_count(l, G)[0] == phiG)

# Short 2D GLV basis
r0, r1, t0, t1 = n, lam, 0, 1
sq = int(n ** 0.5)
while r1 >= sq:
    q = r0 // r1; r0, r1 = r1, r0 - q * r1; t0, t1 = t1, t0 - q * t1
v1, v2 = (r1, -t1), (r0, -t0)
det = v1[0] * v2[1] - v1[1] * v2[0]

def div_round(num, den):
    if den < 0: num, den = -num, -den
    return (num + den // 2) // den if num >= 0 else -((-num + den // 2) // den)

rng = random.Random(13603)
tot_std, tot_glv = 0, 0
B = (max(abs(v1[0]) + abs(v2[0]), abs(v1[1]) + abs(v2[1])) + 1) // 2 + 1
for _ in range(50):
    k = rng.randint(256, n - 1)
    c1, c2 = div_round(k * v2[1], det), div_round(-k * v1[1], det)
    k1 = k - c1 * v1[0] - c2 * v2[0]
    k2 = -c1 * v1[1] - c2 * v2[1]
    assert abs(k1) <= B and abs(k2) <= B and k1*k1 + k2*k2 <= 2 * B * B
    R_std, d_std = ec_mul_count(k, G)
    R_glv, d_glv = shamir_mul_count(k1, G, k2, phiG)
    assert R_std == R_glv
    tot_std += d_std; tot_glv += d_glv

ratio = tot_std / tot_glv
assert ratio > 1.5
print(f"PASS: GLV + Shamir simultaneous scalar mul matched 50/50 instances on y^2 = x^3 + 7 mod {p} with {ratio:.2f}x doubling reduction ({tot_std} -> {tot_glv}).")
