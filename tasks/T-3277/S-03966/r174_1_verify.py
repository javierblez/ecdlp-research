import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def mul(k, P):
    R = None; Q = P
    while k > 0:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q); k >>= 1
    return R

# Bounded interval [a, b] of width W = 4096 (12-bit) on real 256-bit secp256k1!
W = 4096
jumps = [1 << i for i in range(6)]  # 1, 2, 4, 8, 16, 32 (mean ~ 10.5)
jump_pts = [mul(s, G) for s in jumps]

def kangaroo_solve(Q, a, b):
    # Tame kangaroo starts at b*G and runs ~4*sqrt(W) steps storing DP/all points
    T = mul(b, G); dT = 0
    traps = {}
    for _ in range(400):
        traps[T[0]] = (T, dT)
        idx = T[0] % len(jumps)
        T = add(T, jump_pts[idx])
        dT += jumps[idx]
    # Wild kangaroo starts at Q
    Wp = Q; dW = 0
    for _ in range(800):
        if Wp[0] in traps and traps[Wp[0]][0] == Wp:
            return b + traps[Wp[0]][1] - dW
        idx = Wp[0] % len(jumps)
        Wp = add(Wp, jump_pts[idx])
        dW += jumps[idx]
    return None

rng = random.Random(17401)
solved = 0
a = 0x123456789ABCDEF0
b = a + W
for _ in range(20):
    k_sec = rng.randrange(a, b)
    Q = mul(k_sec, G)
    k_rec = kangaroo_solve(Q, a, b)
    assert k_rec == k_sec
    solved += 1

print(f"PASS: Real 256-bit secp256k1 Tame/Wild Pollard's Kangaroo recovered {solved}/20 bounded-interval keys.")
