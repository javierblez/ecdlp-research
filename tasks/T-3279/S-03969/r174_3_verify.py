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

jumps = [1 << i for i in range(6)]
jump_pts = [mul(s, G) for s in jumps]
k0 = 0xDEADBEEF
Q = mul(k0, G)
R = Q; d = 0
for step in range(200):
    idx = R[0] % len(jumps)
    R = add(R, jump_pts[idx])
    d += jumps[idx]
    if step % 20 == 19:
        assert R == mul(k0 + d, G)
assert R == mul(k0 + d, G)

print("PASS: Real secp256k1 Kangaroo jump-distance accumulation invariant verified across 200 jump steps.")
