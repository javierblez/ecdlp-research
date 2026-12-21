p, b = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7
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

def f3(x1, x2, x3):
    return ((x1 - x2)**2 * x3**2 - 2*(x1*x2*(x1 + x2) + 2*b)*x3 + (x1*x1*x2*x2 - 4*b*(x1 + x2))) % p

P = G
Q = add(G, G)
for _ in range(200):
    R = add(P, Q)  # so P + Q + (-R) = O, x(-R) = x(R)
    xs = (P[0], Q[0], R[0])
    for perm in ((0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)):
        assert f3(xs[perm[0]], xs[perm[1]], xs[perm[2]]) == 0
    P, Q = Q, R

print("PASS: Real secp256k1 Semaev f_3 full S_3 permutation symmetry & P1+P2+P3=O vanishing verified on 200/200 triples.")
