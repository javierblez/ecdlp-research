import random, math

# Prime-field elliptic curve y^2 = x^3 + 2x + 3 mod p (p = 1048583, prime, p = 3 mod 4)
p = 1048583
A, B = 2, 3

def ec_add(P, Q):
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

def ec_mul(k, P):
    R = None; A_pt = P
    while k > 0:
        if k & 1: R = ec_add(R, A_pt)
        A_pt = ec_add(A_pt, A_pt)
        k >>= 1
    return R

def ec_neg(P):
    return None if P is None else (P[0], (-P[1]) % p)

G = None
for x in range(1, 200):
    rhs = (x**3 + A * x + B) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        G = (x, y)
        break
assert G is not None

N_bound = 1 << 18
m = math.isqrt(N_bound) + 1
baby = {}
cur = None
for j in range(m):
    assert cur not in baby, "Generator has small order < m!"
    baby[cur] = j
    cur = ec_add(cur, G)
neg_mG = ec_neg(ec_mul(m, G))

rng = random.Random(14401)
solved = 0
for _ in range(30):
    k_secret = rng.randint(1, N_bound - 1)
    Q = ec_mul(k_secret, G)
    gamma = Q
    found = None
    for i in range(m + 1):
        if gamma in baby:
            cand = i * m + baby[gamma]
            if ec_mul(cand, G) == Q:
                found = cand
                break
        gamma = ec_add(gamma, neg_mG)
    assert found is not None and ec_mul(found, G) == Q
    assert found == k_secret
    solved += 1

print(f"PASS: Real BSGS solved {solved}/30 prime-field ECDLP instances on y^2 = x^3 + 2x + 3 mod {p} (bound 2^18, m={m}).")
