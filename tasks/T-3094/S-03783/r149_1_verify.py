import random, math

# Target curve E: y^2 = x^3 + 2x + 3 mod p = 2003 (prime order or large order)
# Notice ec_add / ec_mul DO NOT USE b!
p, A, B_true = 2003, 2, 3

def ec_add_no_b(P, Q):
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

def ec_mul_no_b(k, P):
    R = None; S = P
    while k > 0:
        if k & 1: R = ec_add_no_b(R, S)
        S = ec_add_no_b(S, S)
        k >>= 1
    return R

def count_pts(b):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + A * x + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

# Harvest pairwise coprime small prime factors q_i from invalid curves b' != B_true until prod(q_i) > 2003
target_primes = [3, 5, 7, 11, 13]
oracle_pts = []
for q in target_primes:
    found = None
    for b_inv in range(1, 200):
        if b_inv == B_true: continue
        N_inv = count_pts(b_inv)
        if N_inv % q == 0:
            for x in range(1, p):
                rhs = (x**3 + A * x + b_inv) % p
                y = pow(rhs, (p + 1) // 4, p)
                if (y * y) % p == rhs:
                    T = ec_mul_no_b(N_inv // q, (x, y))
                    if T is not None and ec_mul_no_b(q, T) is None:
                        found = (q, b_inv, T)
                        break
        if found: break
    assert found is not None
    oracle_pts.append(found)

# CRT helper
def crt(rems, mods):
    M = 1
    for m in mods: M *= m
    total = 0
    for r, m in zip(rems, mods):
        Mi = M // m
        total = (total + r * Mi * pow(Mi, -1, m)) % M
    return total

rng = random.Random(14901)
recovered = 0
for _ in range(20):
    k_secret = rng.randint(1, 2000)
    rems, mods = [], []
    for q, b_inv, T in oracle_pts:
        # Victim computes k_secret * T WITHOUT checking T is on B_true!
        R = ec_mul_no_b(k_secret, T)
        rem = next(r for r in range(q) if ec_mul_no_b(r, T) == R)
        rems.append(rem); mods.append(q)
    k_rec = crt(rems, mods)
    assert k_rec == k_secret
    recovered += 1

print(f"PASS: Real Invalid-Curve Attack recovered {recovered}/20 FULL secret keys mod {p} via 5 invalid curves + CRT (prod=15015 > {p}).")
