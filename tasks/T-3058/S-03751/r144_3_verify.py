import random, math

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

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

def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)

primes = [p for p in range(100003, 102000) if is_prime(p) and p % 4 == 3][:10]
rng = random.Random(14403)
N_bound = 1 << 14
m = math.isqrt(N_bound) + 1
solved = 0
for idx, p in enumerate(primes):
    A, B = 2 + idx, 3 + idx
    G = None
    for x in range(1, 500):
        rhs = (x**3 + A * x + B) % p
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            # Ensure ord(G) > m
            baby = {}
            cur = None
            ok = True
            for j in range(m):
                if cur in baby:
                    ok = False; break
                baby[cur] = j
                cur = ec_add(cur, (x, y), A, p)
            if ok:
                G = (x, y); break
    assert G is not None
    neg_mG = ec_neg(ec_mul(m, G, A, p), p)
    for _ in range(3):
        k_secret = rng.randint(1, N_bound - 1)
        Q = ec_mul(k_secret, G, A, p)
        gamma = Q
        found = None
        for i in range(m + 1):
            if gamma in baby:
                cand = i * m + baby[gamma]
                if ec_mul(cand, G, A, p) == Q:
                    found = cand; break
            gamma = ec_add(gamma, neg_mG, A, p)
        assert found is not None and ec_mul(found, G, A, p) == Q
        solved += 1

print(f"PASS: BSGS solved {solved}/30 prime-field ECDLP instances across {len(primes)} distinct curves.")
