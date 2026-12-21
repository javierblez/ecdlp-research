import random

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

primes = [p for p in range(100003, 101000) if is_prime(p) and p % 4 == 3][:5]
W = 1 << 12  # 4096
jumps = [1, 2, 3, 5, 7, 11, 13, 17, 23, 29, 37, 43, 53, 61, 71, 83]
dp_mask = 0x3
rng = random.Random(14503)
solved = 0
for idx, p in enumerate(primes):
    A, B = 2 + idx, 5 + idx
    G = None
    for x in range(1, 300):
        rhs = (x**3 + A * x + B) % p
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            G = (x, y); break
    assert G is not None
    jump_pts = [ec_mul(s, G, A, p) for s in jumps]
    def step(P):
        i = (P[0] if P is not None else 0) & 15
        return ec_add(P, jump_pts[i], A, p), jumps[i]
    tame_dp = {}
    xT, dT = ec_mul(W, G, A, p), W
    for _ in range(600):
        xT, s = step(xT); dT += s
        if xT is not None and (xT[0] & dp_mask) == 0:
            tame_dp[xT] = dT
    for _ in range(5):
        k_secret = rng.randint(1, W - 1)
        Q = ec_mul(k_secret, G, A, p)
        found = None
        for offset in range(12):
            xW, dW = ec_add(Q, ec_mul(offset, G, A, p), A, p), offset
            for _ in range(800):
                if xW in tame_dp:
                    cand = tame_dp[xW] - dW
                    if 0 <= cand <= W and ec_mul(cand, G, A, p) == Q:
                        found = cand; break
                xW, s = step(xW); dW += s
            if found is not None: break
        assert found is not None and ec_mul(found, G, A, p) == Q
        solved += 1

print(f"PASS: Pollard Kangaroo solved {solved}/25 interval ECDLP instances across {len(primes)} distinct prime-field curves.")
