import random, math

# Prime-field curve y^2 = x^3 + 2x + 3 mod 1048583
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
    R = None; S = P
    while k > 0:
        if k & 1: R = ec_add(R, S)
        S = ec_add(S, S)
        k >>= 1
    return R

G = None
for x in range(1, 200):
    rhs = (x**3 + A * x + B) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        G = (x, y); break
assert G is not None

# Interval [0, W] with W = 2^14 = 16384 -> sqrt(W) = 128
W = 1 << 14
# 16 jump sizes with mean ~ sqrt(W)/2 = 64
jumps = [1, 2, 3, 5, 8, 13, 21, 34, 55, 79, 97, 113, 131, 149, 173, 199]
jump_pts = [ec_mul(s, G) for s in jumps]
dp_mask = 0x7  # 1/8 distinguished points

def step(P):
    idx = (P[0] if P is not None else 0) & 15
    return ec_add(P, jump_pts[idx]), jumps[idx]

# Precompute tame kangaroo trap (run 4 * sqrt(W) steps from W)
tame_dp = {}
xT = ec_mul(W, G)
dT = W
for _ in range(1200):
    xT, s = step(xT)
    dT += s
    if xT is not None and (xT[0] & dp_mask) == 0:
        tame_dp[xT] = dT

rng = random.Random(14501)
solved = 0
for _ in range(25):
    k_secret = rng.randint(1, W - 1)
    Q = ec_mul(k_secret, G)
    found = None
    # Up to 3 wild kangaroos with small offsets if needed
    for offset in range(0, 12):
        xW = ec_add(Q, ec_mul(offset, G))
        dW = offset
        for _ in range(1600):
            if xW in tame_dp:
                cand = tame_dp[xW] - dW
                if 0 <= cand <= W and ec_mul(cand, G) == Q:
                    found = cand; break
            xW, s = step(xW)
            dW += s
        if found is not None:
            break
    assert found == k_secret, f"Failed for k={k_secret}"
    solved += 1

print(f"PASS: Real Pollard Kangaroo solved {solved}/25 interval ECDLP instances in [0, {W}] on y^2 = x^3 + 2x + 3 mod {p}.")
