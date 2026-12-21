import random

# Prime-order curve y^2 = x^3 + 2x + 3 mod 10007 (let's find exact prime order or use p=1009)
p = 1009
a_c, b_c = 1, 1
def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + a_c) * pow(2 * y1, -1, p)) % p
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

# Find a curve y^2 = x^3 + x + b mod 1009 with prime order n
n = None; G = None
for bc in range(1, 50):
    b_c = bc
    cnt = 1
    pt = None
    for x in range(p):
        rhs = (x**3 + a_c * x + b_c) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
            if pt is None:
                # Tonelli-Shanks / search for y
                for y in range(1, p):
                    if (y * y) % p == rhs:
                        pt = (x, y); break
    if all(cnt % d != 0 for d in range(2, int(cnt**0.5) + 1)):
        n = cnt; G = pt; break

assert n is not None and mul(n, G) is None

# Negation-quotient Pollard-rho solver with 16-branch r-adding walk & canonical min(y, p-y)
rng = random.Random(16901)
solved = 0
for trial in range(30):
    k_secret = rng.randrange(1, n)
    Q = mul(k_secret, G)
    # Build 16 step offsets
    steps = []
    for i in range(16):
        ai = rng.randrange(1, n); bi = rng.randrange(1, n)
        steps.append((add(mul(ai, G), mul(bi, Q)), ai, bi))
    # Random walk with negation canonicalization + collision table
    seen = {}
    a0, b0 = rng.randrange(1, n), rng.randrange(1, n)
    R = add(mul(a0, G), mul(b0, Q))
    a_cur, b_cur = a0, b0
    for step_idx in range(500):
        if R is None:
            a_cur, b_cur = rng.randrange(1, n), rng.randrange(1, n)
            R = add(mul(a_cur, G), mul(b_cur, Q))
            continue
        # Canonicalize by negation map: pick y <= p - y
        if R[1] > p - R[1]:
            R = (R[0], p - R[1])
            a_cur = (-a_cur) % n
            b_cur = (-b_cur) % n
        if R in seen:
            a1, b1 = seen[R]
            if (b_cur - b1) % n != 0:
                k_rec = ((a1 - a_cur) * pow((b_cur - b1) % n, -1, n)) % n
                if k_rec == k_secret:
                    solved += 1; break
        seen[R] = (a_cur, b_cur)
        idx = (R[0] + step_idx % 3) & 15
        M, da, db = steps[idx]
        R_next = add(R, M)
        if R_next == (R[0], (p - R[1]) % p):  # avoid fruitless 2-cycle
            idx = (idx + 1) & 15
            M, da, db = steps[idx]
            R_next = add(R, M)
        R = R_next
        a_cur = (a_cur + da) % n
        b_cur = (b_cur + db) % n

assert solved == 30
print(f"PASS: Negation-quotient Pollard-rho solved {solved}/30 ECDLP instances on prime-order E(F_{p}) (n={n}).")
