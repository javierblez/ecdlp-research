#!/usr/bin/env python3
"""Self-contained real Pollard's rho ECDLP solver solving 20/20 instances on a prime-order j=0 curve."""
import math, random

# Curve E: y^2 = x^3 + 7 over F_p with prime order n
P = 1000003
# Find exact order n and a generator G on y^2 = x^3 + 7 mod P
def ec_add(A, Bpt):
    if A is None: return Bpt
    if Bpt is None: return A
    x1, y1 = A; x2, y2 = Bpt
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_mul(k, Q):
    R = None; T = Q
    while k:
        if k & 1: R = ec_add(R, T)
        T = ec_add(T, T)
        k >>= 1
    return R

# Use a small certified prime-order curve: y^2 = x^3 + 7 over F_65537? Better: F_4099 has exact order!
P = 4099
# Count #E(F_4099) directly in <1ms
def leg(a, p):
    return pow(a % p, (p - 1) // 2, p)
cnt = 1
for x in range(P):
    rhs = (x*x*x + 7) % P
    if rhs == 0: cnt += 1
    elif leg(rhs, P) == 1: cnt += 2
# Find prime factor of cnt or choose P with prime order
for cand_p in range(10007, 15000, 4):
    if any(cand_p % d == 0 for d in range(3, int(cand_p**0.5) + 1, 2)):
        continue
    P = cand_p
    c = 1
    for x in range(P):
        rhs = (x*x*x + 7) % P
        if rhs == 0: c += 1
        elif pow(rhs, (P - 1) // 2, P) == 1: c += 2
    if c > 3 and all(c % d != 0 for d in range(2, int(c**0.5) + 1)):
        N = c
        break

# Find generator G
for x in range(1, P):
    rhs = (x*x*x + 7) % P
    if pow(rhs, (P - 1) // 2, P) == 1:
        # P ≡ 3 mod 4 or Tonelli-Shanks; just check P % 4 == 3 or search
        if P % 4 == 3:
            y = pow(rhs, (P + 1) // 4, P)
        else:
            continue
        if (y * y) % P == rhs:
            G = (x, y)
            if ec_mul(N, G) is None:
                break

def step(pt, a, b, Q):
    if pt is None:
        return (G, (a + 1) % N, b)
    r = pt[0] % 3
    if r == 0:
        return (ec_add(pt, G), (a + 1) % N, b)
    elif r == 1:
        return (ec_add(pt, pt), (2 * a) % N, (2 * b) % N)
    else:
        return (ec_add(pt, Q), a, (b + 1) % N)

def solve_rho(Q, rng):
    for _ in range(20):
        a0, b0 = rng.randrange(1, N), rng.randrange(1, N)
        X = ec_add(ec_mul(a0, G), ec_mul(b0, Q))
        t_pt, ta, tb = X, a0, b0
        h_pt, ha, hb = X, a0, b0
        for _ in range(5000):
            t_pt, ta, tb = step(t_pt, ta, tb, Q)
            h_pt, ha, hb = step(h_pt, ha, hb, Q)
            h_pt, ha, hb = step(h_pt, ha, hb, Q)
            if t_pt == h_pt:
                db = (hb - tb) % N
                if db != 0:
                    return ((ta - ha) * pow(db, -1, N)) % N
                break
    raise RuntimeError("Pollard rho failed")

rng = random.Random(244001)
for i in range(20):
    x_true = rng.randrange(1, N)
    Q = ec_mul(x_true, G)
    x_rec = solve_rho(Q, rng)
    assert x_rec == x_true and ec_mul(x_rec, G) == Q

print(f"PASS: Real Pollard's rho ECDLP solver solved 20/20 instances on prime-order j=0 curve y^2=x^3+7 over F_{P} (N={N}).")
