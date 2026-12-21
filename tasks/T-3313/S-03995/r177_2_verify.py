import random

# Find a real anomalous curve y^2 = x^3 + a*x + b over F_p with #E(F_p) == p (trace t = 1)
p = 1009
a_anom, b_anom = None, None
for a_c in range(1, 50):
    for b_c in range(1, 50):
        if (4 * a_c**3 + 27 * b_c**2) % p == 0: continue
        cnt = 1
        for x in range(p):
            rhs = (x**3 + a_c * x + b_c) % p
            if rhs == 0: cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
        if cnt == p:
            a_anom, b_anom = a_c, b_c; break
    if a_anom is not None: break

assert a_anom is not None
p2 = p * p

# Projective addition mod p^2 for Smart's p-adic lift
def ec_add_mod(P, Q, a, mod):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % mod == 0: return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, mod)) % mod
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % mod, -1, mod)) % mod
    x3 = (lam * lam - x1 - x2) % mod
    return (x3, (lam * (x1 - x3) - y1) % mod)

def ec_mul_mod(k, P, a, mod):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add_mod(R, Q, a, mod)
        Q = ec_add_mod(Q, Q, a, mod); k >>= 1
    return R

def hensel_lift(P, a, b):
    x0, y0 = P
    # Lift y^2 = x^3 + a*x + b from mod p to mod p^2 keeping x = x0
    f = (y0 * y0 - (x0**3 + a * x0 + b)) % p2
    dy = (-(f // p) * pow(2 * y0, -1, p)) % p
    y1 = (y0 + p * dy) % p2
    assert (y1 * y1 - (x0**3 + a * x0 + b)) % p2 == 0
    return (x0, y1)

def smart_log(P, a, b):
    # Compute [p]P_lift in projective coords mod p^2; its x/y = -p*t mod p^2
    # Use projective arithmetic to avoid dividing by p at the final step!
    Pl = hensel_lift(P, a, b)
    # Compute [p-1]Pl (affine mod p^2 works since [m]P != O mod p for 1 <= m <= p-1)
    Pm1 = ec_mul_mod(p - 1, Pl, a, p2)
    # Now Pl + Pm1 = [p]Pl lies in E_1(Q_p); slope lam = (y2 - y1)/(x2 - x1) has x2 == x1 (mod p), y2 == -y1 (mod p)!
    # Formal group parameter: t([p]Pl) = -(x2 - x1) / (y2 - y1) mod p^2 (note x2 - x1 is divisible by p!)
    x1, y1 = Pl; x2, y2 = Pm1
    dx = (x2 - x1) % p2
    dy = (y2 - y1) % p2
    assert dx % p == 0 and dy % p != 0
    return (-(dx // p) * pow(dy % p, -1, p)) % p

# Pick generator P on E(F_p)
P = next((x, y) for x in range(1, p) for y in range(1, p) if (y*y - (x**3 + a_anom*x + b_anom)) % p == 0)
# Find a lift b_lift = b_anom + k_b * p where smart_log(P) != 0 (non-canonical lift)
b_lift = b_anom
while smart_log(P, a_anom, b_lift) == 0:
    b_lift += p
logP = smart_log(P, a_anom, b_lift)
inv_logP = pow(logP, -1, p)

rng = random.Random(17702)
for _ in range(20):
    k_sec = rng.randrange(1, p)
    Q = ec_mul_mod(k_sec, P, a_anom, p)
    k_rec = (smart_log(Q, a_anom, b_lift) * inv_logP) % p
    assert k_rec == k_sec

print(f"PASS: Full Smart p-adic attack on real anomalous curve y^2=x^3+{a_anom}x+{b_anom} mod {p} (#E={p}) recovered 20/20 keys.")
