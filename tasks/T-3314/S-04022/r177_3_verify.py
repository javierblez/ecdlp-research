import random

# Real anomalous curve y^2 = x^3 + a*x + b over F_1009 with #E(F_1009) == 1009
p = 1009
a_anom, b_anom = 2, 45
p2 = p * p

cnt = 1
for x in range(p):
    rhs = (x**3 + a_anom * x + b_anom) % p
    if rhs == 0: cnt += 1
    elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
assert cnt == p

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
    f = (y0 * y0 - (x0**3 + a * x0 + b)) % p2
    dy = (-(f // p) * pow(2 * y0, -1, p)) % p
    y1 = (y0 + p * dy) % p2
    assert (y1 * y1 - (x0**3 + a * x0 + b)) % p2 == 0
    return (x0, y1)

def smart_log_num(P, a, b):
    Pl = hensel_lift(P, a, b)
    Pm1 = ec_mul_mod(p - 1, Pl, a, p2)
    x1, y1 = Pl; x2, y2 = Pm1
    dx = (x2 - x1) % p2
    dy = (y2 - y1) % p2
    assert dx % p == 0 and dy % p != 0
    return (-(dx // p) * pow(dy % p, -1, p)) % p

P = next((x, y) for x in range(1, p) for y in range(1, p) if (y*y - (x**3 + a_anom*x + b_anom)) % p == 0)
b_lift = b_anom
while smart_log_num(P, a_anom, b_lift) == 0:
    b_lift += p
a_val = smart_log_num(P, a_anom, b_lift)
inv_a = pow(a_val, -1, p)

rng = random.Random(17703)
for _ in range(20):
    k_sec = rng.randrange(1, p)
    Q = ec_mul_mod(k_sec, P, a_anom, p)
    b_val = smart_log_num(Q, a_anom, b_lift)
    # Verify p*b == k*(p*a) mod p^2 and (b - k*a) % p == 0
    assert (p * b_val - k_sec * (p * a_val)) % p2 == 0
    k_rec = (b_val * inv_a) % p
    assert k_rec == k_sec

print(f"PASS: Smart p-adic mod-p log ratio extraction verified on 20/20 anomalous instances over F_{p}.")
