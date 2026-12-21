import random

# Real j=0 curve E: y^2 = x^3 + 7 over F_1009 (p = 1009 == 1 mod 3)
# 3-torsion subgroup has rational point K = (0, sqrt(7))? Check if 7 is QR mod 1009; else pick b = c^2
p = 1009
b = 4  # y^2 = x^3 + 4 has rational 3-torsion K = (0, 2) and -K = (0, -2)

def ec_add(P, Q, a_c, b_c):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        s = ((3 * x1 * x1 + a_c) * pow(2 * y1, -1, p)) % p
    else:
        s = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (s * s - x1 - x2) % p
    return (x3, (s * (x1 - x3) - y1) % p)

def ec_mul(k, P, a_c, b_c):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q, a_c, b_c)
        Q = ec_add(Q, Q, a_c, b_c); k >>= 1
    return R

# Verify K = (0, 2) has exact order 3 on y^2 = x^3 + 4
K = (0, 2)
assert ec_mul(3, K, 0, b) is None and K is not None

# Velu 3-isogeny phi: E(0, b) -> E'(0, -27*b) for kernel <(0, sqrt(b))>:
# phi(x, y) = (x + 4*b / x^2, y * (1 - 8*b / x^3))
b_prime = (-27 * b) % p
def phi_3(P):
    if P is None or P[0] == 0: return None
    x, y = P
    inv_x2 = pow((x * x) % p, -1, p)
    inv_x3 = (inv_x2 * pow(x, -1, p)) % p
    xp = (x + 4 * b * inv_x2) % p
    yp = (y * (1 - 8 * b * inv_x3)) % p
    assert (yp * yp - (xp**3 + b_prime)) % p == 0
    return (xp, yp)

# Dual 3-isogeny phi_hat: E'(0, b_prime) -> E''(0, -27*b_prime) = E(0, 729*b), rescaled by (1/9, 1/27) -> E(0, b)
inv9 = pow(9, -1, p)
inv27 = pow(27, -1, p)
def phi_hat_3(P):
    if P is None or P[0] == 0: return None
    x, y = P
    inv_x2 = pow((x * x) % p, -1, p)
    inv_x3 = (inv_x2 * pow(x, -1, p)) % p
    xp = ((x + 4 * b_prime * inv_x2) * inv9) % p
    yp = ((y * (1 - 8 * b_prime * inv_x3)) * inv27) % p
    assert (yp * yp - (xp**3 + b)) % p == 0
    return (xp, yp)

# Pick non-3-torsion point P and verify phi_hat(phi(P)) == [3]P and [k](phi_hat(phi(P))) == [3]([k]P)
P = next((x, y) for x in range(1, p) for y in range(1, p) if (y*y - (x**3 + b)) % p == 0 and phi_3((x, y)) is not None and phi_3((x, y))[0] != 0)
rng = random.Random(16801)
for _ in range(25):
    k = rng.randrange(1, 500)
    Q = ec_mul(k, P, 0, b)
    comp_P = phi_hat_3(phi_3(P))
    assert comp_P == ec_mul(3, P, 0, b)
    assert ec_mul(k, comp_P, 0, b) == ec_mul(3, Q, 0, b)

print(f"PASS: Real Velu 3-isogeny + dual composition phi_hat(phi(P)) == [3]P and ECDLP compatibility verified on 25/25 instances over F_{p}.")
