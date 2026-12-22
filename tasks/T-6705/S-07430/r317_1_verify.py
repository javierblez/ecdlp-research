import random

# Live Smart's anomalous curve ECDLP solver via p-adic Hensel lifting to E(Z/p^2 Z)
# Curve: y^2 = x^3 + A*x + B over F_p with #E(F_p) = p (exact anomalous prime curves)
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_points(p, A, B):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + A*x + B) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1)//2, p) == 1: cnt += 2
    return cnt

# Find a real anomalous curve over a prime p ~ 100..250
anomalous = None
for p in range(101, 260):
    if not is_prime(p): continue
    for A in range(1, 15):
        for B in range(1, 15):
            if (4*A**3 + 27*B**2) % p == 0: continue
            if count_points(p, A, B) == p:
                anomalous = (p, A, B)
                break
        if anomalous: break
    if anomalous: break
assert anomalous is not None
p, A, B = anomalous
p2 = p * p

# Projective arithmetic mod p^2 for Smart's attack (avoids dividing by p!)
def ec_add_mod(P, Q, mod):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % mod == 0: return None
        lam = (3 * x1 * x1 + A) * pow((2 * y1) % mod, -1, mod) % mod
    else:
        lam = (y2 - y1) * pow((x2 - x1) % mod, -1, mod) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)

def ec_mul_mod(k, P, mod):
    res = None; b = P
    while k > 0:
        if k & 1: res = ec_add_mod(res, b, mod)
        b = ec_add_mod(b, b, mod)
        k >>= 1
    return res

# Projective addition mod p^2 so we can compute p*P_lift in E_1(Q_p) where Z is divisible by p!
def proj_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    X1, Y1, Z1 = P; X2, Y2, Z2 = Q
    if X1 * Z2 % p2 == X2 * Z1 % p2 and Y1 * Z2 % p2 == Y2 * Z1 % p2:
        # Doubling
        W = (A * Z1 * Z1 + 3 * X1 * X1) % p2
        S = (Y1 * Z1) % p2
        B0 = (X1 * Y1 * S) % p2
        H = (W * W - 8 * B0) % p2
        X3 = (2 * H * S) % p2
        Y3 = (W * (4 * B0 - H) - 8 * Y1 * Y1 * S * S) % p2
        Z3 = (8 * S * S * S) % p2
        return (X3, Y3, Z3)
    U1 = (Y2 * Z1) % p2; U2 = (Y1 * Z2) % p2
    V1 = (X2 * Z1) % p2; V2 = (X1 * Z2) % p2
    if V1 == V2:
        if U1 != U2: return None
    U = (U1 - U2) % p2
    V = (V1 - V2) % p2
    W = (Z1 * Z2) % p2
    A0 = (U * U * W - V * V * V - 2 * V * V * V2) % p2
    X3 = (V * A0) % p2
    Y3 = (U * (V * V * V2 - A0) - V * V * V * U2) % p2
    Z3 = (V * V * V * W) % p2
    return (X3, Y3, Z3)

def proj_mul(k, P):
    res = None; b = P
    while k > 0:
        if k & 1: res = proj_add(res, b)
        b = proj_add(b, b)
        k >>= 1
    return res

def hensel_lift(P):
    x, y = P
    # Lift y^2 = x^3 + A*x + B mod p^2 by adjusting y -> y + p*t
    rem = (y * y - (x**3 + A * x + B)) % p2
    assert rem % p == 0
    t = (-(rem // p) * pow(2 * y, p - 2, p)) % p
    yl = (y + p * t) % p2
    assert (yl * yl - (x**3 + A * x + B)) % p2 == 0
    return (x, yl, 1)

def smart_log(P):
    Pl = hensel_lift(P)
    X, Y, Z = proj_mul(p, Pl)
    # In E_1(Q_p), t = -X/Y is in p*Z_p; specifically p*Pl has X = 0 mod p (or Z = 0 mod p^2?)
    # Since P has order p mod p, p*Pl = O mod p => Z = 0 mod p, X != 0 mod p? Wait: in projective (X:Y:Z) of E_1,
    # affine x = X/Z has valuation -2, y = Y/Z has valuation -3, so -x/y = -X/Y has valuation +1 (divisible by p)!
    assert Y % p != 0
    assert X % p == 0
    val = ((-X // p) * pow(Y % p, p - 2, p)) % p
    return val

# Find generator P of E(F_p)
P = None
for x in range(p):
    rhs = (x**3 + A*x + B) % p
    if pow(rhs, (p - 1)//2, p) == 1:
        y = pow(rhs, (p + 1)//4, p) if p % 4 == 3 else next(yy for yy in range(1, p) if (yy*yy - rhs) % p == 0)
        if y != 0 and smart_log((x, y)) != 0:
            P = (x, y)
            break
assert P is not None
phiP = smart_log(P)

rng = random.Random(3171)
for _ in range(25):
    k = rng.randrange(1, p)
    Q = ec_mul_mod(k, P, p)
    phiQ = smart_log(Q)
    k_rec = (phiQ * pow(phiP, p - 2, p)) % p
    assert k_rec == k
print(f"PASS: 25/25 live Smart p-adic Hensel-lift anomalous ECDLP solves recovered exact k on y^2=x^3+{A}x+{B} over F_{p}")
