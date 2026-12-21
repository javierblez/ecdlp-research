import random

# Supersingular j=0 curve y^2 = x^3 + 1 over F_p (p = 1019 = 2 mod 3), #E(F_p) = 1020 = 12 * 85, r = 17
p, r = 1019, 17
assert (p + 1) % r == 0 and (p * p - 1) % r == 0

# F_{p^2} = F_p[w]/(w^2 + w + 1)
def f2_add(a, b): return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)
def f2_sub(a, b): return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)
def f2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0] - a[1]*b[1]) % p)
def f2_inv(a):
    # Norm of a0 + a1*w is a0^2 - a0*a1 + a1^2, conj is (a0 - a1) - a1*w
    nrm = (a[0]*a[0] - a[0]*a[1] + a[1]*a[1]) % p
    inv_n = pow(nrm, -1, p)
    return (((a[0] - a[1]) * inv_n) % p, (-a[1] * inv_n) % p)
def f2_pow(a, e):
    R = (1, 0); S = a
    while e > 0:
        if e & 1: R = f2_mul(R, S)
        S = f2_mul(S, S); e >>= 1
    return R

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def ec_mul(k, P):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q)
        Q = ec_add(Q, Q); k >>= 1
    return R

def line_eval(T, U, Q_f2):
    xQ, yQ = Q_f2
    x1, y1 = T; x2, y2 = U
    if T == U:
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    # yQ - y1 - lam * (xQ - x1)
    dx = f2_sub(xQ, (x1, 0))
    dy = f2_sub(yQ, (y1, 0))
    return f2_sub(dy, f2_mul((lam, 0), dx))

def tate_pairing(P, Q_f2):
    # Miller loop for order r = 17 = 0b10001 with vertical line denominators
    f = (1, 0); T = P
    bits = bin(r)[3:]
    for bit in bits:
        l = line_eval(T, T, Q_f2)
        T = ec_add(T, T)
        v = f2_sub(Q_f2[0], (T[0], 0)) if T is not None else (1, 0)
        f = f2_mul(f2_mul(f, f), f2_mul(l, f2_inv(v)))
        if bit == '1':
            if T == P or (T is not None and T[0] == P[0] and (T[1] + P[1]) % p == 0):
                # Final step T + P = O -> vertical line xQ - xP
                l2 = f2_sub(Q_f2[0], (P[0], 0))
                T = ec_add(T, P)
                f = f2_mul(f, l2)
            else:
                l2 = line_eval(T, P, Q_f2)
                T = ec_add(T, P)
                v2 = f2_sub(Q_f2[0], (T[0], 0)) if T is not None else (1, 0)
                f = f2_mul(f, f2_mul(l2, f2_inv(v2)))
    return f2_pow(f, (p * p - 1) // r)

# Find order-17 generator P on E(F_1019)
P = None
for x in range(1, p):
    rhs = (x**3 + 1) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        cand = ec_mul((p + 1) // r, (x, y))
        if cand is not None:
            P = cand; break
assert P is not None and ec_mul(r, P) is None

# Distortion map Q = psi(P) = (w * xP, yP) in E(F_{p^2})
S = ((0, P[0]), (P[1], 0))
ePS = tate_pairing(P, S)
assert ePS != (1, 0) and f2_pow(ePS, r) == (1, 0)

rng = random.Random(15901)
for _ in range(25):
    a, b = rng.randrange(1, r), rng.randrange(1, r)
    aP = ec_mul(a, P)
    # b*S = psi(b*P)
    bP = ec_mul(b, P)
    bS = ((0, bP[0]), (bP[1], 0))
    assert tate_pairing(aP, bS) == f2_pow(ePS, (a * b) % r)

print("PASS: Real Miller-loop Tate pairing bilinearity e(a*P, b*S) = e(P, S)^(a*b) verified on 25/25 pairs over E(F_{1019^2}).")
