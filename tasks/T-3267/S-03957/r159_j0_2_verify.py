import random

p, r = 1019, 17
def f2_sub(a, b): return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)
def f2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0] - a[1]*b[1]) % p)
def f2_inv(a):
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
    xQ, yQ = Q_f2; x1, y1 = T; x2, y2 = U
    lam = (3*x1*x1*pow(2*y1, -1, p)) % p if T == U else ((y2-y1)*pow(x2-x1, -1, p)) % p
    return f2_sub(f2_sub(yQ, (y1, 0)), f2_mul((lam, 0), f2_sub(xQ, (x1, 0))))

def tate_pairing(P, Q_f2):
    f = (1, 0); T = P
    for bit in bin(r)[3:]:
        l = line_eval(T, T, Q_f2); T = ec_add(T, T)
        v = f2_sub(Q_f2[0], (T[0], 0)) if T is not None else (1, 0)
        f = f2_mul(f2_mul(f, f), f2_mul(l, f2_inv(v)))
        if bit == '1':
            if T is not None and T[0] == P[0] and (T[1] + P[1]) % p == 0:
                f = f2_mul(f, f2_sub(Q_f2[0], (P[0], 0))); T = None
            else:
                l2 = line_eval(T, P, Q_f2); T = ec_add(T, P)
                v2 = f2_sub(Q_f2[0], (T[0], 0)) if T is not None else (1, 0)
                f = f2_mul(f, f2_mul(l2, f2_inv(v2)))
    return f2_pow(f, (p * p - 1) // r)

P = next(ec_mul((p + 1) // r, (x, pow((x**3 + 1) % p, (p + 1) // 4, p)))
         for x in range(1, p)
         if (pow((x**3 + 1) % p, (p + 1) // 4, p)**2 - (x**3 + 1)) % p == 0
         and ec_mul((p + 1) // r, (x, pow((x**3 + 1) % p, (p + 1) // 4, p))) is not None)
R_pt = ((0, P[0]), (P[1], 0))
base = tate_pairing(P, R_pt)
dlog_table = {f2_pow(base, k): k for k in range(r)}

rng = random.Random(15902)
for _ in range(25):
    k_sec = rng.randrange(1, r)
    Q = ec_mul(k_sec, P)
    k_rec = dlog_table[tate_pairing(Q, R_pt)]
    assert k_rec == k_sec

print("PASS: Real Miller-loop Tate pairing MOV ECDLP attack recovered 25/25 secret keys over E(F_{1019^2}).")
