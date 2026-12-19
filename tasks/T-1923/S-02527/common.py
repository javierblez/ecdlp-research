import json, os
M = (1 << 64) - 1
HERE = os.path.dirname(os.path.abspath(__file__))
def splitmix64(x):
    x = (x + 0x9E3779B97F4A7C15) & M
    z = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & M
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M
    return z ^ (z >> 31)
def ec_add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q: l = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:      l = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)
def ec_mul(k, P, p, a):
    R = None
    while k:
        if k & 1: R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a); k >>= 1
    return R
def target(curve_idx, k, r):
    """published target rule, same shape as the T-1927 grid with this task's own tag"""
    return 1 + splitmix64(1923 * 1000003 + curve_idx * 7919 + k * 131071) % (r - 1)
def curves(n=10):
    return json.load(open(os.path.join(HERE, 'a6_curves40.json')))[:n]
