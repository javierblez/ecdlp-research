import json, hashlib
from collections import defaultdict

def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0: return n == p
    d = n-1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def ec_add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1 + a) * pow(2*y1, -1, p) % p
    else:
        lam = (y2-y1) * pow(x2-x1, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1-x3) - y1) % p)

def ec_mul(k, P, p, a):
    R = None
    while k:
        if k & 1: R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a); k >>= 1
    return R

out = {}
# ---------- 1. exhaustive ZMod 7 zero-TVD ZK (translation bijection, 49 pairs) ----------
r = 7
c1, c2 = 3, 5
ok = True
for rb in range(r):
    for sb in range(r):
        A = (rb + c1) % r; B = (sb + c2) % r
        # simulator coins map back
        if (A - c1) % r != rb or (B - c2) % r != sb: ok = False
out['zmod7_zk_pairs'] = r*r
out['zmod7_zk_zero_tvd'] = bool(ok)

# ---------- 2. exhaustive ZMod 11 error-polynomial soundness ----------
p11 = 11
max_roots = 0; sound_ok = True; n_poly = 0
for c0 in range(p11):
    for c1 in range(p11):
        for c2 in range(p11):
            # polynomial c2 x^2 + c1 x + c0, degree <= 2
            if c2 == 0 and c1 == 0 and c0 == 0: continue
            n_poly += 1
            roots = sum(1 for x in range(p11) if (c2*x*x + c1*x + c0) % p11 == 0)
            if roots > max_roots: max_roots = roots
            if roots > 2: sound_ok = False
out['zmod11_polynomials'] = n_poly
out['zmod11_max_roots'] = max_roots
out['zmod11_soundness_ok'] = bool(sound_ok)

# ---------- 3. certified 17-bit curve E/F_262147 (r = 65537) ----------
p = 262147; a = 1; r17 = 65537
assert is_prime(p) and is_prime(r17)
assert p % 4 == 3
# find a point of order r17 on y^2 = x^3 + x
G = None
for xx in range(1, 200):
    rhs = (xx*xx*xx + xx) % p
    if pow(rhs, (p-1)//2, p) == 1:
        yy = pow(rhs, (p+1)//4, p)
        if yy*yy % p == rhs:
            G = (xx, yy); break
assert G is not None
G = ec_mul(4, G, p, a)
assert G is not None
assert ec_mul(r17, G, p, a) is None
out['curve17'] = {'p': p, 'a': a, 'r': r17, 'Gx': G[0], 'Gy': G[1],
                  'p_prime': True, 'r_prime': True, 'rG_is_O': True, 'cofactor': 4}

# ---------- 4. 4-gate cubic circuit x^3 + x + 5 = y over ZMod r17 ----------
circ_ok = True
for x in range(0, r17, 997):
    t1 = (x*x) % r17
    t2 = (t1*x) % r17
    t3 = (t2 + x) % r17
    y = (t3 + 5) % r17
    if y != (pow(x, 3, r17) + x + 5) % r17: circ_ok = False
out['circuit_x3_x_5_ok'] = bool(circ_ok)

# ---------- 5. Groth16 exponent identity (3-pairing completeness) over ZMod 7 ----------
# QAP: SU*SV - SW = h*t; check A*B = alpha*beta + IC*gamma + C*delta with IC = (beta*SU+alpha*SV+SW)/gamma
g_ok = True; trials = 0
for seed in range(20):
    def H(*args): return int.from_bytes(hashlib.sha256(repr((seed,)+args).encode()).digest(), 'big') % r
    alpha, beta, gamma, delta = H('a'), H('b'), H('g') or 1, H('d') or 1
    rb, sb = H('rb'), H('sb')
    SU, SV = H('SU'), H('SV')
    SW = (SU*SV - H('h')*H('t')) % r
    ht = (SU*SV - SW) % r
    A = (alpha + SU + rb) % r
    B = (beta + SV + sb) % r
    C = ((ht + (alpha + SU)*sb + rb*(beta + SV) + rb*sb) * pow(delta, -1, r)) % r
    IC = ((beta*SU + alpha*SV + SW) * pow(gamma, -1, r)) % r
    lhs = (A*B) % r
    rhs = (alpha*beta + IC*gamma + C*delta) % r
    trials += 1
    if lhs != rhs: g_ok = False
out['groth16_exponent_checks'] = trials
out['groth16_completeness_ok'] = bool(g_ok)

out['summary'] = {
 'zmod7_zk_zero_tvd': out['zmod7_zk_zero_tvd'],
 'zmod11_soundness_ok': out['zmod11_soundness_ok'],
 'circuit_ok': out['circuit_x3_x_5_ok'],
 'groth16_completeness_ok': out['groth16_completeness_ok'],
}
print(json.dumps(out, sort_keys=True))
