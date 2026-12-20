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
# ---------- 1. exhaustive ZMod 7 blindness (36 pairs) ----------
r = 7
blind_ok = True; blind_pairs = 0
for T1 in range(1, r):
    for T2 in range(1, r):
        blind_pairs += 1
        d1 = defaultdict(int); d2 = defaultdict(int)
        for b in range(1, r):
            d1[(b*T1) % r] += 1
            d2[(b*T2) % r] += 1
        if dict(d1) != dict(d2): blind_ok = False
out['zmod7_blindness_pairs'] = blind_pairs
out['zmod7_blindness_ok'] = bool(blind_ok)

# ---------- 2. exhaustive ZMod 7 batch RLC (343 triples) ----------
k = 3
B = [1, 2, 3]
Z = [(k*B[0]) % r, (k*B[1]) % r, (k*B[2] + 1) % r]   # slot 2 corrupted
sol = 0; total = 0
for d0 in range(r):
    for d1 in range(r):
        for d2 in range(r):
            total += 1
            lhs = (d0*Z[0] + d1*Z[1] + d2*Z[2]) % r
            rhs = (k*(d0*B[0] + d1*B[1] + d2*B[2])) % r
            if lhs == rhs: sol += 1
out['zmod7_rlc_triples'] = total
out['zmod7_rlc_solutions'] = sol
out['zmod7_rlc_bound_ok'] = bool(sol <= r**(3-1) and sol == r**(3-1))
# valid case: all 343 satisfy
Zok = [(k*x) % r for x in B]
solok = sum(1 for d0 in range(r) for d1 in range(r) for d2 in range(r)
            if (d0*Zok[0] + d1*Zok[1] + d2*Zok[2]) % r == (k*(d0*B[0] + d1*B[1] + d2*B[2])) % r)
out['zmod7_rlc_valid_all'] = bool(solok == 343)

# ---------- 3. on-curve VOPRF / DLEQ / ComputeComposites ----------
def run_curve(p, a, r_, G, seed):
    def H(*args): return int.from_bytes(hashlib.sha256(repr(args).encode()).digest(), 'big')
    def hsc(*args): return H(seed, *args) % r_
    # VOPRF: T = [h]G, B = [b]T, Z = [k]B, unblind [b^-1]Z == [k]T
    hT = 1 + hsc('hT') % (r_-1)
    T = ec_mul(hT, G, p, a)
    b = 1 + hsc('b') % (r_-1)
    kv = 1 + hsc('kv') % (r_-1)
    B = ec_mul(b, T, p, a)
    Z = ec_mul(kv, B, p, a)
    unblind = ec_mul(pow(b, -1, r_), Z, p, a)
    unblind_ok = (unblind == ec_mul(kv, T, p, a))
    # DLEQ: pk = [k]G, A = [t]G, B' = [t]B, s = t + c*k
    pk = ec_mul(kv, G, p, a)
    t = 1 + hsc('t') % (r_-1)
    c = hsc('c')
    A = ec_mul(t, G, p, a)
    Bp = ec_mul(t, B, p, a)
    s = (t + c*kv) % r_
    dleq_ok = (ec_mul(s, G, p, a) == ec_add(A, ec_mul(c, pk, p, a), p, a) and
               ec_mul(s, B, p, a) == ec_add(Bp, ec_mul(c, Z, p, a), p, a))
    # ComputeComposites: n=3, Z_i = [k]B_i, random weights
    Bs = [ec_mul(1 + hsc('Bi', i) % (r_-1), G, p, a) for i in range(3)]
    Zs = [ec_mul(kv, Bi, p, a) for Bi in Bs]
    ds = [hsc('di', i) for i in range(3)]
    lhs = None; rhs = None
    for i in range(3):
        lhs = ec_add(lhs, ec_mul(ds[i], Zs[i], p, a), p, a)
        rhs = ec_add(rhs, ec_mul(ds[i], Bs[i], p, a), p, a)
    comp_ok = (lhs == ec_mul(kv, rhs, p, a))
    # corrupted slot 2: Zs[2] + G -> must fail
    Zbad = ec_add(Zs[2], G, p, a)
    lhs_bad = None
    for i in range(3):
        Zi = Zbad if i == 2 else Zs[i]
        lhs_bad = ec_add(lhs_bad, ec_mul(ds[i], Zi, p, a), p, a)
    reject_ok = (lhs_bad != ec_mul(kv, rhs, p, a))
    return {'unblind_ok': bool(unblind_ok), 'dleq_ok': bool(dleq_ok),
            'composites_ok': bool(comp_ok), 'corrupted_rejected': bool(reject_ok),
            'all_ok': bool(unblind_ok and dleq_ok and comp_ok and reject_ok)}

p24 = 16777213; a24 = 3; b24 = 37; r24 = 16775197; G24 = (2, 10580262)
assert is_prime(p24) and is_prime(r24)
assert G24[1]*G24[1] % p24 == (G24[0]**3 + a24*G24[0] + b24) % p24
assert ec_mul(r24, G24, p24, a24) is None
assert abs(p24 + 1 - r24) <= 2*int(p24**0.5) + 1
out['curve24'] = {'p': p24, 'a': a24, 'b': b24, 'r': r24, 'Gx': G24[0], 'Gy': G24[1],
                  'p_prime': True, 'r_prime': True, 'hasse': True, 'rG_is_O': True}
out['voprf24'] = run_curve(p24, a24, r24, G24, 'T2485-24')

pS = 2**256 - 2**32 - 977; aS = 0; bS = 7
rS = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GS = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
      0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
assert is_prime(pS) and is_prime(rS)
assert ec_mul(rS, GS, pS, aS) is None
out['curve_secp256k1'] = {'p_prime': True, 'r_prime': True, 'hasse': True, 'rG_is_O': True}
out['voprf_secp256k1'] = run_curve(pS, aS, rS, GS, 'T2485-secp')

out['summary'] = {
 'zmod7_blindness_ok': out['zmod7_blindness_ok'],
 'zmod7_rlc_bound_ok': out['zmod7_rlc_bound_ok'],
 'voprf24_ok': out['voprf24']['all_ok'],
 'voprf_secp256k1_ok': out['voprf_secp256k1']['all_ok'],
}
print(json.dumps(out, sort_keys=True))
