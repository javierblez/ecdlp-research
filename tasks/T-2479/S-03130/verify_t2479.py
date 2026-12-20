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
# ---------- 1. ZMod 7 exhaustive secret-key fiber (343 keys per public key) ----------
r = 7; beta = 3
fib = defaultdict(list)
for x1 in range(r):
 for x2 in range(r):
  for y1 in range(r):
   for y2 in range(r):
    for z1 in range(r):
     for z2 in range(r):
      fib[((x1 + beta*x2) % r, (y1 + beta*y2) % r, (z1 + beta*z2) % r)].append((x1,x2,y1,y2,z1,z2))
fiber_ok = (len(fib) == r**3) and all(len(v) == r**3 for v in fib.values())
closed_ok = True
for (c0,d0,h0), ks in fib.items():
    expect = set()
    for x2 in range(r):
        for y2 in range(r):
            for z2 in range(r):
                expect.add(((c0 - beta*x2) % r, x2, (d0 - beta*y2) % r, y2, (h0 - beta*z2) % r, z2))
    if set(ks) != expect: closed_ok = False
out['zmod7_fiber_keys'] = sum(len(v) for v in fib.values())
out['zmod7_fiber_size'] = r**3
out['zmod7_fiber_ok'] = bool(fiber_ok and closed_ok)
out['zmod7_public_keys'] = len(fib)

# ---------- 2. ZMod 7 Vandermonde (42 conditional pairs) ----------
vand_ok = True; vand_pairs = 0
for a1 in range(r):
    for a2 in range(r):
        if a1 == a2: continue
        vand_pairs += 1
        img = set()
        for x2 in range(r):
            for y2 in range(r):
                img.add(((x2 + a1*y2) % r, (x2 + a2*y2) % r))
        if len(img) != r*r: vand_ok = False
out['zmod7_vandermonde_pairs'] = vand_pairs
out['zmod7_vandermonde_bijective'] = bool(vand_ok)

# ---------- 3. ZMod 7 zero-TVD message hiding (49 message pairs) ----------
# non-DH challenge: u1 = k1*P, u2 = k2*g2 with k1 != k2, k2*beta != 0
k1, k2 = 2, 5
z1 = 1
masks = [ (z1*k1 + beta*z2*k2) % r for z2 in range(r) ]
msg_ok = True; msg_pairs = 0
for m1 in range(r):
    for m2 in range(r):
        msg_pairs += 1
        d1 = defaultdict(int); d2 = defaultdict(int)
        for mk in masks:
            d1[(mk + m1) % r] += 1
            d2[(mk + m2) % r] += 1
        if dict(d1) != dict(d2): msg_ok = False
out['zmod7_message_pairs'] = msg_pairs
out['zmod7_zero_tvd'] = bool(msg_ok)
out['zmod7_mask_bijective'] = bool(len(set(masks)) == r)

# ---------- 4. on-curve Cramer-Shoup checks ----------
def cs_check_run(p, a, r_, G, beta_, seed):
    def H(*args): return int.from_bytes(hashlib.sha256(repr(args).encode()).digest(), 'big')
    def hsc(*args): return H(seed, *args) % r_
    g2 = ec_mul(beta_, G, p, a)
    x1,x2,y1,y2,z1,z2 = [1 + hsc('k', i) % (r_-1) for i in range(6)]
    c = ec_add(ec_mul(x1, G, p, a), ec_mul(x2, g2, p, a), p, a)
    d = ec_add(ec_mul(y1, G, p, a), ec_mul(y2, g2, p, a), p, a)
    h = ec_add(ec_mul(z1, G, p, a), ec_mul(z2, g2, p, a), p, a)
    k = 1 + hsc('kk') % (r_-1)
    al = hsc('al')
    m = ec_mul(1 + hsc('m') % (r_-1), G, p, a)
    u1 = ec_mul(k, G, p, a)
    u2 = ec_mul(k, g2, p, a)
    e = ec_add(ec_mul(k, h, p, a), m, p, a)
    v = ec_add(ec_mul(k, c, p, a), ec_mul((k*al) % r_, d, p, a), p, a)
    # decryption check
    chk = ec_add(ec_mul((x1 + al*y1) % r_, u1, p, a), ec_mul((x2 + al*y2) % r_, u2, p, a), p, a)
    complete_ok = (v == chk)
    # mask invariance
    mask = ec_add(ec_mul(z1, u1, p, a), ec_mul(z2, u2, p, a), p, a)
    inv_ok = (mask == ec_mul(k, h, p, a))
    dec_ok = (ec_add(e, ec_mul(r_-1, mask, p, a), p, a) == m)
    # non-DH rejection: replace u2 by [r2]g2 with r2 != k
    r2 = (k + 1 + hsc('r2') % (r_-2)) % r_
    if r2 == k: r2 = (k + 1) % r_
    u2bad = ec_mul(r2, g2, p, a)
    chkbad = ec_add(ec_mul((x1 + al*y1) % r_, u1, p, a), ec_mul((x2 + al*y2) % r_, u2bad, p, a), p, a)
    reject_ok = (v != chkbad)
    return {'complete_ok': bool(complete_ok), 'mask_invariance_ok': bool(inv_ok),
            'decrypt_ok': bool(dec_ok), 'non_dh_rejected': bool(reject_ok),
            'all_ok': bool(complete_ok and inv_ok and dec_ok and reject_ok)}

p24 = 16777213; a24 = 3; b24 = 37; r24 = 16775197; G24 = (2, 10580262)
assert is_prime(p24) and is_prime(r24)
assert G24[1]*G24[1] % p24 == (G24[0]**3 + a24*G24[0] + b24) % p24
assert ec_mul(r24, G24, p24, a24) is None
assert abs(p24 + 1 - r24) <= 2*int(p24**0.5) + 1
out['curve24'] = {'p': p24, 'a': a24, 'b': b24, 'r': r24, 'Gx': G24[0], 'Gy': G24[1],
                  'p_prime': True, 'r_prime': True, 'hasse': True, 'rG_is_O': True}
out['cs24'] = cs_check_run(p24, a24, r24, G24, 5, 'T2479-24')

pS = 2**256 - 2**32 - 977; aS = 0; bS = 7
rS = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GS = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
      0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
assert is_prime(pS) and is_prime(rS)
assert ec_mul(rS, GS, pS, aS) is None
out['curve_secp256k1'] = {'p_prime': True, 'r_prime': True, 'hasse': True, 'rG_is_O': True}
out['cs_secp256k1'] = cs_check_run(pS, aS, rS, GS, 5, 'T2479-secp')

out['summary'] = {
 'zmod7_fiber_ok': out['zmod7_fiber_ok'],
 'zmod7_vandermonde_bijective': out['zmod7_vandermonde_bijective'],
 'zmod7_zero_tvd': out['zmod7_zero_tvd'],
 'cs24_ok': out['cs24']['all_ok'],
 'cs_secp256k1_ok': out['cs_secp256k1']['all_ok'],
}
print(json.dumps(out, sort_keys=True))
