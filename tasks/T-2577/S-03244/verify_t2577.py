import json, math, random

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
rng = random.Random(2577)

# ---------- 1. exhaustive ZMod 7 ----------
r = 7
ok = True; checks = 0
for trial in range(60):
    xA, k, rv, xB = [rng.randrange(r) for _ in range(4)]
    if (rv + xA) % r == 0: continue
    # SDSS1: s = k/(rv+xA), R = s*(rv+xA) = k
    s = (k * pow((rv + xA) % r, -1, r)) % r
    R = (s * (rv + xA)) % r
    checks += 1
    if R != k % r: ok = False
    # SDSS2: s = k - rv*xA, R = s + rv*xA = k
    s2 = (k - rv*xA) % r
    if (s2 + rv*xA) % r != k % r: ok = False
    # CDH bridge: xB*k == k*xB
    if (xB*k) % r != (k*xB) % r: ok = False
    # forking SDSS1: two hashes r1 != r2 with same k
    r1 = rng.randrange(r); r2 = (r1 + 1 + rng.randrange(r-1)) % r
    if (r1 + xA) % r == 0 or (r2 + xA) % r == 0: continue
    s1 = (k * pow((r1 + xA) % r, -1, r)) % r
    s2b = (k * pow((r2 + xA) % r, -1, r)) % r
    if s1 == s2b: continue
    xrec = ((s2b*r2 - s1*r1) * pow((s1 - s2b) % r, -1, r)) % r
    checks += 1
    if xrec != xA: ok = False
    # forking SDSS2
    t1 = (k - r1*xA) % r; t2 = (k - r2*xA) % r
    if r1 != r2:
        xrec2 = ((t1 - t2) * pow((r2 - r1) % r, -1, r)) % r
        if xrec2 != xA: ok = False
out['zmod7_checks'] = checks
out['zmod7_ok'] = bool(ok)

# ---------- 2. on-curve SDSS1/SDSS2 on 24-bit curve and secp256k1 ----------
def run_curve(p, a, rr, G, seed):
    def hsc(*args): return int.from_bytes(__import__('hashlib').sha256(repr((seed,)+args).encode()).digest(), 'big') % rr
    ok = True; certs = 0
    for trial in range(6):
        xA = 1 + hsc('xA', trial) % (rr-1)
        xB = 1 + hsc('xB', trial) % (rr-1)
        k = 1 + hsc('k', trial) % (rr-1)
        YA = ec_mul(xA, G, p, a); YB = ec_mul(xB, G, p, a)
        R = ec_mul(k, G, p, a)
        K1 = ec_mul(xB, R, p, a); K2 = ec_mul(k, YB, p, a)
        if K1 != K2: ok = False
        rv = hsc('rv', trial) % rr
        if (rv + xA) % rr == 0: rv = (rv + 1) % rr
        # SDSS1
        s = (k * pow((rv + xA) % rr, -1, rr)) % rr
        # R' = [s]([rv]P + YA)
        Rp = ec_mul(s, ec_add(ec_mul(rv, G, p, a), YA, p, a), p, a)
        certs += 1
        if Rp != R: ok = False
        # SDSS2
        s2 = (k - rv*xA) % rr
        Rp2 = ec_add(ec_mul(s2, G, p, a), ec_mul(rv, YA, p, a), p, a)
        certs += 1
        if Rp2 != R: ok = False
        # forking extraction (SDSS1): two hashes r1 != r2
        r1 = rv; r2 = (rv + 1 + hsc('r2', trial) % (rr-1)) % rr
        if r2 == r1: r2 = (r1 + 1) % rr
        if (r1 + xA) % rr != 0 and (r2 + xA) % rr != 0:
            s1 = (k * pow((r1 + xA) % rr, -1, rr)) % rr
            s2b = (k * pow((r2 + xA) % rr, -1, rr)) % rr
            if s1 != s2b:
                xrec = ((s2b*r2 - s1*r1) * pow((s1 - s2b) % rr, -1, rr)) % rr
                certs += 1
                if ec_mul(xrec, G, p, a) != YA: ok = False
        # judge verification: judge with xB recomputes K = [xB]R and checks K == [k]YB
        if ec_mul(xB, Rp, p, a) != K1: ok = False
    return {'ok': bool(ok), 'certs': certs}

p24 = 16777213; a24 = 3; b24 = 37; r24 = 16775197; G24 = (2, 10580262)
assert is_prime(p24) and is_prime(r24)
assert G24[1]*G24[1] % p24 == (G24[0]**3 + a24*G24[0] + b24) % p24
assert ec_mul(r24, G24, p24, a24) is None
out['curve24'] = {'p': p24, 'a': a24, 'b': b24, 'r': r24, 'p_prime': True, 'r_prime': True, 'rG_is_O': True}
out['signcryption24'] = run_curve(p24, a24, r24, G24, 'T2577-24')

pS = 2**256 - 2**32 - 977; aS = 0; bS = 7
rS = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GS = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
      0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
assert is_prime(pS) and is_prime(rS) and ec_mul(rS, GS, pS, aS) is None
out['curve_secp256k1'] = {'p_prime': True, 'r_prime': True, 'rG_is_O': True}
out['signcryption_secp256k1'] = run_curve(pS, aS, rS, GS, 'T2577-secp')

out['all_checks_passed'] = bool(ok and out['signcryption24']['ok'] and out['signcryption_secp256k1']['ok'])
out['no_sub_sqrt_claim'] = True
print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
