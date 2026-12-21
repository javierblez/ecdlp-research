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
rng = random.Random(2587)

# ---------- 1. exhaustive ZMod 11 BGR batching (k=3) ----------
r = 11
e = [3, 0, 7]           # some e_i != 0
k = 3
bad = 0; total = 0
for a0 in range(r):
    for a1 in range(r):
        for a2 in range(r):
            total += 1
            if (a0*e[0] + a1*e[1] + a2*e[2]) % r == 0: bad += 1
out['zmod11_bgr_total'] = total
out['zmod11_bgr_bad'] = bad
out['zmod11_bgr_bound'] = r**(k-1)
out['zmod11_bgr_ok'] = bool(bad == r**(k-1) and bad <= r**(k-1))

# ---------- 2. 16 live secp256k1 half-size ECDSA verifications ----------
pS = 2**256 - 2**32 - 977; aS = 0; bS = 7
rS = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GS = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
      0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
assert is_prime(pS) and is_prime(rS) and ec_mul(rS, GS, pS, aS) is None
sq = math.isqrt(rS) + 1

def thue_2d(u, r):
    """find v1, v2 with |v1|, |v2| <= sqrt(r), v1 = v2*u mod r (extended Euclid)."""
    # maintain (t, s) with t*u = s mod r
    t0, s0 = 0, r
    t1, s1 = 1, u % r
    while s1 >= sq:
        q = s0 // s1
        t0, s0, t1, s1 = t1, s1, t0 - q*t1, s0 - q*s1
    # s1 < sq; t1 may be large: reduce t1 mod r to signed
    v2 = t1 % r
    if v2 > r // 2: v2 -= r
    v1 = s1
    if v1 > r // 2: v1 -= r
    return v1, v2

hs_ok = 0; hs_total = 0
for trial in range(16):
    x = 1 + rng.randrange(1, rS-1)
    Q = ec_mul(x, GS, pS, aS)
    z = rng.randrange(1, rS)
    kk = 1 + rng.randrange(1, rS-1)
    R = ec_mul(kk, GS, pS, aS)
    rr = R[0] % rS
    s = (pow(kk, -1, rS) * (z + rr*x)) % rS
    # standard ECDSA verify: R = [u1]G + [u2]Q, u1 = z/s, u2 = r/s
    sinv = pow(s, -1, rS)
    u1 = (z * sinv) % rS; u2 = (rr * sinv) % rS
    Rstd = ec_add(ec_mul(u1, GS, pS, aS), ec_mul(u2, Q, pS, aS), pS, aS)
    # half-size: v1 = v2*u2 mod r with |v1|,|v2| <= sqrt(r)
    v1, v2 = thue_2d(u2, rS)
    assert (v2 * u2 - v1) % rS == 0
    assert abs(v1) <= sq and abs(v2) <= sq and v2 != 0
    # [v2]R = [v2*u1]G + [v1]Q  (with half-size scalars)
    lhs = ec_mul(v2 % rS, Rstd, pS, aS)
    rhs = ec_add(ec_mul((v2*u1) % rS, GS, pS, aS), ec_mul(v1 % rS, Q, pS, aS), pS, aS)
    hs_total += 1
    if lhs == rhs and Rstd == R: hs_ok += 1
out['secp256k1_halfsize_checks'] = hs_total
out['secp256k1_halfsize_ok'] = hs_ok

# ---------- 3. 24-bit 3D simultaneous approximation on E/F_16777213 ----------
p24 = 16777213; a24 = 3; b24 = 37; r24 = 16775197; G24 = (2, 10580262)
assert is_prime(p24) and is_prime(r24) and ec_mul(r24, G24, p24, a24) is None
m = int(round(r24 ** (1/3))) + 1
found3 = None
for v0 in range(1, m*m + 1):
    v1 = (v0 * 12345) % r24
    v2 = (v0 * 67891) % r24
    if v1 > r24//2: v1 -= r24
    if v2 > r24//2: v2 -= r24
    if abs(v1) < (r24 + m - 1)//m and abs(v2) < (r24 + m - 1)//m:
        found3 = (v0, v1, v2); break
out['three_d_v0'] = found3[0] if found3 else None
out['three_d_ok'] = bool(found3 is not None)
if found3:
    v0, v1, v2 = found3
    # live 3-scalar equivalence on the curve: [v0]R = [v1]P + [v2]Q with R = [u1]P + [u2]Q
    u1 = 12345; u2 = 67891
    R = ec_add(ec_mul(u1, G24, p24, a24), ec_mul(u2, G24, p24, a24), p24, a24)
    lhs = ec_mul(v0, R, p24, a24)
    rhs = ec_add(ec_mul(v1 % r24, G24, p24, a24), ec_mul(v2 % r24, G24, p24, a24), p24, a24)
    out['three_d_equiv_ok'] = bool(lhs == rhs)
else:
    out['three_d_equiv_ok'] = False

out['all_checks_passed'] = bool(out['zmod11_bgr_ok'] and hs_ok == hs_total and out['three_d_ok'] and out['three_d_equiv_ok'])
out['no_sub_sqrt_claim'] = True
print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
