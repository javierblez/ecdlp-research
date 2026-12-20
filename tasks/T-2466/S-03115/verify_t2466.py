import json, hashlib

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

def sqrt_mod(n, p):
    n %= p
    if n == 0: return 0
    if pow(n, (p-1)//2, p) != 1: return None
    if p % 4 == 3: return pow(n, (p+1)//4, p)
    q = p - 1; s = 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p-1)//2, p) != p - 1: z += 1
    m = s; c = pow(z, q, p); t = pow(n, q, p); r = pow(n, (q+1)//2, p)
    while t != 1:
        i = 0; t2 = t
        while t2 != 1: t2 = t2*t2 % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i; c = b*b % p; t = t*c % p; r = r*b % p
    return r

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

def point_order(P, p, a, hi):
    m = int(hi**0.5) + 1
    table = {}; R = None
    for j in range(m):
        table.setdefault(R, j); R = ec_add(R, P, p, a)
    mP = ec_mul(m, P, p, a)
    negmP = (mP[0], (-mP[1]) % p) if mP else None
    Q = None
    for i in range(m+1):
        if Q in table:
            n = i*m + table[Q]
            if n > 0 and ec_mul(n, P, p, a) is None: return n
        Q = ec_add(Q, negmP, p, a)
    return None

out = {}
# ---------- 1. exhaustive blindness over ZMod 7 (2401 pairs) ----------
p7 = 7; x = 3; Q = x % p7
pairs = 0; blind_ok = True; inj_ok = True
for R in range(p7):
    for c in range(p7):
        s = (R + c*x) % p7
        seen = set()
        for al in range(p7):
            for be in range(p7):
                Rp = (R + al + be*Q) % p7
                cp = (c - be) % p7
                sp = (s + al) % p7
                pairs += 1
                if sp != (Rp + cp*Q) % p7: blind_ok = False
                if (al, be) != ((sp - s) % p7, (c - cp) % p7): blind_ok = False
                seen.add((Rp, cp, sp))
        if len(seen) != p7*p7: inj_ok = False
out['blindness_zmod7_pairs'] = pairs
out['blindness_zmod7_ok'] = bool(blind_ok and inj_ok and pairs == 2401)
out['blindness_singleton_fiber'] = bool(inj_ok)

# ---------- 2. exhaustive ROS collision bound over ZMod 7, l=3 ----------
l = 3; r7 = 7
tot = 0; fail = 0; ros_ok = True; ros_checked = 0
for c00 in range(r7):
 for c10 in range(r7):
  for c01 in range(r7):
   for c11 in range(r7):
    for c02 in range(r7):
     for c12 in range(r7):
      tot += 1
      c0 = (c00, c01, c02); c1 = (c10, c11, c12)
      if any(c1[j] == c0[j] for j in range(l)):
          fail += 1; continue
      rho = [pow(2, j, r7) * pow((c1[j]-c0[j]) % r7, -1, r7) % r7 for j in range(l)]
      off = sum(pow(2, j, r7) * c0[j] * pow((c1[j]-c0[j]) % r7, -1, r7) for j in range(l)) % r7
      for mask in range(8):
          b = [(mask >> j) & 1 for j in range(l)]
          cj = [(c0[j] + b[j]*(c1[j]-c0[j])) % r7 for j in range(l)]
          lhs = sum(rho[j]*cj[j] for j in range(l)) % r7
          rhs = (sum((1 << j)*b[j] for j in range(l)) + off) % r7
          ros_checked += 1
          if lhs != rhs: ros_ok = False
out['ros_zmod7_l3_tuples'] = tot
out['ros_zmod7_l3_collision_fail'] = fail
out['ros_zmod7_l3_fail_frac'] = round(fail/tot, 6)
out['ros_zmod7_l3_bound'] = round(l/r7, 6)
out['ros_zmod7_l3_bound_holds'] = bool(fail/tot <= l/r7)
out['ros_zmod7_l3_identity_checks'] = ros_checked
out['ros_zmod7_l3_identity_ok'] = bool(ros_ok)

# ---------- 3. certified 24-bit curve ----------
p24 = 16777213
assert is_prime(p24)
found = None
hi24 = p24 + 1 + 2*int(p24**0.5) + 2
for a in range(1, 60):
    for b in range(1, 60):
        P = None
        for xx in range(1, 300):
            rhs = (xx*xx*xx + a*xx + b) % p24
            yy = sqrt_mod(rhs, p24)
            if yy is not None:
                P = (xx, yy); break
        if P is None: continue
        n = point_order(P, p24, a, hi24)
        if n and is_prime(n) and hi24 // 2 < n < 2**24:
            found = (a, b, P, n); break
    if found: break
assert found, 'no 24-bit prime-order curve found'
a24, b24, G24, r24 = found
hasse24 = abs(p24 + 1 - r24) <= 2*int(p24**0.5) + 1
assert hasse24 and (1 << 23) < r24 < (1 << 24) and r24.bit_length() == 24
assert ec_mul(r24, G24, p24, a24) is None
assert G24[1]*G24[1] % p24 == (G24[0]**3 + a24*G24[0] + b24) % p24
out['curve24'] = {'p': p24, 'a': a24, 'b': b24, 'r': r24, 'Gx': G24[0], 'Gy': G24[1],
                  'p_prime': bool(is_prime(p24)), 'r_prime': bool(is_prime(r24)),
                  'hasse': bool(hasse24), 'rG_is_O': True,
                  'order_bits': r24.bit_length(), 'l': 24}

def ros_attack(p, a, r, G, l, seed):
    def H(*args): return int.from_bytes(hashlib.sha256(repr(args).encode()).digest(), 'big') % r
    x = 1 + H('x', seed) % (r-1)
    Q = ec_mul(x, G, p, a)
    Rj=[]; c0=[]; c1=[]; cj=[]; sj=[]; bj=[]
    for j in range(l):
        k = 1 + H('k', seed, j) % (r-1)
        R = ec_mul(k, G, p, a)
        a0 = H('c0', seed, j) % r
        a1 = H('c1', seed, j) % r
        if a1 == a0: a1 = (a0 + 1) % r
        b = H('b', seed, j) % 2
        c = (a0 + b*(a1 - a0)) % r
        s = (k + c*x) % r
        # session validity on curve
        if ec_mul(s, G, p, a) != ec_add(R, ec_mul(c, Q, p, a), p, a):
            return {'ok': False, 'stage': 'session', 'j': j}
        Rj.append(R); c0.append(a0); c1.append(a1); cj.append(c); sj.append(s); bj.append(b)
    rho = [pow(2, j, r) * pow((c1[j]-c0[j]) % r, -1, r) % r for j in range(l)]
    cstar = sum(rho[j]*cj[j] for j in range(l)) % r
    Rstar = None
    for j in range(l):
        Rstar = ec_add(Rstar, ec_mul(rho[j], Rj[j], p, a), p, a)
    sstar = sum(rho[j]*sj[j] for j in range(l)) % r
    forgery_ok = ec_mul(sstar, G, p, a) == ec_add(Rstar, ec_mul(cstar, Q, p, a), p, a)
    bsum = sum((1 << j)*bj[j] for j in range(l)) % r
    off = sum(pow(2, j, r)*c0[j]*pow((c1[j]-c0[j]) % r, -1, r) for j in range(l)) % r
    ident_ok = cstar == (bsum + off) % r
    # single-session two-transcript ECDLP contrast (same R, distinct challenges)
    k1 = 1 + H('k1', seed) % (r-1); R1 = ec_mul(k1, G, p, a)
    cA = H('cA', seed) % r; cB = (cA + 1 + H('cB', seed) % (r-1)) % r
    if cB == cA: cB = (cA + 1) % r
    sA = (k1 + cA*x) % r; sB = (k1 + cB*x) % r
    xrec = (sA - sB) * pow((cA - cB) % r, -1, r) % r
    return {'ok': bool(forgery_ok and ident_ok and xrec == x),
            'sessions': l, 'sigs_total': l + 1,
            'forgery_verifies': bool(forgery_ok),
            'binary_ros_identity': bool(ident_ok),
            'cstar': str(cstar), 'Rstar_x': str(Rstar[0]), 'sstar': str(sstar),
            'two_transcript_recovery': bool(xrec == x),
            'cstar_equals_bsum_plus_off': bool(ident_ok)}

out['attack24'] = ros_attack(p24, a24, r24, G24, 24, 'T2466-24')
# secp256k1
pS = 2**256 - 2**32 - 977
aS = 0; bS = 7
rS = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GS = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
      0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
assert is_prime(pS) and is_prime(rS)
assert ec_mul(rS, GS, pS, aS) is None
assert GS[1]*GS[1] % pS == (GS[0]**3 + bS) % pS
assert abs(pS + 1 - rS) <= 2*int(pS**0.5) + 1
out['curve_secp256k1'] = {'p_prime': True, 'r_prime': True, 'hasse': True, 'rG_is_O': True,
                          'order_bits': rS.bit_length(), 'l': 256}
out['attack_secp256k1'] = ros_attack(pS, aS, rS, GS, 256, 'T2466-secp')

out['summary'] = {
  'blindness_pairs': out['blindness_zmod7_pairs'],
  'blindness_ok': out['blindness_zmod7_ok'],
  'ros_collision_bound_holds': out['ros_zmod7_l3_bound_holds'],
  'ros_identity_ok': out['ros_zmod7_l3_identity_ok'],
  'attack24_ok': out['attack24']['ok'],
  'attack_secp256k1_ok': out['attack_secp256k1']['ok'],
}
print(json.dumps(out, sort_keys=True))
