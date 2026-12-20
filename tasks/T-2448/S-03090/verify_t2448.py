#!/usr/bin/env python3
"""T-2448 companion stdlib verifier: recursive Bulletproofs IPA completeness (2^k -> 1),
forged inner-product rejection, 4-challenge Laurent-Vandermonde extraction, and Pedersen
binding -> ECDLP relation extraction on a certified 24-bit curve and secp256k1."""
import json, math, random

# ---------- curve arithmetic (affine, generic) ----------
def eadd(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2:
        if (y1+y2) % p == 0: return None
        lam = (3*x1*x1 + a) * pow(2*y1, -1, p) % p
    else:
        lam = (y2-y1) * pow(x2-x1, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1-x3) - y1) % p)

def emul(k, P, p, a):
    R = None; B = P
    while k:
        if k & 1: R = eadd(R, B, p, a)
        B = eadd(B, B, p, a); k >>= 1
    return R

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d = n-1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        a %= n
        if not a: continue
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

# certified 24-bit prime-order curve (from T-2430)
P24 = dict(p=13057973, a=9094600, b=9995886, r=13050803, P=(2578569, 3419114))
# secp256k1
SECP = dict(p=2**256 - 2**32 - 977, a=0, b=7,
            r=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
            P=(0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
               0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8))

def certify(c):
    p, a, b, r, P = c['p'], c['a'], c['b'], c['r'], c['P']
    assert is_prime(p) and is_prime(r)
    assert abs(r - (p+1)) <= 2*math.isqrt(p) + 1
    assert (P[1]*P[1] - (P[0]**3 + a*P[0] + b)) % p == 0
    assert emul(r, P, p, a) is None
    return True

def ip(a, b, r): return sum(x*y for x, y in zip(a, b)) % r

def ipa_run(c, n, rng):
    """Recursive IPA prover/verifier over a 2^k-length vector; returns (ok, rounds, final_check)."""
    p, a_c, r, P = c['p'], c['a'], c['r'], c['P']
    def smul(k, Pt): return emul(k % r, Pt, p, a_c)
    def padd(A, B): return eadd(A, B, p, a_c)
    def neg(A): return None if A is None else (A[0], (-A[1]) % p)
    def psum(terms):
        R = None
        for t in terms: R = padd(R, t)
        return R
    a = [rng.randrange(1, r) for _ in range(n)]
    b = [rng.randrange(1, r) for _ in range(n)]
    g = [smul(rng.randrange(1, r), P) for _ in range(n)]
    h = [smul(rng.randrange(1, r), P) for _ in range(n)]
    u = smul(rng.randrange(1, r), P)
    # commitment P0 = <a,g> + <b,h> + <a,b> u
    P0 = padd(padd(psum([smul(a[i], g[i]) for i in range(n)]),
                  psum([smul(b[i], h[i]) for i in range(n)])),
              smul(ip(a, b, r), u))
    rounds = []
    cur_a, cur_b, cur_g, cur_h = a[:], b[:], g[:], h[:]
    Pcur = P0
    while len(cur_a) > 1:
        m = len(cur_a)//2
        aL, aR = cur_a[:m], cur_a[m:]
        bL, bR = cur_b[:m], cur_b[m:]
        gL, gR = cur_g[:m], cur_g[m:]
        hL, hR = cur_h[:m], cur_h[m:]
        L = padd(padd(psum([smul(aL[i], gR[i]) for i in range(m)]),
                      psum([smul(bR[i], hL[i]) for i in range(m)])),
                 smul(ip(aL, bR, r), u))
        R = padd(padd(psum([smul(aR[i], gL[i]) for i in range(m)]),
                      psum([smul(bL[i], hR[i]) for i in range(m)])),
                 smul(ip(aR, bL, r), u))
        x = rng.randrange(1, r)
        xinv = pow(x, -1, r)
        cur_a = [(x*aL[i] + xinv*aR[i]) % r for i in range(m)]
        cur_b = [(xinv*bL[i] + x*bR[i]) % r for i in range(m)]
        cur_g = [padd(smul(xinv, gL[i]), smul(x, gR[i])) for i in range(m)]
        cur_h = [padd(smul(x, hL[i]), smul(xinv, hR[i])) for i in range(m)]
        Pcur = padd(padd(Pcur, smul((x*x) % r, L)), smul((xinv*xinv) % r, R))
        rounds.append((L, R, x))
    # final check: Pcur == a0 g0 + b0 h0 + a0 b0 u
    final = padd(padd(smul(cur_a[0], cur_g[0]), smul(cur_b[0], cur_h[0])),
                 smul((cur_a[0]*cur_b[0]) % r, u))
    return Pcur == final, len(rounds), P0, final, cur_a[0], cur_b[0], cur_g[0], cur_h[0], u

def main():
    out = {}
    assert certify(P24) and certify(SECP)
    out["curves_certified"] = 2
    rng = random.Random(20261220)
    # 1. recursive IPA completeness for n = 2^k, k = 1..4
    ok_comp = True; rounds_seen = {}
    for k in (1, 2, 3, 4):
        ok, nrounds, *_ = ipa_run(P24, 2**k, rng)
        ok_comp = ok_comp and ok and (nrounds == k)
        rounds_seen[str(2**k)] = nrounds
    out["ipa_recursive_completeness_ok"] = ok_comp
    out["rounds_by_n"] = rounds_seen
    # 2. forged inner-product rejection: commitment built with a wrong inner product fails
    p, a_c, r, P = P24['p'], P24['a'], P24['r'], P24['P']
    def smul(k, Pt): return emul(k % r, Pt, p, a_c)
    def padd(A, B): return eadd(A, B, p, a_c)
    n = 4
    a = [rng.randrange(1, r) for _ in range(n)]
    b = [rng.randrange(1, r) for _ in range(n)]
    g = [smul(rng.randrange(1, r), P) for _ in range(n)]
    h = [smul(rng.randrange(1, r), P) for _ in range(n)]
    u = smul(rng.randrange(1, r), P)
    true_ip = ip(a, b, r)
    wrong_ip = (true_ip + 1) % r
    Pgood = padd(padd(padd(sum([smul(a[i], g[i]) for i in range(n)], None), None) if False else None, None) if False else None, None) if False else None
    def psum(ts):
        R = None
        for t in ts: R = padd(R, t)
        return R
    Pgood = padd(padd(psum([smul(a[i], g[i]) for i in range(n)]), psum([smul(b[i], h[i]) for i in range(n)])), smul(true_ip, u))
    Pbad = padd(padd(psum([smul(a[i], g[i]) for i in range(n)]), psum([smul(b[i], h[i]) for i in range(n)])), smul(wrong_ip, u))
    # run the honest folding on Pbad: final check must fail
    def fold_check(Pstart):
        ca, cb, cg, ch = a[:], b[:], g[:], h[:]
        Pc = Pstart
        while len(ca) > 1:
            m = len(ca)//2
            aL, aR = ca[:m], ca[m:]; bL, bR = cb[:m], cb[m:]
            gL, gR = cg[:m], cg[m:]; hL, hR = ch[:m], ch[m:]
            L = padd(padd(psum([smul(aL[i], gR[i]) for i in range(m)]), psum([smul(bR[i], hL[i]) for i in range(m)])), smul(ip(aL, bR, r), u))
            R = padd(padd(psum([smul(aR[i], gL[i]) for i in range(m)]), psum([smul(bL[i], hR[i]) for i in range(m)])), smul(ip(aR, bL, r), u))
            x = rng.randrange(1, r); xi = pow(x, -1, r)
            ca = [(x*aL[i] + xi*aR[i]) % r for i in range(m)]
            cb = [(xi*bL[i] + x*bR[i]) % r for i in range(m)]
            cg = [padd(smul(xi, gL[i]), smul(x, gR[i])) for i in range(m)]
            ch = [padd(smul(x, hL[i]), smul(xi, hR[i])) for i in range(m)]
            Pc = padd(padd(Pc, smul((x*x) % r, L)), smul((xi*xi) % r, R))
        final = padd(padd(smul(ca[0], cg[0]), smul(cb[0], ch[0])), smul((ca[0]*cb[0]) % r, u))
        return Pc == final
    out["forged_inner_product_rejected"] = (fold_check(Pgood) and not fold_check(Pbad))
    # 3. 4-challenge Laurent-Vandermonde: 3x3 system for [s_j, 1, s_j^-1] solved by Cramer
    ok_lv = True
    for _ in range(20):
        s = rng.sample(range(1, r), 3)
        y = [rng.randrange(1, r) for _ in range(3)]
        # solve alpha*s_j + beta + gamma/s_j = y_j by Gaussian elimination
        M = [[s[j] % r, 1, pow(s[j], -1, r), y[j]] for j in range(3)]
        for col in range(3):
            piv = next(i for i in range(col, 3) if M[i][col] % r != 0)
            M[col], M[piv] = M[piv], M[col]
            inv = pow(M[col][col], -1, r)
            M[col] = [(v*inv) % r for v in M[col]]
            for i in range(3):
                if i != col and M[i][col] % r != 0:
                    f = M[i][col]
                    M[i] = [(M[i][k] - f*M[col][k]) % r for k in range(4)]
        al, be, ga = M[0][3], M[1][3], M[2][3]
        ok_lv = ok_lv and all((al*s[j] + be + ga*pow(s[j], -1, r) - y[j]) % r == 0 for j in range(3))
    out["laurent_vandermonde_3x3_ok"] = ok_lv
    # 4. cubic vanishing: a degree <= 3 polynomial with 4 distinct roots is zero (check by interpolation)
    ok_cub = True
    for _ in range(20):
        xs = rng.sample(range(1, r), 4)
        # interpolate the unique degree <= 3 polynomial through (x_j, 0): must be the zero polynomial
        # solve Vandermonde [1, x, x^2, x^3] c = 0 -> c = 0 (det != 0)
        M = [[pow(xs[j], k, r) for k in range(4)] + [0] for j in range(4)]
        for col in range(4):
            piv = next(i for i in range(col, 4) if M[i][col] % r != 0)
            M[col], M[piv] = M[piv], M[col]
            inv = pow(M[col][col], -1, r)
            M[col] = [(v*inv) % r for v in M[col]]
            for i in range(4):
                if i != col and M[i][col] % r != 0:
                    f = M[i][col]
                    M[i] = [(M[i][k] - f*M[col][k]) % r for k in range(5)]
        ok_cub = ok_cub and all(M[i][4] % r == 0 for i in range(4))
    out["cubic_vanishing_4pt_ok"] = ok_cub
    # 5. Pedersen binding -> ECDLP relation extraction on secp256k1
    p2, a2, r2, G = SECP['p'], SECP['a'], SECP['r'], SECP['P']
    def smul2(k, Pt): return emul(k % r2, Pt, p2, a2)
    def padd2(A, B): return eadd(A, B, p2, a2)
    x = rng.randrange(1, r2)
    H = smul2(x, G)
    m1 = rng.randrange(1, r2); rho1 = rng.randrange(1, r2)
    C = padd2(smul2(m1, G), smul2(rho1, H))
    m2 = (m1 + 1) % r2
    rho2 = (rho1 - 1) % r2   # adjust so the commitment matches: m2 G + rho2 H = C requires (m2-m1) + (rho2-rho1)x = 0
    # choose rho2 such that (m1-m2) + (rho1-rho2)*x = 0 -> rho2 = rho1 + (m1-m2)/x
    rho2 = (rho1 + (m1 - m2) * pow(x, -1, r2)) % r2
    C2 = padd2(smul2(m2, G), smul2(rho2, H))
    ok_bind = (C == C2)
    xr = ((m1 - m2) * pow((rho2 - rho1) % r2, -1, r2)) % r2
    ok_bind = ok_bind and (smul2(xr, G) == H)
    out["pedersen_binding_ecdlp_secp256k1_ok"] = ok_bind
    out["ok"] = all(v for k, v in out.items() if isinstance(v, bool))
    print(json.dumps(out, separators=(',', ':')))

if __name__ == '__main__':
    main()
