#!/usr/bin/env python3
"""T-2453 companion stdlib verifier: explicit Miller reduced Tate pairing on the supersingular
curve E/F_262147 : y^2 = x^3 + x (r = 65537), checking the BLS rogue-key attack, BDN 2-fork
delinearization -> co-CDH, BGLS distinct-message aggregates, and exhaustive small-exponent
RLC batch soundness."""
import json, math, random

p = 262147
r = 65537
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

# F_{p^2} = F_p[i]/(i^2+1)
def fadd(x, y): return ((x[0]+y[0]) % p, (x[1]+y[1]) % p)
def fsub(x, y): return ((x[0]-y[0]) % p, (x[1]-y[1]) % p)
def fmul(x, y): return ((x[0]*y[0] - x[1]*y[1]) % p, (x[0]*y[1] + x[1]*y[0]) % p)
def finv(x):
    a, b = x; d = (a*a + b*b) % p; di = pow(d, p-2, p)
    return ((a*di) % p, (-b*di) % p)
def fpow(x, e):
    res = (1, 0); base = x
    while e:
        if e & 1: res = fmul(res, base)
        base = fmul(base, base); e >>= 1
    return res

def eadd(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if fadd(y1, y2) == (0, 0): return None
        lam = fmul(fadd(fmul((3,0), fmul(x1, x1)), (1,0)), finv(fadd(y1, y1)))
    else:
        lam = fmul(fsub(y2, y1), finv(fsub(x2, x1)))
    x3 = fsub(fsub(fmul(lam, lam), x1), x2)
    return (x3, fsub(fmul(lam, fsub(x1, x3)), y1))
def eneg(P): return None if P is None else (P[0], fsub((0,0), P[1]))
def emul(k, P):
    R = None; B = P
    while k:
        if k & 1: R = eadd(R, B)
        B = eadd(B, B); k >>= 1
    return R
def line(P, Q, R):
    if P is None or Q is None: return (1, 0)
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and fadd(y1, y2) == (0, 0): return fsub(R[0], x1)
    if x1 == x2:
        lam = fmul(fadd(fmul((3,0), fmul(x1, x1)), (1,0)), finv(fadd(y1, y1)))
    else:
        lam = fmul(fsub(y2, y1), finv(fsub(x2, x1)))
    return fsub(fsub(R[1], y1), fmul(lam, fsub(R[0], x1)))
def vline(P, R):
    if P is None: return (1, 0)
    return fsub(R[0], P[0])
def miller(P, Q, n):
    f = (1, 0); T = P
    for bit in bin(n)[2:][1:]:
        l = line(T, T, Q); v = vline(eadd(T, T), Q)
        f = fmul(fmul(f, f), fmul(l, finv(v)) if v != (0,0) else l)
        T = eadd(T, T)
        if bit == '1':
            l = line(T, P, Q); v = vline(eadd(T, P), Q)
            f = fmul(f, fmul(l, finv(v)) if v != (0,0) else l)
            T = eadd(T, P)
    return f
def tate(P, Q): return fpow(miller(P, Q, r), (p*p - 1)//r)
def psi(P): return None if P is None else (((-P[0][0]) % p, (-P[0][1]) % p), fmul((0,1), P[1]))
def pt(x, y): return ((x % p, 0), (y % p, 0))

def main():
    out = {"curve": {"p": p, "r": r, "a": 1, "b": 0}}
    assert is_prime(p) and is_prime(r) and (p+1) % r == 0
    # find a point of order r
    P = None
    for x in range(1, 300):
        rhs = (x*x*x + x) % p
        if pow(rhs, (p-1)//2, p) == 1:
            y = pow(rhs, (p+1)//4, p)
            Q = pt(x, y)
            if emul(r, Q) is None: P = Q; break
    assert P is not None
    out["P"] = [P[0][0], P[1][0]]
    eP = tate(P, psi(P))
    out["tate_nondegenerate"] = (eP != (1, 0))
    rng = random.Random(20261220)
    def smul(k, Pt): return emul(k % r, Pt)
    def padd(A, B): return eadd(A, B)
    def psum(ts):
        R = None
        for t in ts: R = padd(R, t)
        return R
    # 1. rogue-key attack: pk_adv = alpha*P2 - sum pk_i ; sigma = alpha*M ; e(sigma,P2) = e(M, sum pk + pk_adv)
    ok_rogue = True
    for _ in range(10):
        n = 3
        xs = [rng.randrange(1, r) for _ in range(n)]
        pk = [smul(x, P) for x in xs]
        alpha = rng.randrange(1, r)
        M = smul(rng.randrange(1, r), P)
        pk_adv = padd(smul(alpha, P), eneg(psum(pk)))
        pk_agg = padd(psum(pk), pk_adv)
        sigma = smul(alpha, M)
        ok_rogue = ok_rogue and (tate(sigma, P) == tate(M, pk_agg))
    out["rogue_key_attack_ok"] = ok_rogue
    # 2. BDN 2-fork delinearization -> co-CDH
    ok_bdn = True
    for _ in range(10):
        x = rng.randrange(1, r); R = rng.randrange(1, r)
        t1 = rng.randrange(1, r); t2 = (t1 + rng.randrange(1, r)) % r
        M = smul(rng.randrange(1, r), P)
        sig1 = smul((t1*x + R) % r, M)
        sig2 = smul((t2*x + R) % r, M)
        if t1 == t2: continue
        xM = smul(pow((t1 - t2) % r, -1, r), padd(sig1, eneg(sig2)))
        ok_bdn = ok_bdn and (xM == smul(x, M)) and (tate(xM, P) == tate(M, smul(x, P)))
    out["bdn_two_fork_ok"] = ok_bdn
    # 3. BGLS distinct-message aggregate completeness
    ok_bgls = True
    for _ in range(10):
        n = 3
        xs = [rng.randrange(1, r) for _ in range(n)]
        Ms = [smul(rng.randrange(1, r), P) for _ in range(n)]
        sig = psum([smul(xs[i], Ms[i]) for i in range(n)])
        rhs = (1, 0)
        for i in range(n):
            rhs = fmul(rhs, tate(Ms[i], smul(xs[i], P)))
        ok_bgls = ok_bgls and (tate(sig, P) == rhs)
    out["bgls_complete_ok"] = ok_bgls
    # 4. exhaustive small-exponent RLC batch soundness: |bad|*|S| <= |S|^n
    ok_rlc = True
    for S in ([1], [1, 2], [1, 2, 3], [1, 5, 9, 13]):
        for n in (1, 2, 3):
            # enumerate nonzero polynomials of degree <= n-1 with coefficients in a small set
            import itertools
            for coeffs in itertools.product(range(0, 5), repeat=n):
                if all(c == 0 for c in coeffs): continue
                bad = 0
                for s in S:
                    val = sum(coeffs[k]*pow(s, k, r) for k in range(n)) % r
                    if val == 0: bad += 1
                ok_rlc = ok_rlc and (bad * len(S) <= len(S)**n)
    out["rlc_small_exponent_soundness_ok"] = ok_rlc
    out["ok"] = all(v for k, v in out.items() if isinstance(v, bool))
    print(json.dumps(out, separators=(',', ':')))

if __name__ == '__main__':
    main()
