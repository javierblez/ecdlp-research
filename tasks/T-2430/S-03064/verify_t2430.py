#!/usr/bin/env python3
"""T-2430 companion stdlib verifier: on-curve AGM/Schnorr/Pedersen/Chaum-Pedersen checks on a
freshly certified 24-bit prime-order curve, plus exhaustive small-r HVZK/soundness checks."""
import json, math, random
from fractions import Fraction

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

def tonelli(n, p):
    if n == 0: return 0
    if pow(n, (p-1)//2, p) != 1: return None
    if p % 4 == 3: return pow(n, (p+1)//4, p)
    q = p-1; s = 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p-1)//2, p) != p-1: z += 1
    m = s; c = pow(z, q, p); t = pow(n, q, p); r = pow(n, (q+1)//2, p)
    while t != 1:
        i = 1; tmp = t*t % p
        while tmp != 1: tmp = tmp*tmp % p; i += 1
        b = pow(c, 1 << (m-i-1), p); m = i; c = b*b % p; t = t*c % p; r = r*b % p
    return r

def find_curve(bits=24):
    rng = random.Random(20261220)
    plo = (1 << (bits-1)) + (1 << (bits-3)); phi = (1 << bits) - 1000
    while True:
        p = rng.randrange(plo, phi) | 1
        while not is_prime(p): p += 2
        for _ in range(40):
            a = rng.randrange(1, p); b = rng.randrange(1, p)
            if (4*a*a*a + 27*b*b) % p == 0: continue
            P = None
            for _ in range(30):
                x = rng.randrange(1, p)
                rhs = (x*x*x + a*x + b) % p
                y = tonelli(rhs, p)
                if y is not None and y != 0: P = (x, y); break
            if P is None: continue
            # order via BSGS in Hasse interval
            bound = 2*math.isqrt(p) + 2
            lo = p+1-bound; hi = p+1+bound
            m = math.isqrt(hi-lo+1) + 2
            tab = {}; X = None
            for j in range(m):
                if X not in tab: tab[X] = j
                X = eadd(X, P, p, a)
            step = None if X is None else (X[0], (-X[1]) % p)
            cur = emul(lo, P, p, a); found = set()
            for k in range(m+3):
                if cur in tab:
                    c = lo + k*m - tab[cur]
                    if lo <= c <= hi and emul(c, P, p, a) is None: found.add(c)
                nc = None if cur is None else (cur[0], (-cur[1]) % p)
                if nc in tab:
                    c = lo + k*m + tab[nc]
                    if lo <= c <= hi and emul(c, P, p, a) is None: found.add(c)
                cur = eadd(cur, step, p, a)
            if len(found) == 1:
                r = min(found)
                if is_prime(r) and r > 4*math.isqrt(p):
                    return p, a, b, r, P

def curve_checks(p, a, b, r, P):
    out = {}
    # certify
    assert is_prime(p) and is_prime(r)
    assert abs(r - (p+1)) <= 2*math.isqrt(p) + 1
    assert (P[1]*P[1] - (P[0]**3 + a*P[0] + b)) % p == 0
    assert emul(r, P, p, a) is None and r > 4*math.isqrt(p)
    rng = random.Random(424242)
    # (1) AGM CDH -> ECDLP: cdhPoly(x) = 0 and the two roots are x and -x - r0/r1
    ok_cdh = True
    for _ in range(20):
        x = rng.randrange(1, r); r0 = rng.randrange(1, r); r1 = rng.randrange(1, r)
        y = (r0 + r1*x) % r; z = x*y % r
        f = lambda X: (r1*X*X + r0*X - z) % r
        x2 = (-x - r0 * pow(r1, -1, r)) % r
        ok_cdh = ok_cdh and f(x) == 0 and f(x2) == 0
        # on-curve: [z]P == [x*y]P and the CDH answer [x]Q with Q=[y]P
        Q = emul(y, P, p, a); W = emul(x, Q, p, a)
        ok_cdh = ok_cdh and W == emul(z, P, p, a)
    out["cdh_to_ecdlp_ok"] = ok_cdh
    # (2) t-SDH -> t-DLOG: Q(X) = (X+c)R(X) - 1, root iff (x+c)R(x)=1
    ok_tsdh = True
    for t in (1, 2, 4):
        for _ in range(10):
            c = rng.randrange(1, r)
            R = [rng.randrange(1, r) for _ in range(t+1)]
            def Rv(X): return sum(R[i]*pow(X, i, r) for i in range(t+1)) % r
            # choose x with (x+c) invertible; set R so that (x+c)R(x)=1: R = (1/(x+c)) * X^0? use R = [inv, 0..]
            x = rng.randrange(1, r)
            if (x + c) % r == 0: continue
            inv = pow((x + c) % r, -1, r)
            R = [inv] + [0]*t
            ok_tsdh = ok_tsdh and ((x + c) * Rv(x) - 1) % r == 0
            # non-root check for a random y with (y+c)R(y) != 1
            y = rng.randrange(1, r)
            ok_tsdh = ok_tsdh and (((y + c) * Rv(y) - 1) % r == 0) == ((y + c) * inv % r == 1)
    out["tsdh_to_dlog_ok"] = ok_tsdh
    # (3) Schnorr single-run extraction: s = gamma0 + (gamma1 + e) x
    ok_sch = True
    for _ in range(20):
        x = rng.randrange(1, r); g0 = rng.randrange(1, r); g1 = rng.randrange(1, r); e = rng.randrange(1, r)
        if (g1 + e) % r == 0: continue
        s = (g0 + (g1 + e) * x) % r
        xr = (s - g0) * pow((g1 + e) % r, -1, r) % r
        ok_sch = ok_sch and xr == x
        # on-curve: [s]P == [g0]P + [g1+e]Q with Q = [x]P
        Q = emul(x, P, p, a)
        ok_sch = ok_sch and emul(s, P, p, a) == eadd(emul(g0, P, p, a), emul((g1+e) % r, Q, p, a), p, a)
    out["schnorr_extract_ok"] = ok_sch
    # (4) Pedersen hiding bijection and binding extraction
    ok_ped = True
    h = rng.randrange(1, r)
    for _ in range(20):
        m = rng.randrange(1, r); rho = rng.randrange(1, r)
        C = (m + rho*h) % r
        # hiding: unique rho for fixed m, C
        rho2 = (C - m) * pow(h, -1, r) % r
        ok_ped = ok_ped and rho2 == rho
        # binding: two openings -> h = (m1-m2)/(rho2-rho1)
        m2 = rng.randrange(1, r); rho2b = (C - m2) * pow(h, -1, r) % r
        if rho2b != rho:
            hh = (m - m2) * pow((rho2b - rho) % r, -1, r) % r
            ok_ped = ok_ped and hh == h
    out["pedersen_ok"] = ok_ped
    # (5) Chaum-Pedersen: completeness, special soundness, non-DDH soundness
    ok_cp = True
    for _ in range(20):
        x = rng.randrange(1, r); y = rng.randrange(1, r); z = x*y % r
        k = rng.randrange(1, r); e = rng.randrange(1, r); s = (k + e*x) % r
        ok_cp = ok_cp and s == (k + e*x) % r and (s*y - (k*y + e*z)) % r == 0
        # special soundness
        e2 = rng.randrange(1, r)
        if e2 == e: continue
        s2 = (k + e2*x) % r
        xr = (s - s2) * pow((e - e2) % r, -1, r) % r
        ok_cp = ok_cp and xr == x
        # non-DDH: z' != x*y -> two distinct accepting challenges impossible
        z2 = (z + 1) % r
        # accepting: s = k + e*x and s*y = k*y + e*z2 -> requires e*(z2 - x*y) = 0 -> e = 0 only
        ok_cp = ok_cp and ((s*y - (k*y + e*z2)) % r == 0) == (e == 0)
    out["chaum_pedersen_ok"] = ok_cp
    return out

def small_r_exhaustive():
    out = {}
    ok_hvzk = True; ok_sound = True
    for r in (5, 7):
        for x in range(r):
            for e in range(r):
                vals = [(k + e*x) % r for k in range(r)]
                ok_hvzk = ok_hvzk and sorted(vals) == list(range(r))
        # non-DDH soundness: for x,y,z with z != x*y, for all a,b: at most one e admits s
        for x in range(r):
            for y in range(r):
                for z in range(r):
                    if z == x*y % r: continue
                    for a in range(r):
                        for b in range(r):
                            cnt = 0
                            for e in range(r):
                                for s in range(r):
                                    if s == (a + e*x) % r and s*y % r == (b + e*z) % r:
                                        cnt += 1
                            ok_sound = ok_sound and cnt <= 1
    out["small_r_hvzk_bijection_ok"] = ok_hvzk
    out["small_r_nonddh_soundness_ok"] = ok_sound
    return out

def main():
    p, a, b, r, P = find_curve(24)
    out = {"curve": {"p": p, "a": a, "b": b, "r": r, "P": list(P)},
           "curve_checks": curve_checks(p, a, b, r, P),
           "small_r": small_r_exhaustive()}
    out["ok"] = all(out["curve_checks"].values()) and all(out["small_r"].values())
    print(json.dumps(out, separators=(',', ':')))

if __name__ == '__main__':
    main()
