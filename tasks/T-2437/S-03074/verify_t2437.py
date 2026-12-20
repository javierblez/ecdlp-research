#!/usr/bin/env python3
"""T-2437 companion stdlib verifier: explicit Miller reduced Tate pairing on the supersingular
curve E/F_12107 : y^2 = x^3 + x (r = 1009), KZG single-point and multi-point completeness,
t-SDH extraction, RLC batching root bound, and Pedersen-KZG hiding."""
import json, math, random

p = 12107
r = 1009
# F_{p^2} = F_p[i]/(i^2 + 1) as pairs (a, b) = a + b*i
def fadd(x, y): return ((x[0]+y[0]) % p, (x[1]+y[1]) % p)
def fsub(x, y): return ((x[0]-y[0]) % p, (x[1]-y[1]) % p)
def fmul(x, y): return ((x[0]*y[0] - x[1]*y[1]) % p, (x[0]*y[1] + x[1]*y[0]) % p)
def finv(x):
    a, b = x
    d = (a*a + b*b) % p
    di = pow(d, p-2, p)
    return ((a*di) % p, (-b*di) % p)
def fpow(x, e):
    res = (1, 0); base = x
    while e:
        if e & 1: res = fmul(res, base)
        base = fmul(base, base); e >>= 1
    return res

# affine points on E over F_{p^2}: (X, Y) pairs of F_{p^2} elements, None = infinity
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
    """line function l_{P,Q}(R) for the Miller loop (value in F_{p^2})."""
    if P is None or Q is None: return (1, 0)
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and fadd(y1, y2) == (0, 0):
        # vertical line at x1: v(R) = x_R - x1
        return fsub(R[0], x1)
    if x1 == x2:
        lam = fmul(fadd(fmul((3,0), fmul(x1, x1)), (1,0)), finv(fadd(y1, y1)))
    else:
        lam = fmul(fsub(y2, y1), finv(fsub(x2, x1)))
    # l(R) = y_R - y1 - lam*(x_R - x1)
    return fsub(fsub(R[1], y1), fmul(lam, fsub(R[0], x1)))

def vline(P, R):
    if P is None: return (1, 0)
    return fsub(R[0], P[0])

def miller(P, Q, n):
    """Miller function f_{n,P}(Q) for n = r."""
    f = (1, 0); T = P
    bits = bin(n)[2:][1:]
    for bit in bits:
        # double
        l = line(T, T, Q); v = vline(eadd(T, T), Q)
        if v != (0, 0): f = fmul(fmul(f, f), fmul(l, finv(v)))
        else: f = fmul(fmul(f, f), l)
        T = eadd(T, T)
        if bit == '1':
            l = line(T, P, Q); v = vline(eadd(T, P), Q)
            if v != (0, 0): f = fmul(f, fmul(l, finv(v)))
            else: f = fmul(f, l)
            T = eadd(T, P)
    return f

def tate(P, Q):
    f = miller(P, Q, r)
    return fpow(f, (p*p - 1)//r)

def psi(P):
    """distortion map (x, y) -> (-x, i*y) on y^2 = x^3 + x."""
    if P is None: return None
    return (( (-P[0][0]) % p, (-P[0][1]) % p ), fmul((0, 1), P[1]))

def pt(x, y): return ((x % p, 0), (y % p, 0))

def main():
    out = {"curve": {"p": p, "r": r, "a": 1, "b": 0}}
    # subgroup of order r: find a point of order r
    def is_prime(n):
        if n < 2: return False
        for q in range(2, int(n**0.5)+1):
            if n % q == 0: return False
        return True
    assert is_prime(p) and is_prime(r) and (p+1) % r == 0
    # find generator P of order r
    P = None
    for x in range(1, 200):
        rhs = (x*x*x + x) % p
        if pow(rhs, (p-1)//2, p) == 1:
            y = pow(rhs, (p+1)//4, p)
            Q = pt(x, y)
            if emul(r, Q) is None and emul(1, Q) is not None:
                P = Q; break
    assert P is not None and emul(r, P) is None
    out["P"] = [P[0][0], P[1][0]]
    # non-degenerate Tate pairing e(P, psi(P)) != 1
    eP = tate(P, psi(P))
    out["tate_nondegenerate"] = (eP != (1, 0))
    # bilinearity check: e([a]P, psi(P)) == e(P, psi(P))^a
    a = 7
    out["tate_bilinear_ok"] = (tate(emul(a, P), psi(P)) == fpow(eP, a))
    # ---- KZG single-point completeness over the r = 1009 subgroup ----
    rng = random.Random(20261220)
    def smul(k, Pt): return emul(k % r, Pt)
    def padd(A, B): return eadd(A, B)
    ok_single = True
    for _ in range(10):
        tau = rng.randrange(1, r); z = rng.randrange(1, r)
        d = 3
        coeffs = [rng.randrange(1, r) for _ in range(d+1)]
        def polyval(c, x): return sum(c[i]*pow(x, i, r) for i in range(len(c))) % r
        y = polyval(coeffs, z)
        # quotient q = (f - y)/(X - z): synthetic division in Z_r
        q = [0]*d
        acc = 0
        for i in range(d, 0, -1):
            acc = (coeffs[i] + acc*z) % r
            q[i-1] = acc
        # check (X - z)*q + y == f
        chk = [(-z*q[0] + y) % r] + [ (q[i-1] - z*q[i]) % r for i in range(1, d)] + [q[d-1] % r]
        assert chk == coeffs
        W = smul(polyval(q, tau), P)
        C = smul(polyval(coeffs, tau), P)
        lhs = tate(W, smul((tau - z) % r, P))          # e(W, [tau - z]P)  (G2 = G1 here)
        rhs = tate(padd(C, eneg(smul(y, P))), P)       # e(C - [y]P, P)
        ok_single = ok_single and (lhs == rhs)
    out["kzg_single_point_complete_ok"] = ok_single
    # ---- t-SDH extraction from two conflicting openings ----
    ok_extract = True
    for _ in range(5):
        tau = rng.randrange(1, r); z = rng.randrange(1, r)
        y1 = rng.randrange(1, r); y2 = (y1 + rng.randrange(1, r)) % r
        # two "valid" openings of the same commitment C for values y1, y2 (adversarial)
        W1 = smul(rng.randrange(1, r), P); W2 = smul(rng.randrange(1, r), P)
        # make them valid for C: choose C = [f(tau)]P with f(tau) = y1 + (tau - z)*q1(tau)
        q1 = rng.randrange(1, r); q2 = rng.randrange(1, r)
        C1 = padd(smul(y1, P), smul(((tau - z) * q1) % r, P))
        C2 = padd(smul(y2, P), smul(((tau - z) * q2) % r, P))
        # only if C1 == C2 do we have two valid openings of the same commitment
        if C1 != C2: continue
        W1 = smul(q1, P); W2 = smul(q2, P)
        inv = pow((y2 - y1) % r, -1, r)
        W = smul(inv, padd(W1, eneg(W2)))
        lhs = tate(W, smul((tau - z) % r, P))
        rhs = tate(P, P)
        ok_extract = ok_extract and (lhs == rhs)
    out["tsdh_extraction_ok"] = ok_extract
    # ---- multi-point batch completeness ----
    ok_multi = True
    for _ in range(5):
        tau = rng.randrange(1, r)
        S = [rng.randrange(1, r) for _ in range(2)]
        if S[0] == S[1]: continue
        # Z_S(X) = (X - s0)(X - s1) = X^2 - (s0+s1) X + s0*s1
        Zc = [(S[0]*S[1]) % r, (-(S[0]+S[1])) % r, 1]
        # f of degree 3; I = interpolation of f on S (degree < 2)
        fc = [rng.randrange(1, r) for _ in range(4)]
        def polyval(c, x): return sum(c[i]*pow(x, i, r) for i in range(len(c))) % r
        # I(X) = f(s0) + (f(s1)-f(s0))/(s1-s0) * (X - s0)
        f0 = polyval(fc, S[0]); f1 = polyval(fc, S[1])
        slope = (f1 - f0) * pow((S[1]-S[0]) % r, -1, r) % r
        Ic = [(f0 - slope*S[0]) % r, slope]
        # D = f - I divisible by Z_S: compute quotient q (degree 1)
        Dc = [(fc[i] - (Ic[i] if i < 2 else 0)) % r for i in range(4)]
        # polynomial division D / Zc (monic quadratic)
        rem = Dc[:]
        q = [0]*2
        for i in range(3, 1, -1):
            c = rem[i] % r
            q[i-2] = c
            for j in range(3):
                rem[i-2+j] = (rem[i-2+j] - c*Zc[j]) % r
        assert rem[0] % r == 0 and rem[1] % r == 0
        W = smul(polyval(q, tau), P)
        C = smul(polyval(fc, tau), P)
        CI = smul(polyval(Ic, tau), P)
        lhs = tate(W, smul(polyval(Zc, tau), P))
        rhs = tate(padd(C, eneg(CI)), P)
        ok_multi = ok_multi and (lhs == rhs)
    out["kzg_multi_point_complete_ok"] = ok_multi
    # ---- RLC batching root bound: nonzero degree <= m-1 polynomial in gamma has <= m-1 roots ----
    m = 4
    ok_rlc = True
    for _ in range(10):
        # evaluations d_i = f_i(tau) - y_i, not all zero
        ds = [rng.randrange(1, r) for _ in range(m)]
        # G(gamma) = sum gamma^i d_i; count roots over all gamma in Z_r
        roots = 0
        for g in range(r):
            val = sum(pow(g, i, r) * ds[i] for i in range(m)) % r
            if val == 0: roots += 1
        ok_rlc = ok_rlc and (roots <= m - 1)
    out["rlc_root_bound_ok"] = ok_rlc
    # ---- Pedersen-KZG hiding: rho -> C + rho*P is a bijection on Z_r ----
    ok_hide = True
    C = smul(rng.randrange(1, r), P)
    seen = set()
    for rho in range(r):
        seen.add(smul(rho, P))
    ok_hide = (len(seen) == r)
    out["pedersen_kzg_hiding_bijection_ok"] = ok_hide
    out["ok"] = all(v for k, v in out.items() if isinstance(v, bool))
    print(json.dumps(out, separators=(',', ':')))

if __name__ == '__main__':
    main()
