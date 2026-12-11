import json, math, random

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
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

def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    if pow(a, (p-1)//2, p) != 1: return None
    if p % 4 == 3: return pow(a, (p+1)//4, p)
    q = p-1; s = 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p-1)//2, p) != p-1: z += 1
    c = pow(z, q, p); r = pow(a, (q+1)//2, p); t = pow(a, q, p); m = s
    while t != 1:
        i = 0; tt = t
        while tt != 1: tt = tt*tt % p; i += 1
        b = pow(c, 1 << (m-i-1), p)
        r = r*b % p; c = b*b % p; t = t*c % p; m = i
    return r

def add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    if P[0] == Q[0]:
        if (P[1] + Q[1]) % p == 0: return None
        l = 3*P[0]*P[0] * pow(2*P[1], -1, p) % p
    else:
        l = (Q[1]-P[1]) * pow(Q[0]-P[0], -1, p) % p
    x = (l*l - P[0] - Q[0]) % p
    return (x, (l*(P[0]-x) - P[1]) % p)

def mul(k, P, p):
    R = None
    while k:
        if k & 1: R = add(R, P, p)
        P = add(P, P, p); k >>= 1
    return R

def rand_point(p, b, rng):
    while True:
        x = rng.randrange(p)
        y = sqrt_mod(x**3 + b, p)
        if y: return (x, y)

def j0_prime_order_curve(bits, rng):
    while True:
        p = rng.randrange(1 << (bits-1), 1 << bits) | 1
        if p % 3 != 1 or not is_prime(p): continue
        s = 0
        while True:
            t2 = 4*p - 3*s*s
            if t2 < 0: break
            t = math.isqrt(t2)
            if t*t == t2: break
            s += 1
        if t2 < 0: continue
        traces = {t, -t, (t+3*s)//2, -(t+3*s)//2, (t-3*s)//2, -(t-3*s)//2}
        Ns = [p + 1 - tr for tr in traces if is_prime(p + 1 - tr) and p + 1 - tr != p]
        if not Ns: continue
        for b in range(1, 40):
            P = rand_point(p, b, rng)
            for N in Ns:
                if mul(N, P, p) is None:
                    return p, b, N, P

def kangaroo(p, P, Q, W, rng, cap_factor=40):
    m = max(2.0, math.sqrt(W) / 2)
    ntab = 16
    tab = []
    for _ in range(ntab):
        s = rng.randrange(1, int(2*m))
        tab.append((s, mul(s, P, p)))
    dpmod = max(2, int(math.sqrt(W) / 16))
    def isdp(R): return R is not None and (R[0] * 2654435761 >> 5) % dpmod == 0
    start_t = (0, mul(W // 2, P, p)); start_w = (0, Q)
    pos = {"T": start_t, "W": start_w}
    seen = {}
    steps = 0
    cap = int(cap_factor * math.sqrt(W))
    while steps < cap:
        for who in ("T", "W"):
            d, R = pos[who]
            if R is None: return None
            j = (R[0] >> 3) % ntab
            d += tab[j][0]; R = add(R, tab[j][1], p); steps += 1
            pos[who] = (d, R)
            if isdp(R):
                key = R
                if key in seen and seen[key][0] != who:
                    other = seen[key][1]
                    dt, dw = (d, other) if who == "T" else (other, d)
                    return W // 2 + dt - dw, steps
                seen[key] = (who, d)
    return None


def find_phi(p, N, P):
    beta = None
    for g in range(2, p):
        c = pow(g, (p-1)//3, p)
        if c != 1: beta = c; break
    return (lambda R: None if R is None else (R[0]*beta % p, R[1])), beta

def herd2d(p, N, P, PH, a, b, A, B, rng, nt=16, nw=16, m=3, dpmod=4, ntab=32):
    tab = []
    for _ in range(ntab):
        al = be = 0
        while al + be == 0:
            al = rng.randrange(0, 2*m+1); be = rng.randrange(0, 2*m+1)
        tab.append((al, be, add(mul(al, P, p), mul(be, PH, p), p)))
    Q = add(mul(a, P, p), mul(b, PH, p), p)
    kang = []
    for _ in range(nt):
        u, v = rng.randrange(2*A), rng.randrange(2*B)
        kang.append(["T", u, v, add(mul(u, P, p), mul(v, PH, p), p)])
    for _ in range(nw):
        u, v = rng.randrange(A), rng.randrange(B)
        kang.append(["W", u, v, add(Q, add(mul(u, P, p), mul(v, PH, p), p), p)])
    seen = {}; steps = 0; cap = 60 * int(math.sqrt(A*B))
    while steps < cap:
        for k in kang:
            R = k[3]
            if R is None: return None, steps
            j = (R[0] >> 2) % ntab
            k[1] += tab[j][0]; k[2] += tab[j][1]
            k[3] = add(R, tab[j][2], p); steps += 1
            R = k[3]
            if R is not None and (R[0] * 2654435761 >> 7) % dpmod == 0:
                if R in seen and seen[R][0] != k[0]:
                    o = seen[R]
                    t, w = (k, o) if k[0] == "T" else (o, k)
                    return (t[1] - w[1], t[2] - w[2]), steps
                seen[R] = (k[0], k[1], k[2])
    return None, steps

def solve2d(p, N, P, PH, Q, A, B, rng, tries=6):
    cost = 0
    for t in range(tries):
        res, st = herd2d_Q(p, N, P, PH, Q, A, B, rng)
        cost += st
        if res is not None and 0 <= res[0] < A and 0 <= res[1] < B and add(mul(res[0], P, p), mul(res[1], PH, p), p) == Q:
            return res, cost, t
    return None, cost, tries

def herd2d_Q(p, N, P, PH, Q, A, B, rng, nt=16, nw=16, m=3, dpmod=4, ntab=32):
    tab = []
    for _ in range(ntab):
        al = be = 0
        while al + be == 0:
            al = rng.randrange(0, 2*m+1); be = rng.randrange(0, 2*m+1)
        tab.append((al, be, add(mul(al, P, p), mul(be, PH, p), p)))
    kang = []
    for _ in range(nt):
        u, v = rng.randrange(2*A), rng.randrange(2*B)
        kang.append(["T", u, v, add(mul(u, P, p), mul(v, PH, p), p)])
    for _ in range(nw):
        u, v = rng.randrange(A), rng.randrange(B)
        kang.append(["W", u, v, add(Q, add(mul(u, P, p), mul(v, PH, p), p), p)])
    seen = {}; steps = 0; cap = 60 * int(math.sqrt(A*B))
    while steps < cap:
        for k in kang:
            R = k[3]
            if R is None: return None, steps
            j = (R[0] >> 2) % ntab
            k[1] += tab[j][0]; k[2] += tab[j][1]
            k[3] = add(R, tab[j][2], p); steps += 1
            R = k[3]
            if R is not None and (R[0] * 2654435761 >> 7) % dpmod == 0:
                if R in seen and seen[R][0] != k[0]:
                    o = seen[R]
                    t, w = (k, o) if k[0] == "T" else (o, k)
                    return (t[1] - w[1], t[2] - w[2]), steps
                seen[R] = (k[0], k[1], k[2])
    return None, steps

def run(solves=100):
    rng = random.Random(631)
    p, b0, N, P = j0_prime_order_curve(22, rng)
    phi, beta = find_phi(p, N, P)
    PH = phi(P)
    cells = []
    for L in (6, 7, 8):
        A = B = 1 << L; W = A * B
        c1 = []; c2 = []; ok1 = ok2 = 0; first_try = 0
        for _ in range(solves):
            n = rng.randrange(W)
            Q1 = mul(n, P, p)
            r = kangaroo(p, P, Q1, W, rng)
            if r is not None and mul(r[0] % N, P, p) == Q1:
                ok1 += 1; c1.append(r[1])
            a, b = rng.randrange(A), rng.randrange(B)
            Q2 = add(mul(a, P, p), mul(b, PH, p), p)
            res, cost, t = solve2d(p, N, P, PH, Q2, A, B, rng)
            if res is not None and add(mul(res[0], P, p), mul(res[1], PH, p), p) == Q2:
                ok2 += 1; c2.append(cost); first_try += (t == 0)
        sw = math.sqrt(W)
        def stat(xs):
            mu = sum(xs)/len(xs); sd = (sum((x-mu)**2 for x in xs)/(len(xs)-1))**0.5
            return mu/sw, sd/math.sqrt(len(xs))/sw
        m1, s1 = stat(c1); m2, s2 = stat(c2)
        ratio = m2/m1; se_ratio = ratio*math.sqrt((s1/m1)**2 + (s2/m2)**2)
        cells.append({"W": W, "solves_1d": ok1, "solves_2d": ok2, "first_try_2d": first_try,
                      "c1d": round(m1, 3), "se1d": round(s1, 3), "c2d": round(m2, 3), "se2d": round(s2, 3),
                      "ratio": round(ratio, 3), "se_ratio": round(se_ratio, 3)})
    return {"p": p, "b": b0, "r": N, "cells": cells}

if __name__ == "__main__":
    o = run()
    for c in o["cells"]: print(c)
    tot2 = sum(c["solves_2d"] for c in o["cells"]); tot1 = sum(c["solves_1d"] for c in o["cells"])
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": tot1 == 300 and tot2 == 300, "solves_1d": tot1, "solves_2d": tot2,
        "ratio_range_rounded": [round(min(c["ratio"] for c in o["cells"]), 0), round(max(c["ratio"] for c in o["cells"]), 0)]}))
