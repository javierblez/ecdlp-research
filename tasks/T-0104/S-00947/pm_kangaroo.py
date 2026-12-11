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


def pm_curve(bits, rng):
    c = 1
    while True:
        p = (1 << bits) - c
        c += 2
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
        for b in range(1, 40):
            if not Ns: break
            P = rand_point(p, b, rng)
            for N in Ns:
                if mul(N, P, p) is None:
                    return p, b, N, P, (1 << bits) - p

def measure(p, N, P, W, solves, rng):
    cs = []; ok = 0
    for _ in range(solves):
        n = rng.randrange(W); Q = mul(n, P, p)
        r = kangaroo(p, P, Q, W, rng)
        if r is not None and mul(r[0] % N, P, p) == Q: ok += 1; cs.append(r[1])
    sw = math.sqrt(W); mu = sum(cs)/len(cs); sd = (sum((x-mu)**2 for x in cs)/(len(cs)-1))**0.5
    return ok, mu/sw, sd/math.sqrt(len(cs))/sw

def run(solves=200):
    rng = random.Random(104)
    rows = []
    for bits in (22, 24, 26):
        pm = pm_curve(bits, rng)
        gen = j0_prime_order_curve(bits, rng)
        for W in (1 << 14, 1 << 16):
            a = measure(pm[0], pm[2], pm[3], W, solves, rng)
            g = measure(gen[0], gen[2], gen[3], W, solves, rng)
            z = (a[1] - g[1]) / math.sqrt(a[2]**2 + g[2]**2)
            rows.append({"bits": bits, "W": W, "pm_p_is_2k_minus": pm[4], "pm_ok": a[0], "pm_c": round(a[1], 3), "pm_se": round(a[2], 3),
                         "gen_ok": g[0], "gen_c": round(g[1], 3), "gen_se": round(g[2], 3), "z": round(z, 2)})
    return rows

if __name__ == "__main__":
    rows = run()
    for r in rows: print(r)
    allok = all(r["pm_ok"] == 200 and r["gen_ok"] == 200 for r in rows)
    maxz = max(abs(r["z"]) for r in rows)
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": allok, "configs": len(rows), "max_abs_z_below_3": maxz < 3.0}))
