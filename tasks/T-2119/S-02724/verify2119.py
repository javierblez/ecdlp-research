"""T-2119 verifier v2: recomputes exact resultants, split p<=200 census + H4 m3 check, and named d2/d3 cells via extension rings."""
import json, os, time, math, collections
HERE = os.path.dirname(os.path.abspath(__file__))

# ---------- integer polynomials / resultants / mod-p gcd ----------
def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def pdiv_exact(f, g):
    f = trim(f); g = trim(g); df = len(f)-1; dg = len(g)-1
    if df < dg: return [0], f
    q = [0]*(df-dg+1); r = f[:]
    for k in range(df-dg, -1, -1):
        c = r[k+dg]; q[k] = c
        if c:
            for j in range(dg+1): r[k+j] -= c*g[j]
    return trim(q), trim(r)
def build_phi(nmax):
    phis = {}
    for n in range(1, nmax+1):
        f = [0]*(n+1); f[0] = -1; f[n] = 1
        for d in range(1, n):
            if n % d == 0:
                f, r = pdiv_exact(f, phis[d]); assert r == [0]
        phis[n] = f
    return phis
def det_bareiss(mat):
    n = len(mat)
    if n == 0: return 1
    a = [row[:] for row in mat]; sign = 1; prev = 1
    for k in range(n-1):
        if a[k][k] == 0:
            sw = next((i for i in range(k+1, n) if a[i][k] != 0), None)
            if sw is None: return 0
            a[k], a[sw] = a[sw], a[k]; sign = -sign
        piv = a[k][k]
        for i in range(k+1, n):
            aik = a[i][k]; ri = a[i]; rk = a[k]
            for j in range(k+1, n):
                ri[j] = (ri[j]*piv - aik*rk[j]) // prev
            ri[k] = 0
        prev = piv
    return sign * a[n-1][n-1]
def resultant(p, q):
    p = trim(p); q = trim(q); m = len(p)-1; n = len(q)-1
    if m == 0 and n == 0: return 1
    if m == 0: return p[0]**n
    if n == 0: return q[0]**m
    pd = list(reversed(p)); qd = list(reversed(q)); mat = []
    for k in range(n):
        row = [0]*(m+n)
        for j, c in enumerate(pd): row[k+j] = c
        mat.append(row)
    for k in range(m):
        row = [0]*(m+n)
        for j, c in enumerate(qd): row[k+j] = c
        mat.append(row)
    return det_bareiss(mat)
def trim_mod(a, p):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def poly_rem_p(f, g, p):
    f = trim_mod(f, p); g = trim_mod(g, p); inv = pow(g[-1], -1, p); dg = len(g)-1
    while len(f)-1 >= dg and any(f):
        c = f[-1]*inv % p
        if c:
            s = len(f)-1-dg
            for i, x in enumerate(g): f[i+s] = (f[i+s] - c*x) % p
        f = trim_mod(f, p)
    return f
def gcd_deg_p(f, g, p):
    f = trim_mod(f, p); g = trim_mod(g, p)
    while not (len(g) == 1 and g[0] == 0):
        f, g = g, poly_rem_p(f, g, p)
    return len(f)-1 if not (len(f) == 1 and f[0] == 0) else -1
def valuation(n, p):
    n = abs(n); v = 0
    while n % p == 0: n //= p; v += 1
    return v
def ord_mod(p, A):
    x = p % A
    for k in range(1, A+1):
        if x == 1 % A: return k
        x = x * p % A
    raise Exception('not inv')
def is_prime(n):
    if n < 2: return False
    d = 2
    while d*d <= n:
        if n % d == 0: return False
        d += 1
    return True
def factor(n):
    out = []; d = 2
    while d*d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out
def primroot(p):
    fs = factor(p-1)
    for g in range(2, p):
        if all(pow(g, (p-1)//q, p) != 1 for q in fs): return g
    return 1

# ---------- generic unramified extension ring R=(Z/mZ)[t]/(t^d + sum modc[i] t^i) ----------
def emul(x, y, m, d, modc):
    conv = [0]*(2*d-1)
    for i in range(d):
        if x[i]:
            for j in range(d): conv[i+j] += x[i]*y[j]
    for k in range(2*d-2, d-1, -1):
        c = conv[k]
        if c:
            sh = k-d
            for i in range(d): conv[sh+i] -= c*modc[i]
    return tuple(conv[i] % m for i in range(d))
def epow(x, e, m, d, modc):
    r = tuple([1 % m] + [0]*(d-1)); b = tuple(v % m for v in x)
    while e:
        if e & 1: r = emul(r, b, m, d, modc)
        b = emul(b, b, m, d, modc); e >>= 1
    return r
def einv(x, m, p, d, modc):
    cols = [tuple(x)]
    for j in range(1, d):
        y = [0]*d; y[j] = 1; cols.append(emul(x, tuple(y), m, d, modc))
    M = [[cols[j][i] % m for j in range(d)] + [1 if i == 0 else 0] for i in range(d)]
    for col in range(d):
        piv = next(r for r in range(col, d) if M[r][col] % p != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = pow(M[col][col], -1, m)
        M[col] = [(v*inv) % m for v in M[col]]
        for r in range(d):
            if r != col:
                fac = M[r][col] % m
                if fac: M[r] = [(M[r][k] - fac*M[col][k]) % m for k in range(d+1)]
    return tuple(M[i][d] for i in range(d))
def ext_modulus(p, d):
    if d == 2:
        N = next(N for N in range(2, p) if pow(N, (p-1)//2, p) == p-1)
        return [(-N) % p, 0]
    for c1 in range(p):
        for c0 in range(p):
            if all((r*r*r + c1*r + c0) % p != 0 for r in range(p)): return [c0, c1, 0]
    raise Exception('no cubic')
def ext_gen(p, d, modc):
    order = p**d - 1; fs = factor(order); one = tuple([1]+[0]*(d-1))
    for n in range(1, p**d):
        t = n; g = []
        for _ in range(d): g.append(t % p); t //= p
        g = tuple(g)
        if all(epow(g, order//q, p, d, modc) != one for q in fs): return g
    raise Exception('no gen')
def ext_scan(A, p, d, modc, g, order):
    step = order // A
    roots = [epow(g, step*k, p, d, modc) for k in range(1, A) if math.gcd(k, A) == 1]
    p2 = p*p; one = tuple([1]+[0]*(d-1)); zero = tuple([0]*d)
    target = one if A % 2 == 0 else tuple([p2-1]+[0]*(d-1))
    pair_roots = collections.defaultdict(set)
    for ri, r in enumerate(roots):
        x = r
        for _ in range(4):
            fx = epow(x, A, p2, d, modc); fx = tuple((fx[i] - one[i]) % p2 for i in range(d))
            fp = epow(x, A-1, p2, d, modc); fp = tuple((A * v) % p2 for v in fp)
            corr = emul(fx, einv(fp, p2, p, d, modc), p2, d, modc)
            x = tuple((x[i] - corr[i]) % p2 for i in range(d))
        pw = [one]
        for _ in range(A-1): pw.append(emul(pw[-1], x, p2, d, modc))
        idx = {pw[b]: b for b in range(A)}
        cur = one
        for a in range(A):
            if a: cur = emul(cur, x, p2, d, modc)
            u = tuple((cur[i] + one[i]) % p2 for i in range(d))
            if all(v % p == 0 for v in u): continue
            if epow(u, A, p2, d, modc) == target:
                v = tuple((-z) % p2 for z in einv(u, p2, p, d, modc))
                if v in idx: pair_roots[(a, idx[v])].add(ri)
    uni = {(A//3, A//3), (2*A//3, 2*A//3)} if A % 3 == 0 else set()
    nz = {k: v for k, v in pair_roots.items() if k not in uni}
    hist = collections.Counter(len(v) for v in nz.values())
    return len(nz), hist

# ---------- split p<=200 census and H4 m3 check ----------
def split_census():
    primes = [p for p in range(5, 200) if is_prime(p)]
    special = {}; m3_nonzero = 0; h4_primes = 0
    for p in primes:
        g = primroot(p); p2 = p*p; p3 = p2*p
        for A in range(2, p):
            if (p-1) % A != 0: continue
            roots = [pow(g, (p-1)//A*k, p) for k in range(1, A) if math.gcd(k, A) == 1]
            target2 = 1 if A % 2 == 0 else p2-1; target3 = 1 if A % 2 == 0 else p3-1
            pair_roots = collections.defaultdict(set); m3set = set()
            for ri, r in enumerate(roots):
                r2 = pow(r, p, p2)
                pw = [1]
                for _ in range(A-1): pw.append(pw[-1]*r2 % p2)
                idx = {pw[b]: b for b in range(A)}
                cur = 1
                for a in range(A):
                    if a: cur = cur*r2 % p2
                    u = (cur + 1) % p2
                    if u % p != 0 and pow(u, A, p2) == target2:
                        v = (-pow(u, -1, p2)) % p2
                        if v in idx: pair_roots[(a, idx[v])].add(ri)
            uni = {(A//3, A//3), (2*A//3, 2*A//3)} if A % 3 == 0 else set()
            if pair_roots:
                # evaluate m3 condition at each m2 root occurrence
                for (a, b), ris in pair_roots.items():
                    if (a, b) in uni: continue
                    for ri in ris:
                        r = roots[ri]
                        r2 = pow(r, p, p2)
                        fx = (pow(r2, A, p3) - 1) % p3
                        q = (fx // p2) % p
                        invfp = pow((A * pow(r2, A-1, p)) % p, -1, p)
                        r3 = (r2 - q * invfp * p2) % p3
                        u3 = (pow(r3, a, p3) + 1) % p3
                        if u3 % p != 0 and pow(u3, A, p3) == target3:
                            m3set.add((a, b))
                nz = {k: v for k, v in pair_roots.items() if k not in uni}
                if nz:
                    hist = collections.Counter(len(v) for v in nz.values())
                    special[(p, A)] = (len(nz), dict(hist))
                m3_nonzero += len(m3set)
            if A == p-1: h4_primes += 1
    return special, m3_nonzero, h4_primes

def main():
    t0 = time.time()
    rows = json.load(open(os.path.join(HERE, 'rows2119.json'), encoding='utf-8'))
    cases = rows['exact_cases']; phis = build_phi(max(c[0] for c in cases)); bad = []; case_out = []
    for A, p, a, b, exp_res, exp_v, exp_dg, exp_e in cases:
        phi = phis[A]; f = [0]*(a+b+2); f[0] = 1; f[b] += 1; f[a+b] += 1; f = trim(f)
        res = str(resultant(phi, f)); v = valuation(int(res), p); dg = gcd_deg_p(phi, f, p); e = v-dg
        ok = (res == exp_res and v == exp_v and dg == exp_dg and e == exp_e)
        if not ok: bad.append([A, p, a, b, res, v, dg, e])
        case_out.append({"A": A, "p": p, "pair": [a, b], "res": res, "v": v, "deg_gcd": dg, "e": e, "ord": ord_mod(p, A), "ok": ok})
    # split census recomputation
    special, m3nz, h4p = split_census()
    expected_split = {}
    for row in rows['split_special']:
        p, A, pairs, e, hist = row
        expected_split[(p, A)] = {"pairs": pairs, "e": e, "hist": {str(k): v for k, v in hist.items()}}
    split_ok = set(special) == set(expected_split) and all(
        special[k][0] == expected_split[k]['pairs'] and special[k][1] == {int(z): v for z, v in expected_split[k]['hist'].items()} and expected_split[k]['e'] == 1
        for k in special)
    # d2/d3 named cells recomputation
    ext_ok = True; ext_out = []
    for d, key in [(2, 'd2_special'), (3, 'd3_special')]:
        for p, A, pairs, e, hist in rows[key]:
            modc = ext_modulus(p, d); g = ext_gen(p, d, modc); order = p**d - 1
            nzp, h = ext_scan(A, p, d, modc, g, order)
            hd = {str(k): v for k, v in h.items()}
            histd = {str(k): v for k, v in hist.items()}
            ok = (nzp == pairs and hd == histd and e % d == 0 and all(int(k) % d == 0 for k in histd))
            if not ok: ext_ok = False
            ext_out.append({"d": d, "p": p, "A": A, "pairs": nzp, "root_hist": hd, "e": e, "ok": ok})
    h4ok = (m3nz == 0 and rows['h4']['nonzero_m3'] == 0 and h4p == rows['h4']['primes'])
    h1 = not bad and ext_ok and all(v['ok'] for v in case_out)
    h2 = (min(rows['split_special'], key=lambda x: x[1])[:2] == [79, 39]
          and min(rows['d2_special'], key=lambda x: x[1])[:2] == [11, 60]
          and min(rows['d3_special'], key=lambda x: x[1])[:2] == [79, 117]
          and min(rows['d3_special'], key=lambda x: x[0])[:2] == [13, 183])
    verdicts = {"H1": "supported" if h1 else "refuted", "H2": "supported_in_scanned_bounds" if h2 else "refuted",
                "H3": "open_not_artifact_backed_in_this_revision", "H4": "supported_p_le_200" if h4ok else "refuted"}
    out = {"task": "T-2119", "checks": {"exact_cases": len(cases), "exact_ok": len(cases)-len(bad),
           "split_special_recomputed": len(special), "split_ok": split_ok,
           "split_m3_nonzero": m3nz, "h4_A_eq_pminus1_primes": h4p,
           "ext_cells_checked": len(ext_out), "ext_ok": ext_ok},
           "exact_case_results": case_out, "ext_cells": ext_out, "bad": bad, "verdicts": verdicts,
           "ok": bool(not bad and split_ok and ext_ok and h4ok and h1 and h2), "runtime_s": round(time.time()-t0, 2)}
    last = {"task": "T-2119", "ok": out["ok"], "exact_cases": len(cases), "exact_ok": len(cases)-len(bad),
            "split_cells": len(special), "split_ok": split_ok, "d2_cells": len(rows['d2_special']), "d3_cells": len(rows['d3_special']),
            "ext_ok": ext_ok, "split_m3_nonzero": m3nz, "h4_primes": h4p,
            "H1": verdicts["H1"], "H2": verdicts["H2"], "H3": verdicts["H3"], "H4": verdicts["H4"]}
    print(json.dumps(out, separators=(",", ":")))
    print("ECDLP_RESULT_JSON: " + json.dumps(last, separators=(",", ":")))
if __name__ == '__main__':
    main()
