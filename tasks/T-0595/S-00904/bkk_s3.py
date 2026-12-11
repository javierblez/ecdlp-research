import json, itertools, random
from fractions import Fraction

def padd(p, q, s=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + s * v
        if r[k] == 0:
            del r[k]
    return r

def pmul(p, q):
    r = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}

def const(c, n=3):
    return {(0,) * n: c} if c else {}

def var(i, n=3):
    e = [0] * n
    e[i] = 1
    return {tuple(e): 1}

def scal(p, c):
    return {k: v * c for k, v in p.items() if v * c != 0}

def s3(a, b, X):
    x1, x2, x3 = X
    n = len(next(iter(x1))) if x1 else 3
    one = {(0,) * n: 1}
    d = padd(x1, x2, -1)
    t1 = pmul(pmul(d, d), pmul(x3, x3))
    sm = padd(x1, x2)
    pr = pmul(x1, x2)
    inner = padd(pmul(sm, padd(pr, scal(one, a))), scal(one, 2 * b))
    t2 = scal(pmul(inner, x3), -2)
    q = padd(pr, scal(one, a), -1)
    t3 = padd(pmul(q, q), scal(pmul(sm, one), 4 * b), -1)
    return padd(padd(t1, t2), t3)

def peval(p, pt, mod):
    s = 0
    for k, v in p.items():
        t = v
        for e, x in zip(k, pt):
            t = t * pow(x, e, mod) % mod
        s = (s + t) % mod
    return s

def curve_check(p, a, b):
    pts = [(x, y) for x in range(p) for y in range(p) if (y * y - x ** 3 - a * x - b) % p == 0]
    def add(P, Q):
        if P is None: return Q
        if Q is None: return P
        if P[0] == Q[0] and (P[1] + Q[1]) % p == 0: return None
        if P == Q:
            l = (3 * P[0] ** 2 + a) * pow(2 * P[1], -1, p) % p
        else:
            l = (Q[1] - P[1]) * pow(Q[0] - P[0], -1, p) % p
        x = (l * l - P[0] - Q[0]) % p
        return (x, (l * (P[0] - x) - P[1]) % p)
    S = s3(a, b, [var(0), var(1), var(2)])
    bad = 0
    tested = 0
    for P in pts:
        for Q in pts:
            R = add(P, Q)
            if R is None: continue
            tested += 1
            if peval(S, (P[0], Q[0], R[0]), p) != 0:
                bad += 1
    return tested, bad

def hull2(pts):
    pts = sorted(set(pts))
    if len(pts) <= 2: return pts
    def cr(o, a, b): return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
    lo = []
    for p in pts:
        while len(lo) >= 2 and cr(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    up = []
    for p in reversed(pts):
        while len(up) >= 2 and cr(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]

def area2(pts):
    h = hull2(pts)
    if len(h) < 3: return Fraction(0)
    s = 0
    for i in range(len(h)):
        x1, y1 = h[i]; x2, y2 = h[(i+1) % len(h)]
        s += x1*y2 - x2*y1
    return Fraction(abs(s), 2)

def mink(A, B):
    return list({(a[0]+b[0], a[1]+b[1]) for a in A for b in B})

def mv2(A, B):
    return area2(mink(A, B)) - area2(A) - area2(B)

def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def cross(u, v): return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
def dot(u, v): return sum(x*y for x, y in zip(u, v))

def hull3(pts):
    pts = list(set(pts))
    planes = {}
    for i, j, k in itertools.combinations(range(len(pts)), 3):
        n = cross(sub(pts[j], pts[i]), sub(pts[k], pts[i]))
        if n == (0, 0, 0): continue
        d = dot(n, pts[i])
        sg = [dot(n, p) - d for p in pts]
        if all(s <= 0 for s in sg): pass
        elif all(s >= 0 for s in sg): n = tuple(-x for x in n); d = -d
        else: continue
        from math import gcd
        g = gcd(gcd(abs(n[0]), abs(n[1])), gcd(abs(n[2]), abs(d)))
        key = tuple(x // g for x in n) + (d // g,)
        planes[key] = 1
    return pts, list(planes)

def vol3(pts):
    pts, planes = hull3(pts)
    c = tuple(Fraction(sum(p[i] for p in pts), len(pts)) for i in range(3))
    V = Fraction(0)
    verts = set()
    for pl in planes:
        n = pl[:3]; d = pl[3]
        fp = [p for p in pts if dot(n, p) == d]
        verts.update(fp)
        if len(fp) < 3: continue
        o = fp[0]
        u = sub(fp[1], o)
        if all(cross(u, sub(p, o)) == (0, 0, 0) for p in fp[1:]): continue
        import math
        nn = math.sqrt(dot(n, n))
        e1 = tuple(x / nn for x in u)
        def proj(p):
            w = sub(p, o)
            e1u = tuple(x / math.sqrt(dot(u, u)) for x in u)
            nu = tuple(x / nn for x in n)
            e2 = cross(nu, e1u)
            return (dot(w, e1u), dot(w, e2))
        q = [proj(p) for p in fp]
        qi = sorted(range(len(q)), key=lambda i: (q[i][0], q[i][1]))
        P2 = [q[i] for i in qi]
        def cr(o_, a_, b_): return (a_[0]-o_[0])*(b_[1]-o_[1]) - (a_[1]-o_[1])*(b_[0]-o_[0])
        lo = []
        for p_ in P2:
            while len(lo) >= 2 and cr(lo[-2], lo[-1], p_) <= 1e-12: lo.pop()
            lo.append(p_)
        up = []
        for p_ in reversed(P2):
            while len(up) >= 2 and cr(up[-2], up[-1], p_) <= 1e-12: up.pop()
            up.append(p_)
        hh = lo[:-1] + up[:-1]
        A = abs(sum(hh[i][0]*hh[(i+1) % len(hh)][1] - hh[(i+1) % len(hh)][0]*hh[i][1] for i in range(len(hh)))) / 2
        h = abs(dot(n, c) - d) / nn
        V += Fraction(A * h / 3).limit_denominator(10 ** 6)
    return V, len(verts)

def vol3_float_to_frac(V):
    return Fraction(round(float(V) * 6), 6)

def support2(p):
    return sorted(k for k in p)

def run():
    out = {}
    random.seed(1)
    chk = []
    for (pp, a, b) in [(101, 7, 13), (103, 0, 5), (97, 3, 0)]:
        t, bad = curve_check(pp, a, b)
        chk.append([pp, a, b, t, bad])
    out["vanishing_checks_[p,a,b,tested,bad]"] = chk
    out["vanishing_all_ok"] = all(c[4] == 0 for c in chk)

    X3 = [var(0), var(1), var(2)]
    cases = {"generic": (3, 5), "a0": (0, 5), "b0": (3, 0)}
    res = {}
    for name, (a, b) in cases.items():
        S = s3(a, b, X3)
        sup = sorted(S)
        V, nv = vol3(sup)
        V = vol3_float_to_frac(V)
        tot = max(sum(k) for k in sup)
        mv3 = 6 * V
        dense_simplex_mv = tot ** 3
        r = {"a": a, "b": b, "support_size_3var": len(sup), "total_degree": tot,
             "bezout_3var": tot ** 3, "bkk_3var_same_support": str(mv3), "points_on_facets_3var": nv}
        for ucase, u in [("u_generic", 7), ("u_zero", 0)]:
            S2 = s3(a, b, [var(0, 2), var(1, 2), const(u, 2)])
            sp = [(k[0], k[1]) for k in S2]
            ar = area2(sp)
            r[ucase] = {"support_2var_size": len(sp), "support": sorted(sp),
                        "bezout_2var": max(sum(k) for k in sp) ** 2,
                        "bkk_pair_same_support": str(2 * ar), "area": str(ar)}
        S2u = s3(a, b, [var(0, 2), var(1, 2), const(7, 2)])
        S2v = s3(a, b, [var(0, 2), var(1, 2), const(11, 2)])
        spu = [(k[0], k[1]) for k in S2u]; spv = [(k[0], k[1]) for k in S2v]
        r["bkk_pair_u7_u11"] = str(mv2(spu, spv))
        res[name] = r
    out["cases"] = res
    fb = {}
    S2u = s3(3, 5, [var(0, 2), var(1, 2), const(7, 2)])
    spu = [(k[0], k[1]) for k in S2u]
    for B in (5, 10, 20, 40):
        f1 = [(0, 0), (B, 0)]
        f2 = [(0, 0), (0, B)]
        fb[str(B)] = {"S3_with_f(x1)": str(mv2(spu, f1)), "bezout_S3_f": 4 * B,
                      "f(x1)_f(x2)": str(mv2(f1, f2)), "bezout_f_f": B * B}
    out["factor_base_restriction"] = fb
    out["ok"] = out["vanishing_all_ok"]
    return out

if __name__ == "__main__":
    o = run()
    print(json.dumps(o, indent=1))
    c = o["cases"]
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": o["ok"],
        "bkk_2var_generic": c["generic"]["u_generic"]["bkk_pair_same_support"],
        "bezout_2var": c["generic"]["u_generic"]["bezout_2var"],
        "bkk_3var_generic": c["generic"]["bkk_3var_same_support"],
        "bezout_3var": c["generic"]["bezout_3var"],
        "bkk_2var_a0": c["a0"]["u_generic"]["bkk_pair_same_support"],
        "fb_B20_S3_f": o["factor_base_restriction"]["20"]["S3_with_f(x1)"]}))
