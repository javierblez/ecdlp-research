#!/usr/bin/env python3
"""Fresh deterministic census for T-2174: prime-A primitive degree-3 over-lift cells,
p <= 2000, prime A <= 10^6, d in {2,3,5,6} with ord_A(p)=d.

No peer code executed; all arithmetic written from scratch (stdlib only).
"""
import json, math, random, time, sys

P_MAX = 2000
A_MAX = 1000000
DEGREES = (2, 3, 5, 6)

def is_prime(n):
    if n < 2: return False
    small = (2,3,5,7,11,13,17,19,23,29,31,37)
    for p in small:
        if n == p: return True
        if n % p == 0: return False
    d = n - 1; s = 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

def pollard_rho(n):
    if n % 2 == 0: return 2
    if n % 3 == 0: return 3
    c = 1
    while True:
        x = 2; y = 2; d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n: return d
        c += 1

def factorize(n):
    fac = {}
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        while n % p == 0:
            fac[p] = fac.get(p, 0) + 1
            n //= p
    st = [n] if n > 1 else []
    while st:
        m = st.pop()
        if m == 1: continue
        if is_prime(m):
            fac[m] = fac.get(m, 0) + 1
        else:
            d = pollard_rho(m)
            st.append(d); st.append(m // d)
    return fac

def phi_d(p, d):
    if d == 2: return p + 1
    if d == 3: return p * p + p + 1
    if d == 5: return p**4 + p**3 + p**2 + p + 1
    if d == 6: return p * p - p + 1
    raise ValueError(d)

# ---------- polynomial arithmetic over F_p ----------
def poly_trim(a):
    while a and a[-1] == 0: a.pop()
    return a

def poly_mod(a, m, p):
    a = list(a); dm = len(m) - 1
    inv = 1 if m[-1] == 1 else pow(m[-1], -1, p)
    while len(a) - 1 >= dm:
        top = a.pop()
        if top:
            c = top if inv == 1 else top * inv % p
            sh = len(a) - dm
            for i in range(dm):
                a[sh + i] = (a[sh + i] - c * m[i]) % p
    return poly_trim(a)

def poly_mul_mod(a, b, m, p):
    if not a or not b: return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    return poly_mod([c % p for c in res], m, p)

def poly_pow_mod(b, e, m, p):
    res = [1]; b = poly_mod(b, m, p)
    while e:
        if e & 1: res = poly_mul_mod(res, b, m, p)
        e >>= 1
        if e: b = poly_mul_mod(b, b, m, p)
    return res

def poly_gcd(a, b, p):
    a = poly_trim([c % p for c in a]); b = poly_trim([c % p for c in b])
    while b:
        a, b = b, poly_mod(a, b, p)
    return a

def is_irred_rabin(h, p, d):
    if len(h) != d + 1 or h[-1] != 1: return False
    x = [0, 1]
    cur = x; pows = [cur]
    for _ in range(d):
        cur = poly_pow_mod(cur, p, h, p); pows.append(cur)
    if pows[d] != [0, 1]: return False
    for q in factorize(d):
        diff = [(pows[d // q][i] if i < len(pows[d // q]) else 0) - (x[i] if i < len(x) else 0)
                for i in range(max(len(pows[d // q]), len(x)))]
        diff = [c % p for c in diff]
        if len(poly_gcd(diff, h, p)) > 1: return False
    return True

def find_irred(p, d, rng):
    while True:
        h = [rng.randrange(p) for _ in range(d)] + [1]
        if h[0] == 0: continue
        if is_irred_rabin(h, p, d): return h

def find_prim_root(A, p, d, h, rng):
    e = (pow(p, d) - 1) // A
    one = [1] + [0] * (d - 1)
    while True:
        x = [rng.randrange(p) for _ in range(d)]
        if all(c == 0 for c in x): continue
        g = poly_pow_mod(x, e, h, p)
        g = g + [0] * (d - len(g))
        if g[:d] != one and any(g[:d]): return g[:d]

def make_mul_matrix(g, h, mod, d):
    cols = []
    for j in range(d):
        res = [0] * (d + j)
        for i in range(d): res[i + j] = g[i]
        for k in range(len(res) - 1, d - 1, -1):
            c = res[k] % mod
            if c:
                sh = k - d
                for i in range(d): res[sh + i] = (res[sh + i] - c * h[i]) % mod
        cols.append([res[i] % mod for i in range(d)])
    return [[cols[j][i] for j in range(d)] for i in range(d)]

def scan_cell(A, p, d, h, g):
    """Return (c3, univ, extra, pairs) with pairs expanded over Frobenius orbits."""
    M = make_mul_matrix(g, h, p, d)
    dct = {}
    reps = []
    if d == 3:
        p2 = p * p
        m00,m01,m02 = M[0]; m10,m11,m12 = M[1]; m20,m21,m22 = M[2]
        x0,x1,x2 = g
        for k in range(1, A):
            dct[x0 + p*x1 + p2*x2] = k
            kp = (k * p) % A; kp2 = (kp * p) % A
            if k < kp and k < kp2:
                reps.append((((-1-x0) % p) + p*((-x1) % p) + p2*((-x2) % p), k))
            x0,x1,x2 = ((m00*x0+m01*x1+m02*x2) % p,
                        (m10*x0+m11*x1+m12*x2) % p,
                        (m20*x0+m21*x1+m22*x2) % p)
    elif d == 5:
        p2 = p*p; p3 = p2*p; p4 = p3*p
        m0,m1,m2,m3,m4 = M
        x0,x1,x2,x3,x4 = g
        for k in range(1, A):
            dct[x0 + p*x1 + p2*x2 + p3*x3 + p4*x4] = k
            kp = (k*p) % A; kp2 = (kp*p) % A; kp3 = (kp2*p) % A; kp4 = (kp3*p) % A
            if k < kp and k < kp2 and k < kp3 and k < kp4:
                reps.append((((-1-x0) % p) + p*((-x1) % p) + p2*((-x2) % p)
                             + p3*((-x3) % p) + p4*((-x4) % p), k))
            x0,x1,x2,x3,x4 = (
                (m0[0]*x0+m0[1]*x1+m0[2]*x2+m0[3]*x3+m0[4]*x4) % p,
                (m1[0]*x0+m1[1]*x1+m1[2]*x2+m1[3]*x3+m1[4]*x4) % p,
                (m2[0]*x0+m2[1]*x1+m2[2]*x2+m2[3]*x3+m2[4]*x4) % p,
                (m3[0]*x0+m3[1]*x1+m3[2]*x2+m3[3]*x3+m3[4]*x4) % p,
                (m4[0]*x0+m4[1]*x1+m4[2]*x2+m4[3]*x3+m4[4]*x4) % p)
    elif d == 6:
        p2 = p*p; p3 = p2*p; p4 = p3*p; p5 = p4*p
        m0,m1,m2,m3,m4,m5 = M
        x0,x1,x2,x3,x4,x5 = g
        for k in range(1, A):
            dct[x0 + p*x1 + p2*x2 + p3*x3 + p4*x4 + p5*x5] = k
            kp = (k*p) % A; kp2 = (kp*p) % A; kp3 = (kp2*p) % A; kp4 = (kp3*p) % A; kp5 = (kp4*p) % A
            if k < kp and k < kp2 and k < kp3 and k < kp4 and k < kp5:
                reps.append((((-1-x0) % p) + p*((-x1) % p) + p2*((-x2) % p)
                             + p3*((-x3) % p) + p4*((-x4) % p) + p5*((-x5) % p), k))
            x0,x1,x2,x3,x4,x5 = (
                (m0[0]*x0+m0[1]*x1+m0[2]*x2+m0[3]*x3+m0[4]*x4+m0[5]*x5) % p,
                (m1[0]*x0+m1[1]*x1+m1[2]*x2+m1[3]*x3+m1[4]*x4+m1[5]*x5) % p,
                (m2[0]*x0+m2[1]*x1+m2[2]*x2+m2[3]*x3+m2[4]*x4+m2[5]*x5) % p,
                (m3[0]*x0+m3[1]*x1+m3[2]*x2+m3[3]*x3+m3[4]*x4+m3[5]*x5) % p,
                (m4[0]*x0+m4[1]*x1+m4[2]*x2+m4[3]*x3+m4[4]*x4+m4[5]*x5) % p,
                (m5[0]*x0+m5[1]*x1+m5[2]*x2+m5[3]*x3+m5[4]*x4+m5[5]*x5) % p)
    elif d == 2:
        m00,m01 = M[0]; m10,m11 = M[1]
        x0,x1 = g
        for k in range(1, A):
            dct[x0 + p*x1] = k
            kp = (k*p) % A
            if k < kp:
                reps.append((((-1-x0) % p) + p*((-x1) % p), k))
            x0,x1 = (m00*x0+m01*x1) % p, (m10*x0+m11*x1) % p
    get = dct.get
    pairs = []
    for tgt, b in reps:
        s = get(tgt)
        if s is not None:
            a = (s - b) % A
            if a != 0:
                aa, bb = a, b
                for _ in range(d):
                    pairs.append((aa, bb))
                    aa = (aa * p) % A; bb = (bb * p) % A
    pairs = sorted(set(pairs))
    univ = extra = 0
    for a, b in pairs:
        if A == 3 and ((a == 1 and b == 1) or (a == 2 and b == 2)):
            univ += 1
        else:
            extra += 1
    return univ + extra, univ, extra, pairs

# ---------- F_{p^d} mod p^k arithmetic ----------
def r_mul(a, b, h, mod, d):
    res = [0] * (2 * d - 1)
    for i in range(d):
        ai = a[i]
        if ai:
            for j in range(d): res[i + j] += ai * b[j]
    for k in range(2 * d - 2, d - 1, -1):
        c = res[k] % mod
        if c:
            sh = k - d
            for i in range(d): res[sh + i] -= c * h[i]
    return tuple(res[i] % mod for i in range(d))

def r_pow(base, exp, h, mod, d):
    res = (1,) + (0,) * (d - 1)
    b = tuple(c % mod for c in base)
    while exp:
        if exp & 1: res = r_mul(res, b, h, mod, d)
        exp >>= 1
        if exp: b = r_mul(b, b, h, mod, d)
    return res

def hensel_lift_root(g, A, p, h, d, prec_target):
    cur = tuple(g); prec = 1
    while prec < prec_target:
        nxt = min(2 * prec, prec_target)
        mod = p ** nxt
        invA = pow(A, -1, mod)
        xa = r_pow(cur, A, h, mod, d)
        e = ((xa[0] - 1) % mod,) + xa[1:]
        xe = r_mul(cur, e, h, mod, d)
        cur = tuple((cur[i] - invA * xe[i]) % mod for i in range(d))
        prec = nxt
    mod = p ** prec_target
    assert r_pow(cur, A, h, mod, d) == (1,) + (0,) * (d - 1)
    assert tuple(c % p for c in cur) == tuple(g)
    return cur

def s3_orbit(a, b, A):
    return sorted({(a % A, b % A), ((-a) % A, (a + b) % A), ((a + b) % A, (-b) % A),
                   ((-(a + b)) % A, a % A), (b % A, (-(a + b)) % A), ((-b) % A, (-a) % A)})

def over_lift_pairs(A, p, d, h, g, extra_pairs):
    if not extra_pairs: return []
    g2 = hensel_lift_root(g, A, p, h, d, 2)
    p2 = p * p
    # build table of powers mod p^2 once (O(A))
    pows = [None] * A
    pows[0] = (1,) + (0,) * (d - 1)
    cur = g2
    for k in range(1, A):
        pows[k] = cur
        cur = r_mul(cur, g2, h, p2, d)
    out = []
    for a, b in extra_pairs:
        s = (a + b) % A
        gb = pows[b]; gs = pows[s]
        if (1 + gb[0] + gs[0]) % p2 == 0 and all((gb[i] + gs[i]) % p2 == 0 for i in range(1, d)):
            out.append((a, b))
    return sorted(out)

def branch_details(A, p, d, h, g, opairs):
    g4 = hensel_lift_root(g, A, p, h, d, 4)
    p4 = p ** 4; p3 = p ** 3; p2 = p * p
    pows4 = [None] * A
    pows4[0] = (1,) + (0,) * (d - 1)
    cur = g4
    for k in range(1, A):
        pows4[k] = cur
        cur = r_mul(cur, g4, h, p4, d)
    p_sub = sorted({1, p % A, (p * p) % A})
    pair_sigs = set()
    pair_data = []
    subgroup_failures = 0
    branch_failures = 0
    for a, b in opairs:
        s = (a + b) % A
        T = []; D = []; hist = {}; vsum = 0
        for k in range(1, A):
            kb = (k * b) % A; ks = (k * s) % A
            pb = pows4[kb]; ps = pows4[ks]
            c0 = (1 + pb[0] + ps[0]) % p4
            if c0 % p != 0: continue
            c1 = (pb[1] + ps[1]) % p4
            if c1 % p != 0: continue
            c2 = (pb[2] + ps[2]) % p4
            if c2 % p != 0: continue
            if c0 % p2 == 0 and c1 % p2 == 0 and c2 % p2 == 0:
                if c0 % p3 == 0 and c1 % p3 == 0 and c2 % p3 == 0:
                    val = 4 if (c0 == 0 and c1 == 0 and c2 == 0) else 3
                else:
                    val = 2
                D.append(k)
            else:
                val = 1
            T.append(k)
            hist[str(val)] = hist.get(str(val), 0) + 1
            vsum += val
        T_set = set(T)
        if not all((k * p) % A in T_set for k in T): subgroup_failures += 1
        if D != p_sub: subgroup_failures += 1
        n = len(T); m = n // 3
        if n % 3 != 0 or hist != {"1": 3 * (m - 1), "2": 3} or vsum != n + 3:
            branch_failures += 1
        pair_sigs.add((n, tuple(D), tuple(sorted(hist.items())), vsum))
        pair_data.append({"a": a, "b": b, "n": n, "m": m, "D": D, "hist": hist, "v_p": vsum})
    assert len(pair_sigs) == 1
    n_v, D_v, _, v_v = next(iter(pair_sigs))
    m_v = n_v // 3
    return {
        "A": A, "p": p, "d": d, "over_pairs": opairs,
        "n": n_v, "m": m_v, "D": list(D_v), "hist": {"1": 3 * (m_v - 1), "2": 3},
        "v_p": v_v, "ratio": [m_v + 1, m_v],
        "branch_failures": branch_failures, "subgroup_failures": subgroup_failures,
        "s3_orbit_ok": opairs == s3_orbit(opairs[0][0], opairs[0][1], A),
        "pairs": pair_data,
    }

def main():
    t0 = time.time()
    cells = []
    for p in range(2, P_MAX + 1):
        if not is_prime(p): continue
        for d in DEGREES:
            for A in factorize(phi_d(p, d)):
                if A <= A_MAX and A != p and pow(p, d, A) == 1 and \
                   all(pow(p, d // q, A) != 1 for q in factorize(d)):
                    cells.append((A, p, d))
    cells.sort(key=lambda x: (x[2], x[0], x[1]))
    print("cells", len(cells), "sumA", sum(c[0] for c in cells), file=sys.stderr)
    moduli = {}
    rows = []
    over_details = []
    counts = {d: {"cells": 0, "univ": 0, "extra": 0, "exc_cells": 0, "over_cells": 0, "over_pairs": 0} for d in DEGREES}
    for idx, (A, p, d) in enumerate(cells):
        key = f"{p},{d}"
        if key not in moduli:
            rng = random.Random(p * 1000 + d)
            moduli[key] = find_irred(p, d, rng)
        h = moduli[key]
        rng = random.Random(p * 1000003 + d * 10007 + A)
        g = find_prim_root(A, p, d, h, rng)
        c3, univ, extra, pairs = scan_cell(A, p, d, h, g)
        opairs = []
        if extra > 0:
            opairs = over_lift_pairs(A, p, d, h, g, pairs)
        rows.append([A, p, d, g, c3, univ, extra, len(opairs)])
        st = counts[d]
        st["cells"] += 1; st["univ"] += univ; st["extra"] += extra
        if extra > 0: st["exc_cells"] += 1
        if opairs:
            st["over_cells"] += 1; st["over_pairs"] += len(opairs)
            det = branch_details(A, p, d, h, g, opairs)
            over_details.append(det)
            print(f"OVER {A} {p} {d} m={det['m']} v={det['v_p']} pairs={opairs}", file=sys.stderr)
        if (idx + 1) % 200 == 0:
            print(f"progress {idx+1}/{len(cells)} t={time.time()-t0:.1f}s", file=sys.stderr)
    out = {
        "task": "T-2174",
        "p_max": P_MAX, "a_max": A_MAX, "degrees": list(DEGREES),
        "counts": {str(k): v for k, v in counts.items()},
        "rows": rows,
        "moduli": moduli,
        "over_details": over_details,
        "elapsed_s": round(time.time() - t0, 2),
    }
    json.dump(out, open("/home/rou/src/ecdlp-deepseek/t2174/t2174_rows.json", "w"))
    print(json.dumps({"cells": len(cells), "counts": counts,
                      "over_cells": [(d["A"], d["p"]) for d in over_details],
                      "elapsed_s": out["elapsed_s"]}, indent=2))

if __name__ == "__main__":
    main()
